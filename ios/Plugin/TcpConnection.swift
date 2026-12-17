import Foundation
import Network
import Security
import CryptoKit

/// One queue owns connection state and FIFO reads/writes. A timed-out receive
/// stays in flight and buffers its eventual bytes for the next read.
final class TcpConnection {
    private let queue = DispatchQueue(label: "TcpSocket.connection")
    private let connection: NWConnection
    private let tlsEnabled: Bool
    // Both the TLS verifier and connection state handler run on queue.
    private final class TLSVerification {
        var error: SocketError?
        var invoked = false
        var lastWaitingError: NWError?
    }
    private let tlsVerification = TLSVerification()
    private var buffer = Data()
    private var receiving = false
    private var readEnded = false
    private var terminalError: Error?
    private var connecting: ((Error?) -> Void)?
    private var pendingRead: ((Result<Data, Error>) -> Void)?
    private var queuedReads: [(Int, Int, (Result<Data, Error>) -> Void)] = []
    private var pendingSend: ((Error?) -> Void)?
    private var queuedSends: [(Data, (Error?) -> Void)] = []
    private var readLimit = 0
    private var readTimer: DispatchWorkItem?
    private var connectTimer: DispatchWorkItem?

    enum SocketError: LocalizedError, Equatable {
        case closed, timeout, eof, tlsCertificate(String)
        var errorDescription: String? {
            switch self {
            case .closed: return "Connection closed locally"
            case .timeout: return "Operation timed out"
            case .eof: return "Peer closed its sending side"
            case .tlsCertificate(let message): return message
            }
        }
    }

    init(host: String, port: UInt16, tls: Bool = false, certificateSha256: String? = nil) {
        tlsEnabled = tls
        let parameters: NWParameters
        if tls {
            let options = NWProtocolTLS.Options()
            if certificateSha256 != nil {
                // Require a fresh certificate on the pinned connection, even after a probe.
                sec_protocol_options_set_tls_resumption_enabled(options.securityProtocolOptions, false)
            }
            sec_protocol_options_set_verify_block(options.securityProtocolOptions, { [tlsVerification] _, trust, complete in
                tlsVerification.invoked = true
                func reject(_ message: String) {
                    tlsVerification.error = .tlsCertificate(message)
                    complete(false)
                }
                let serverTrust = sec_trust_copy_ref(trust).takeRetainedValue()
                let policy = SecPolicyCreateSSL(true, certificateSha256 == nil ? host as CFString : nil)
                guard SecTrustSetPolicies(serverTrust, policy) == errSecSuccess else {
                    reject("Unable to apply TLS trust policy")
                    return
                }
                if let pin = certificateSha256 {
                    guard let leaf = SecTrustGetCertificateAtIndex(serverTrust, 0) else {
                        reject("TLS server did not present a leaf certificate")
                        return
                    }
                    let digest = SHA256.hash(data: SecCertificateCopyData(leaf) as Data)
                    let fingerprint = digest.map { String(format: "%02x", $0) }.joined()
                    guard fingerprint == pin else {
                        reject("TLS certificate SHA-256 pin mismatch")
                        return
                    }
                    if #available(iOS 18.0, macOS 15.0, *) {
                        let now = Date()
                        guard let start = SecCertificateCopyNotValidBeforeDate(leaf) as Date?,
                              let end = SecCertificateCopyNotValidAfterDate(leaf) as Date?,
                              start <= now, now <= end else {
                            reject("Pinned TLS certificate is outside its validity interval")
                            return
                        }
                        // In pin mode the enrolled leaf is the identity, even with no IP SAN.
                        complete(true)
                        return
                    }
                    guard SecTrustSetAnchorCertificates(serverTrust, [leaf] as CFArray) == errSecSuccess,
                          SecTrustSetAnchorCertificatesOnly(serverTrust, true) == errSecSuccess else {
                        reject("Unable to apply pinned TLS trust policy")
                        return
                    }
                }
                var error: CFError?
                if SecTrustEvaluateWithError(serverTrust, &error) {
                    complete(true)
                } else {
                    reject(error.map { CFErrorCopyDescription($0) as String } ?? "TLS certificate verification failed")
                }
            }, queue)
            parameters = NWParameters(tls: options, tcp: NWProtocolTCP.Options())
        } else {
            parameters = .tcp
        }
        connection = NWConnection(host: NWEndpoint.Host(host), port: NWEndpoint.Port(rawValue: port)!, using: parameters)
    }
    init(connection: NWConnection) {
        self.connection = connection
        tlsEnabled = false
    }

    func connect(timeout: Int = 10, completion: @escaping (Error?) -> Void) {
        queue.async {
            if let error = self.terminalError { completion(error); return }
            self.connecting = completion
            self.connection.stateUpdateHandler = { [weak self] state in
                guard let self = self else { return }
                switch state {
                case .ready:
                    self.connectTimer?.cancel()
                    self.connectTimer = nil
                    let callback = self.connecting
                    self.connecting = nil
                    callback?(nil)
                case .failed(let error): self.finish(self.tlsVerification.error as Error? ?? error)
                case .waiting(let error):
                    self.tlsVerification.lastWaitingError = error
                    // A refused port is a definitive failure, not an elapsed timeout.
                    // Other waiting states may recover after network permission/connectivity.
                    if let verificationError = self.tlsVerification.error { self.finish(verificationError) }
                    else if case .posix(.ECONNREFUSED) = error { self.finish(error) }
                    else if case .tls(let status) = error {
                        self.finish(SocketError.tlsCertificate("TLS handshake failed (OSStatus \(status))"))
                    }
                case .cancelled: self.finish(SocketError.closed)
                default: break
                }
            }
            if timeout > 0 {
                let timer = DispatchWorkItem { [weak self] in
                    guard let self = self else { return }
                    if let error = self.tlsVerification.error {
                        self.finish(error)
                    } else if self.tlsEnabled {
                        let stage = self.tlsVerification.invoked ? "after certificate validation" : "before certificate validation"
                        let detail = self.tlsVerification.lastWaitingError.map { " (last Network.framework error: \($0))" } ?? ""
                        self.finish(SocketError.tlsCertificate("TLS handshake stalled \(stage)\(detail)"))
                    } else {
                        self.finish(SocketError.timeout)
                    }
                }
                self.connectTimer = timer
                self.queue.asyncAfter(deadline: .now() + .seconds(timeout), execute: timer)
            }
            self.connection.start(queue: self.queue)
        }
    }

    func send(_ data: Data, completion: @escaping (Error?) -> Void) {
        queue.async {
            self.queuedSends.append((data, completion))
            self.startNextSend()
        }
    }

    private func startNextSend() {
        guard pendingSend == nil, !queuedSends.isEmpty else { return }
        let (data, callback) = queuedSends.removeFirst()
        if let error = terminalError {
            callback(error)
            queue.async { self.startNextSend() }
            return
        }
        if data.isEmpty {
            callback(nil)
            queue.async { self.startNextSend() }
            return
        }
        pendingSend = callback
        connection.send(content: data, completion: .contentProcessed { [weak self] error in
            guard let self = self else { return }
            let callback = self.pendingSend
            self.pendingSend = nil
            callback?(error)
            if let error = error { self.finish(error) }
            else { self.startNextSend() }
        })
    }

    func read(length: Int, timeout: Int, completion: @escaping (Result<Data, Error>) -> Void) {
        queue.async {
            self.queuedReads.append((length, timeout, completion))
            self.startNextRead()
        }
    }

    private func startNextRead() {
        guard pendingRead == nil, !queuedReads.isEmpty else { return }
        let (length, timeout, completion) = queuedReads.removeFirst()
        readLimit = min(length, 65536)
        pendingRead = completion
        if deliver() { return }
        if timeout > 0 {
            let timer = DispatchWorkItem { [weak self] in self?.completeRead(.failure(SocketError.timeout)) }
            readTimer = timer
            queue.asyncAfter(deadline: .now() + .seconds(timeout), execute: timer)
        }
        receive()
    }

    @discardableResult private func deliver() -> Bool {
        guard pendingRead != nil else { return false }
        if !buffer.isEmpty {
            let data = Data(buffer.prefix(readLimit))
            buffer.removeFirst(data.count)
            completeRead(.success(data))
            return true
        }
        if let error = terminalError { completeRead(.failure(error)); return true }
        if readEnded { completeRead(.failure(SocketError.eof)); return true }
        return false
    }

    private func receive() {
        guard !receiving, !readEnded, terminalError == nil else { return }
        receiving = true
        connection.receive(minimumIncompleteLength: 1, maximumLength: 65536) { [weak self] data, _, done, error in
            guard let self = self else { return }
            self.receiving = false
            // Explicit close/failure wins over a late receive callback.
            guard self.terminalError == nil else { return }
            if let data = data { self.buffer.append(data) }
            if let error = error { self.terminalError = error }
            else if done { self.readEnded = true }
            if !self.deliver(), self.pendingRead != nil { self.receive() }
        }
    }

    private func completeRead(_ result: Result<Data, Error>) {
        readTimer?.cancel()
        readTimer = nil
        let callback = pendingRead
        pendingRead = nil
        callback?(result)
        queue.async { self.startNextRead() }
    }

    private func finish(_ error: Error) {
        if terminalError == nil { terminalError = error }
        connectTimer?.cancel()
        connectTimer = nil
        let callback = connecting
        connecting = nil
        callback?(terminalError)
        let sendCallback = pendingSend
        pendingSend = nil
        sendCallback?(terminalError)
        let sends = queuedSends
        queuedSends.removeAll()
        for (_, callback) in sends { callback(terminalError) }
        _ = deliver()
        connection.cancel()
    }

    func close() {
        queue.async {
            self.buffer.removeAll()
            self.terminalError = SocketError.closed
            self.finish(SocketError.closed)
        }
    }
}
