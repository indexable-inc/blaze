//! Typed, lossless error hierarchy for `blaze-tls`.
//!
//! Every failure names the exact layer, protocol field, or verification step that failed
//! so callers never receive an opaque generic error.

#![blaze::sans_io]

use core::fmt;

/// TLS 1.3 Alert descriptions (RFC 8446 §6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AlertDescription {
    CloseNotify,
    UnexpectedMessage,
    BadRecordMac,
    RecordOverflow,
    HandshakeFailure,
    BadCertificate,
    UnsupportedCertificate,
    CertificateRevoked,
    CertificateExpired,
    CertificateUnknown,
    IllegalParameter,
    UnknownCa,
    AccessDenied,
    DecodeError,
    DecryptError,
    ProtocolVersion,
    InsufficientSecurity,
    InternalError,
    InappropriateFallback,
    UserCanceled,
    MissingExtension,
    UnsupportedExtension,
    UnrecognizedName,
    BadCertificateStatusResponse,
    UnknownPskIdentity,
    CertificateRequired,
    NoApplicationProtocol,
    Other(u8),
}

impl AlertDescription {
    /// Decode a wire alert description byte.
    #[must_use]
    pub const fn from_u8(byte: u8) -> Self {
        match byte {
            0 => Self::CloseNotify,
            10 => Self::UnexpectedMessage,
            20 => Self::BadRecordMac,
            22 => Self::RecordOverflow,
            40 => Self::HandshakeFailure,
            42 => Self::BadCertificate,
            43 => Self::UnsupportedCertificate,
            44 => Self::CertificateRevoked,
            45 => Self::CertificateExpired,
            46 => Self::CertificateUnknown,
            47 => Self::IllegalParameter,
            48 => Self::UnknownCa,
            49 => Self::AccessDenied,
            50 => Self::DecodeError,
            51 => Self::DecryptError,
            70 => Self::ProtocolVersion,
            71 => Self::InsufficientSecurity,
            80 => Self::InternalError,
            86 => Self::InappropriateFallback,
            90 => Self::UserCanceled,
            109 => Self::MissingExtension,
            110 => Self::UnsupportedExtension,
            112 => Self::UnrecognizedName,
            113 => Self::BadCertificateStatusResponse,
            115 => Self::UnknownPskIdentity,
            116 => Self::CertificateRequired,
            120 => Self::NoApplicationProtocol,
            other => Self::Other(other),
        }
    }

    /// Encode to its wire alert byte.
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::CloseNotify => 0,
            Self::UnexpectedMessage => 10,
            Self::BadRecordMac => 20,
            Self::RecordOverflow => 22,
            Self::HandshakeFailure => 40,
            Self::BadCertificate => 42,
            Self::UnsupportedCertificate => 43,
            Self::CertificateRevoked => 44,
            Self::CertificateExpired => 45,
            Self::CertificateUnknown => 46,
            Self::IllegalParameter => 47,
            Self::UnknownCa => 48,
            Self::AccessDenied => 49,
            Self::DecodeError => 50,
            Self::DecryptError => 51,
            Self::ProtocolVersion => 70,
            Self::InsufficientSecurity => 71,
            Self::InternalError => 80,
            Self::InappropriateFallback => 86,
            Self::UserCanceled => 90,
            Self::MissingExtension => 109,
            Self::UnsupportedExtension => 110,
            Self::UnrecognizedName => 112,
            Self::BadCertificateStatusResponse => 113,
            Self::UnknownPskIdentity => 115,
            Self::CertificateRequired => 116,
            Self::NoApplicationProtocol => 120,
            Self::Other(b) => b,
        }
    }
}

impl fmt::Display for AlertDescription {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::CloseNotify => f.write_str("close_notify"),
            Self::UnexpectedMessage => f.write_str("unexpected_message"),
            Self::BadRecordMac => f.write_str("bad_record_mac"),
            Self::RecordOverflow => f.write_str("record_overflow"),
            Self::HandshakeFailure => f.write_str("handshake_failure"),
            Self::BadCertificate => f.write_str("bad_certificate"),
            Self::UnsupportedCertificate => f.write_str("unsupported_certificate"),
            Self::CertificateRevoked => f.write_str("certificate_revoked"),
            Self::CertificateExpired => f.write_str("certificate_expired"),
            Self::CertificateUnknown => f.write_str("certificate_unknown"),
            Self::IllegalParameter => f.write_str("illegal_parameter"),
            Self::UnknownCa => f.write_str("unknown_ca"),
            Self::AccessDenied => f.write_str("access_denied"),
            Self::DecodeError => f.write_str("decode_error"),
            Self::DecryptError => f.write_str("decrypt_error"),
            Self::ProtocolVersion => f.write_str("protocol_version"),
            Self::InsufficientSecurity => f.write_str("insufficient_security"),
            Self::InternalError => f.write_str("internal_error"),
            Self::InappropriateFallback => f.write_str("inappropriate_fallback"),
            Self::UserCanceled => f.write_str("user_canceled"),
            Self::MissingExtension => f.write_str("missing_extension"),
            Self::UnsupportedExtension => f.write_str("unsupported_extension"),
            Self::UnrecognizedName => f.write_str("unrecognized_name"),
            Self::BadCertificateStatusResponse => f.write_str("bad_certificate_status_response"),
            Self::UnknownPskIdentity => f.write_str("unknown_psk_identity"),
            Self::CertificateRequired => f.write_str("certificate_required"),
            Self::NoApplicationProtocol => f.write_str("no_application_protocol"),
            Self::Other(code) => write!(f, "alert({code})"),
        }
    }
}

/// Errors from the TLS 1.3 record layer (RFC 8446 §5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordError {
    /// Record payload exceeded the maximum permitted plaintext size (16384 bytes).
    OversizedPlaintext { len: usize, max: usize },
    /// Encrypted record payload exceeded the maximum permitted ciphertext size (16640 bytes).
    OversizedCiphertext { len: usize, max: usize },
    /// Encrypted record payload was shorter than minimum (1-byte content type + 16-byte AEAD tag).
    TruncatedCiphertext { len: usize },
    /// Unknown or disallowed outer record content type byte.
    InvalidContentType(u8),
    /// Unknown or disallowed inner decrypted content type byte.
    InvalidInnerContentType(u8),
    /// Legacy record version was not valid for TLS 1.3.
    BadRecordVersion(u16),
    /// AEAD authentication tag verification failed.
    DecryptionFailed,
    /// Decrypted inner plaintext contained only zero padding and no content type byte.
    EmptyInnerPlaintext,
    /// Record sequence number reached `u64::MAX` (nonce reuse prevented).
    SequenceOverflow,
    /// Malformed middlebox compatibility `ChangeCipherSpec` record.
    InvalidChangeCipherSpec,
    /// Unexpected plaintext record received after encryption was enabled.
    UnexpectedPlaintextRecord(u8),
    /// Output buffer had insufficient space to frame the record.
    OutputBufferFull,
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OversizedPlaintext { len, max } => {
                write!(f, "TLS record plaintext length {len} exceeds limit {max}")
            }
            Self::OversizedCiphertext { len, max } => {
                write!(f, "TLS record ciphertext length {len} exceeds limit {max}")
            }
            Self::TruncatedCiphertext { len } => {
                write!(f, "TLS encrypted record payload length {len} is shorter than 17 bytes")
            }
            Self::InvalidContentType(ct) => write!(f, "invalid TLS record content type 0x{ct:02x}"),
            Self::InvalidInnerContentType(ct) => {
                write!(f, "invalid TLS 1.3 inner content type 0x{ct:02x}")
            }
            Self::BadRecordVersion(v) => write!(f, "unexpected TLS record version 0x{v:04x}"),
            Self::DecryptionFailed => f.write_str("TLS 1.3 record AEAD authentication failed"),
            Self::EmptyInnerPlaintext => {
                f.write_str("TLS 1.3 decrypted record had all-zero inner plaintext")
            }
            Self::SequenceOverflow => f.write_str("TLS 1.3 record sequence number exhausted"),
            Self::InvalidChangeCipherSpec => {
                f.write_str("invalid middlebox ChangeCipherSpec record")
            }
            Self::UnexpectedPlaintextRecord(ct) => {
                write!(f, "unexpected unencrypted TLS record type 0x{ct:02x} during encrypted state")
            }
            Self::OutputBufferFull => f.write_str("TLS record output buffer full"),
        }
    }
}

impl core::error::Error for RecordError {}

/// Errors from ASN.1 DER parsing and X.509 v3 certificate chain / hostname verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum X509Error {
    /// Truncated DER input.
    UnexpectedEof,
    /// Unexpected ASN.1 tag byte.
    UnexpectedTag { expected: u8, got: u8 },
    /// Non-canonical, indefinite, or overflowing DER length encoding.
    InvalidDerLength,
    /// Trailing unconsumed bytes after a DER element.
    TrailingData,
    /// Non-canonical or malformed BIT STRING (e.g. non-zero unused bits where forbidden).
    InvalidBitString,
    /// Malformed or unsupported OID encoding.
    InvalidOid,
    /// Unsupported X.509 version number.
    UnsupportedVersion(u8),
    /// Outer `signatureAlgorithm` does not match `TBSCertificate.signature`.
    SignatureAlgorithmMismatch,
    /// Unsupported certificate signature algorithm OID or parameters.
    UnsupportedSignatureAlgorithm,
    /// Unsupported SubjectPublicKeyInfo algorithm or curve.
    UnsupportedPublicKey,
    /// Malformed public key bytes (e.g. wrong point length or bad DER RSAPublicKey).
    InvalidPublicKey,
    /// Ed25519 rejected the certificate's encoded verification key.
    Ed25519Key(blaze_ed25519::Refused),
    /// Malformed UTCTime or GeneralizedTime field or inverted validity interval.
    InvalidValidityTime,
    /// Certificate is not yet valid (`now_unix_secs < not_before`).
    NotYetValid { now: u64, not_before: u64 },
    /// Certificate has expired (`now_unix_secs > not_after`).
    Expired { now: u64, not_after: u64 },
    /// Duplicate extension OID inside a single certificate.
    DuplicateExtension,
    /// Unrecognized critical X.509 extension (must fail closed per RFC 5280 §4.2).
    UnsupportedCriticalExtension,
    /// Malformed extension payload.
    InvalidExtension(&'static str),
    /// Leaf certificate lacks a matching SubjectAltName for the requested server name.
    HostnameMismatch,
    /// Leaf certificate ExtendedKeyUsage does not permit `id-kp-serverAuth`.
    InvalidExtendedKeyUsage,
    /// Leaf certificate KeyUsage does not permit `digitalSignature`.
    InvalidKeyUsage,
    /// Intermediate CA lacks `BasicConstraints cA = true` or `keyCertSign`, or violates `pathLen`.
    InvalidCaConstraints,
    /// Certificate signature failed cryptographic verification.
    BadSignature,
    /// Chain could not be linked to any trusted root in `RootStore`.
    UnknownIssuer,
    /// Certificate chain exceeded maximum verification depth.
    ChainTooDeep,
    /// Root certificate store reached its fixed inline capacity.
    RootStoreFull,
}

impl fmt::Display for X509Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnexpectedEof => f.write_str("X.509 DER: unexpected end of input"),
            Self::UnexpectedTag { expected, got } => {
                write!(f, "X.509 DER: expected tag 0x{expected:02x}, got 0x{got:02x}")
            }
            Self::InvalidDerLength => f.write_str("X.509 DER: non-canonical or invalid length"),
            Self::TrailingData => f.write_str("X.509 DER: trailing bytes inside constructed value"),
            Self::InvalidBitString => f.write_str("X.509 DER: invalid BIT STRING encoding"),
            Self::InvalidOid => f.write_str("X.509 DER: invalid OID"),
            Self::UnsupportedVersion(v) => write!(f, "X.509: unsupported certificate version {v}"),
            Self::SignatureAlgorithmMismatch => {
                f.write_str("X.509: outer signatureAlgorithm disagrees with tbsCertificate.signature")
            }
            Self::UnsupportedSignatureAlgorithm => {
                f.write_str("X.509: unsupported certificate signature algorithm")
            }
            Self::UnsupportedPublicKey => f.write_str("X.509: unsupported SubjectPublicKeyInfo algorithm"),
            Self::InvalidPublicKey => f.write_str("X.509: malformed public key encoding"),
            Self::Ed25519Key(reason) => write!(f, "X.509: {reason}"),
            Self::InvalidValidityTime => f.write_str("X.509: malformed validity timestamp"),
            Self::NotYetValid { now, not_before } => {
                write!(f, "X.509: certificate not yet valid (now={now}, not_before={not_before})")
            }
            Self::Expired { now, not_after } => {
                write!(f, "X.509: certificate expired (now={now}, not_after={not_after})")
            }
            Self::DuplicateExtension => f.write_str("X.509: duplicate extension OID"),
            Self::UnsupportedCriticalExtension => {
                f.write_str("X.509: unrecognized critical extension refused")
            }
            Self::InvalidExtension(what) => write!(f, "X.509: invalid {what} extension"),
            Self::HostnameMismatch => {
                f.write_str("X.509: server certificate SubjectAltName does not match server name")
            }
            Self::InvalidExtendedKeyUsage => {
                f.write_str("X.509: leaf ExtendedKeyUsage does not permit serverAuth")
            }
            Self::InvalidKeyUsage => {
                f.write_str("X.509: leaf KeyUsage does not permit digitalSignature")
            }
            Self::InvalidCaConstraints => {
                f.write_str("X.509: CA certificate violated BasicConstraints/KeyUsage/pathLen")
            }
            Self::BadSignature => f.write_str("X.509: certificate signature verification failed"),
            Self::UnknownIssuer => {
                f.write_str("X.509: certificate chain does not terminate at a trusted root")
            }
            Self::ChainTooDeep => f.write_str("X.509: certificate chain exceeds maximum depth"),
            Self::RootStoreFull => f.write_str("X.509: root certificate store capacity reached"),
        }
    }
}

impl core::error::Error for X509Error {}

impl From<core::array::TryFromSliceError> for X509Error {
    fn from(_: core::array::TryFromSliceError) -> Self {
        Self::InvalidPublicKey
    }
}

/// Errors from the TLS 1.3 handshake state machine (RFC 8446 §4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HandshakeError {
    /// Received an unexpected handshake message type in the current state.
    UnexpectedMessage { expected: &'static str, got: u8 },
    /// Malformed handshake message body.
    MalformedMessage(&'static str),
    /// Server negotiated an unsupported TLS version (only TLS 1.3 `0x0304` is accepted).
    UnsupportedVersion(u16),
    /// Server chose a cipher suite not offered by the client.
    UnsupportedCipherSuite(u16),
    /// Server chose a key-exchange group not offered or permitted.
    UnsupportedGroup(u16),
    /// Server used a signature scheme not permitted for TLS 1.3 `CertificateVerify`.
    UnsupportedSignatureScheme(u16),
    /// Server key share was malformed or produced a low-order/weak shared secret.
    InvalidKeyShare,
    /// ML-KEM rejected the peer's hybrid key share.
    MlKem(blaze_pqc::ml_kem::MlKemError),
    /// Invalid field in `ServerHello` (version, compression, session id echo, etc.).
    InvalidServerHello(&'static str),
    /// Server sent a second `HelloRetryRequest` (forbidden by RFC 8446 §4.1.4).
    SecondHelloRetryRequest,
    /// Invalid or unsupported `HelloRetryRequest`.
    InvalidHelloRetryRequest(&'static str),
    /// Required TLS 1.3 extension was missing.
    MissingExtension(u16),
    /// Duplicate or forbidden extension appeared in a handshake message.
    UnexpectedExtension(u16),
    /// Server negotiated an ALPN protocol the client did not offer.
    InvalidAlpn,
    /// Server sent an empty `Certificate` list.
    EmptyCertificateChain,
    /// `CertificateVerify` signature did not verify over the handshake transcript.
    InvalidCertificateVerify,
    /// Server `Finished` verify_data did not match in constant time.
    InvalidFinishedMac,
    /// Handshake message exceeded the bounded reassembly buffer.
    MessageTooLarge { len: usize, max: usize },
    /// Server violated the client's cryptographic negotiation policy (e.g. `PostQuantumRequired`).
    PolicyViolation(&'static str),
    /// Internal fixed serialization buffer had insufficient space.
    BufferTooSmall,
}

impl HandshakeError {
    /// QUIC requires a transport protocol violation at a CRYPTO level boundary (§4.1.3).
    pub const QUIC_TRAILING_CRYPTO: Self =
        Self::MalformedMessage("trailing CRYPTO bytes at level change");

    /// QUIC tickets must use the early-data sentinel (RFC 9001 §4.6.1).
    pub const QUIC_INVALID_EARLY_DATA_SIZE: Self =
        Self::MalformedMessage("QUIC NST max_early_data_size != 0xffffffff");
}

impl fmt::Display for HandshakeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnexpectedMessage { expected, got } => {
                write!(f, "TLS 1.3 handshake: expected {expected}, got message type {got}")
            }
            Self::MalformedMessage(what) => write!(f, "TLS 1.3 handshake: malformed {what}"),
            Self::UnsupportedVersion(v) => {
                write!(f, "TLS 1.3 handshake: unsupported protocol version 0x{v:04x}")
            }
            Self::UnsupportedCipherSuite(cs) => {
                write!(f, "TLS 1.3 handshake: unoffered or unsupported cipher suite 0x{cs:04x}")
            }
            Self::UnsupportedGroup(g) => {
                write!(f, "TLS 1.3 handshake: unsupported key-exchange group 0x{g:04x}")
            }
            Self::UnsupportedSignatureScheme(s) => {
                write!(f, "TLS 1.3 handshake: unsupported CertificateVerify scheme 0x{s:04x}")
            }
            Self::InvalidKeyShare => f.write_str("TLS 1.3 handshake: invalid or weak peer key share"),
            Self::MlKem(reason) => write!(f, "TLS 1.3 handshake: {reason}"),
            Self::InvalidServerHello(why) => write!(f, "TLS 1.3 handshake: invalid ServerHello ({why})"),
            Self::SecondHelloRetryRequest => {
                f.write_str("TLS 1.3 handshake: peer sent a second HelloRetryRequest")
            }
            Self::InvalidHelloRetryRequest(why) => {
                write!(f, "TLS 1.3 handshake: invalid HelloRetryRequest ({why})")
            }
            Self::MissingExtension(ext) => {
                write!(f, "TLS 1.3 handshake: missing required extension 0x{ext:04x}")
            }
            Self::UnexpectedExtension(ext) => {
                write!(f, "TLS 1.3 handshake: unexpected or duplicate extension 0x{ext:04x}")
            }
            Self::InvalidAlpn => {
                f.write_str("TLS 1.3 handshake: server selected an ALPN protocol not offered")
            }
            Self::EmptyCertificateChain => {
                f.write_str("TLS 1.3 handshake: server sent an empty certificate list")
            }
            Self::InvalidCertificateVerify => {
                f.write_str("TLS 1.3 handshake: CertificateVerify signature verification failed")
            }
            Self::InvalidFinishedMac => {
                f.write_str("TLS 1.3 handshake: server Finished MAC verification failed")
            }
            Self::MessageTooLarge { len, max } => {
                write!(f, "TLS 1.3 handshake: message length {len} exceeds limit {max}")
            }
            Self::PolicyViolation(why) => write!(f, "TLS 1.3 policy violation: {why}"),
            Self::BufferTooSmall => f.write_str("TLS 1.3 handshake: serialization buffer too small"),
        }
    }
}

impl core::error::Error for HandshakeError {}

impl From<core::num::TryFromIntError> for HandshakeError {
    fn from(_: core::num::TryFromIntError) -> Self {
        Self::BufferTooSmall
    }
}

impl From<blaze_pqc::nist_ecc::InvalidEccInput> for HandshakeError {
    fn from(_: blaze_pqc::nist_ecc::InvalidEccInput) -> Self {
        Self::InvalidKeyShare
    }
}

/// Top-level error returned by `blaze-tls`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlsError {
    /// Server name was not a valid DNS name or IP address.
    InvalidServerName,
    /// Record framing or AEAD decryption error.
    Record(RecordError),
    /// Handshake protocol or cryptographic verification error.
    Handshake(HandshakeError),
    /// X.509 certificate chain or hostname verification error.
    Certificate(X509Error),
    /// Peer sent a TLS alert (other than graceful `close_notify`).
    AlertReceived { level: u8, description: AlertDescription },
    /// Connection was already closed or failed fatally.
    ConnectionClosed,
    /// Internal inbound/outbound buffer is temporarily full; drain before feeding more.
    BufferFull,
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidServerName => f.write_str("TLS: invalid server name"),
            Self::Record(e) => fmt::Display::fmt(&e, f),
            Self::Handshake(e) => fmt::Display::fmt(&e, f),
            Self::Certificate(e) => fmt::Display::fmt(&e, f),
            Self::AlertReceived { level, description } => {
                write!(f, "TLS alert received (level={level}): {description}")
            }
            Self::ConnectionClosed => f.write_str("TLS connection is closed"),
            Self::BufferFull => f.write_str("TLS internal buffer is full"),
        }
    }
}

impl core::error::Error for TlsError {}

impl From<RecordError> for TlsError {
    fn from(e: RecordError) -> Self {
        Self::Record(e)
    }
}

impl From<HandshakeError> for TlsError {
    fn from(e: HandshakeError) -> Self {
        Self::Handshake(e)
    }
}

impl From<X509Error> for TlsError {
    fn from(e: X509Error) -> Self {
        Self::Certificate(e)
    }
}
