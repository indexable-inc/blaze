//! Boundary metadata shared by typed errors, erased errors and both renderers.

use core::fmt;

use super::TrailId;
use crate::secret::{Secret, SecretBytes};

/// Stable classification for service and command-line boundaries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    Caller,
    Auth,
    NotFound,
    Conflict,
    Overload,
    Internal,
}

struct Boundary {
    name: &'static str,
    http_status: u16,
    exit_code: u8,
}

impl Fault {
    // Keep the wire name, HTTP status and sysexits code in one exhaustive table.
    fn boundary(&self) -> Boundary {
        match self {
            Self::Caller => Boundary { name: "caller", http_status: 400, exit_code: 64 },
            Self::Auth => Boundary { name: "auth", http_status: 401, exit_code: 77 },
            Self::NotFound => Boundary { name: "not_found", http_status: 404, exit_code: 66 },
            Self::Conflict => Boundary { name: "conflict", http_status: 409, exit_code: 65 },
            Self::Overload => Boundary { name: "overload", http_status: 503, exit_code: 75 },
            Self::Internal => Boundary { name: "internal", http_status: 500, exit_code: 70 },
        }
    }

    pub fn as_str(&self) -> &'static str {
        self.boundary().name
    }

    pub fn http_status(&self) -> u16 {
        self.boundary().http_status
    }

    pub fn exit_code(&self) -> u8 {
        self.boundary().exit_code
    }
}

/// Retry advice is independent of the fault category.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retry {
    No,
    Immediate,
    AfterMs(u64),
}

/// Public guidance and an optional machine-applicable edit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorFix {
    pub summary: &'static str,
    pub replacement: Option<&'static str>,
    pub expected: Option<&'static str>,
    pub found: Option<&'static str>,
}

/// Closed field vocabulary. No arbitrary formatting callback can read a secret.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldValue {
    Text(&'static str),
    U64(u64),
    I64(i64),
    Bool(bool),
    Redacted,
}

impl<T> From<&Secret<T>> for FieldValue {
    fn from(_: &Secret<T>) -> Self {
        Self::Redacted
    }
}

impl<const N: usize> From<&SecretBytes<N>> for FieldValue {
    fn from(_: &SecretBytes<N>) -> Self {
        Self::Redacted
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrailField {
    pub key: &'static str,
    pub value: FieldValue,
}

impl TrailField {
    /// Passing a borrowed secret stores only the redaction marker.
    pub fn new(key: &'static str, value: impl Into<FieldValue>) -> Self {
        Self { key, value: value.into() }
    }
}

/// Stream typed fields in declaration order, propagating writer failures.
pub trait FieldVisitor {
    fn field(&mut self, field: TrailField) -> fmt::Result;
}

/// Provide public static diagnostics. Pass sensitive data through
/// [`TrailField::new`] as a borrowed secret when visiting fields.
pub trait ErrorMeta {
    fn fault(&self) -> Fault;
    fn error_name(&self) -> &'static str;

    fn retry(&self) -> Retry {
        Retry::No
    }

    fn fix(&self) -> Option<ErrorFix> {
        None
    }

    fn summary(&self) -> &'static str {
        self.error_name()
    }

    fn visit_fields(&self, _visitor: &mut dyn FieldVisitor) -> fmt::Result {
        Ok(())
    }
}

/// Owned boundary snapshot. Place any fields needed after erasure on the
/// trail. Only public metadata is copied here, without formatting the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErasedError {
    pub trail_id: TrailId,
    fault: Fault,
    retry: Retry,
    error_name: &'static str,
    fix: Option<ErrorFix>,
    summary: &'static str,
}

impl ErasedError {
    pub fn from_meta<E: ErrorMeta + ?Sized>(err: &E, trail_id: TrailId) -> Self {
        Self {
            trail_id,
            fault: err.fault(),
            retry: err.retry(),
            error_name: err.error_name(),
            fix: err.fix(),
            summary: err.summary(),
        }
    }
}

impl ErrorMeta for ErasedError {
    fn fault(&self) -> Fault {
        self.fault
    }

    fn retry(&self) -> Retry {
        self.retry
    }

    fn error_name(&self) -> &'static str {
        self.error_name
    }

    fn fix(&self) -> Option<ErrorFix> {
        self.fix
    }

    fn summary(&self) -> &'static str {
        self.summary
    }
}

impl fmt::Display for ErasedError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.summary)
    }
}

#[cfg(test)]
mod tests {
    use super::{Fault, FieldValue, TrailField};
    use crate::secret::{Secret, SecretBytes};

    #[test]
    fn boundary_codes_are_stable() {
        for (fault, name, status, code) in [
            (Fault::Caller, "caller", 400, 64),
            (Fault::Auth, "auth", 401, 77),
            (Fault::NotFound, "not_found", 404, 66),
            (Fault::Conflict, "conflict", 409, 65),
            (Fault::Overload, "overload", 503, 75),
            (Fault::Internal, "internal", 500, 70),
        ] {
            assert_eq!(fault.as_str(), name);
            assert_eq!(fault.http_status(), status);
            assert_eq!(fault.exit_code(), code);
        }
    }

    #[test]
    fn redaction_discards_the_reference_before_storage() {
        let token = TrailField::new("token", &SecretBytes::new(*b"hidden"));
        let scalar = TrailField::new("scalar", &Secret::new(123_u64));
        assert_eq!(token.value, FieldValue::Redacted);
        assert_eq!(scalar.value, FieldValue::Redacted);
    }
}
