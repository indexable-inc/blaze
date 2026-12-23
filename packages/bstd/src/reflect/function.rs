use crate::digest::Blake3;
use crate::int::Cast;

/// Content identity of a function, its signature and its transitive pure callees.
/// Under Blaze, wrap [`super::fn_code_hash`] with [`Self::from_bytes`]. Host builds
/// must supply the digest explicitly. Include runtime captures in input equality and hashing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeDigest([u8; 32]);

impl CodeDigest {
    pub const ZERO: Self = Self([0u8; 32]);

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Hash a canonical encoding supplied by the caller. Include callee identities
    /// in `body_bytes` when the function calls other pure functions.
    pub fn derive_domain(domain: &[u8], body_bytes: &[u8]) -> Self {
        let mut hasher = Blake3::new_derive_key("bstd::reflect::code_digest::v1");
        for part in [domain, body_bytes] {
            let len = Cast::<usize, u64>::widen(part.len());
            hasher.update(&len.to_le_bytes()).update(part);
        }
        Self(hasher.finalize())
    }
}

/// One parameter in declaration order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FnParamInfo {
    pub name: &'static str,
    pub ty_name: &'static str,
}

/// Static metadata for one concrete function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FnInfo {
    pub name: &'static str,
    pub params: &'static [FnParamInfo],
    pub return_ty: &'static str,
    pub is_pure: bool,
    pub code_digest: CodeDigest,
}

/// A function descriptor. Manual implementations must keep purity and code
/// identity in sync with the implementation they describe.
pub trait ReflectFn {
    const INFO: FnInfo;
}

pub const fn fn_info<F: ReflectFn>() -> FnInfo {
    F::INFO
}

#[cfg(test)]
mod tests {
    use crate::reflect::{CodeDigest, FnInfo, FnParamInfo, ReflectFn, fn_info};

    struct IsEven;

    impl ReflectFn for IsEven {
        const INFO: FnInfo = FnInfo {
            name: "is_even",
            params: &[FnParamInfo { name: "n", ty_name: "u32" }],
            return_ty: "bool",
            is_pure: true,
            code_digest: CodeDigest::from_bytes([7; 32]),
        };
    }

    #[test]
    fn function_metadata_is_available_in_constants() {
        const INFO: FnInfo = fn_info::<IsEven>();
        assert_eq!(INFO, IsEven::INFO);
        assert_eq!(INFO.name, "is_even");
        assert_eq!(INFO.params, &[FnParamInfo { name: "n", ty_name: "u32" }]);
        assert_eq!(INFO.return_ty, "bool");
        assert!(INFO.is_pure);
        assert_eq!(INFO.code_digest.as_bytes(), &[7; 32]);
    }

    #[test]
    fn code_digest_frames_domain_and_body_separately() {
        let digest = CodeDigest::derive_domain(b"ab", b"c");
        assert_eq!(digest, CodeDigest::derive_domain(b"ab", b"c"));
        assert_eq!(digest, CodeDigest::from_bytes(*digest.as_bytes()));
        assert_ne!(digest, CodeDigest::derive_domain(b"ab", b"d"));
        assert_ne!(digest, CodeDigest::derive_domain(b"xy", b"c"));
        assert_ne!(digest, CodeDigest::derive_domain(b"a", b"bc"));
    }
}
