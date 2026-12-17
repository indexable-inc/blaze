//! Hot-reload compiled-body metadata (`CompiledHotMeta`) pairing each compiled function's stable
//! [`Symbol`] with its deterministic [`FnSigHash`], checked body digest, and code length.
//!
//! Persisted alongside compiled entries in a fixed 92-byte little-endian binary frame
//! (`MAGIC = *b"bzhot01\0"`) so the incremental builder and slot launcher can compare
//! `old.sig_hash == new.sig_hash` in `O(1)` without re-parsing LIR or machine code.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_build::hot_sig::{FnSigHash, HotSigError, HotSwapDecision, check_hot_swap, fn_sig_hash_from_lir};
use blaze_code::record::Symbol;
use blaze_ids::ContentId;
use blaze_lir::Verified;

/// Fixed 8-byte magic header for encoded [`CompiledHotMeta`] records.
pub const HOT_META_MAGIC: [u8; 8] = *b"bzhot01\0";

/// Exact encoded byte size of one [`CompiledHotMeta`] record:
/// `8 (magic) + 32 (symbol) + 16 (sig_hash) + 32 (body_digest) + 4 (code_len) = 92`.
pub const HOT_META_ENCODED_LEN: usize = 8 + 32 + 16 + 32 + 4;

/// Compact hot-reload metadata attached to one compiled function body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompiledHotMeta {
    /// Stable function instance symbol (unchanged by body edits).
    pub symbol: Symbol,
    /// Deterministic 128-bit ABI signature hash (unchanged by body edits; changes on any ABI edit).
    pub sig_hash: FnSigHash,
    /// Digest of the checked body's tokens/reads (changes when body changes).
    pub body_digest: ContentId,
    /// Length in bytes of the emitted machine code payload.
    pub code_len: u32,
}

/// Outcome of comparing an already-loaded slot's [`CompiledHotMeta`] against a newly compiled one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotSwapVerdict {
    /// Identical symbol, ABI signature, and body digest: zero work needed.
    Unchanged,
    /// Same symbol and ABI signature (`old.sig_hash == new.sig_hash`), new body: safe `O(1)` live
    /// code-slot swap!
    HotSwapCodeOnly,
    /// ABI signature changed (`old.sig_hash != new.sig_hash`): refuse live swap loudly (Rule 3).
    RefuseAbiChanged { old: FnSigHash, new: FnSigHash },
    /// Symbol mismatch: the two records do not refer to the same function instance.
    RefuseSymbolMismatch { old: Symbol, new: Symbol },
}

/// Decode failure for [`CompiledHotMeta::decode`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotMetaDecodeError {
    /// Input slice was not exactly [`HOT_META_ENCODED_LEN`] bytes.
    BadLength { got: usize, expected: usize },
    /// Magic header did not equal [`HOT_META_MAGIC`].
    BadMagic([u8; 8]),
}

impl fmt::Display for HotMetaDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HotMetaDecodeError::BadLength { got, expected } => {
                write!(f, "hot meta decode: expected {expected} bytes, got {got}")
            }
            HotMetaDecodeError::BadMagic(m) => {
                write!(f, "hot meta decode: unrecognized magic {m:?}")
            }
        }
    }
}

impl std::error::Error for HotMetaDecodeError {}

impl CompiledHotMeta {
    /// Extracts [`CompiledHotMeta`] directly from a verified LIR function and its symbol/body metadata.
    pub fn from_lir(
        symbol: Symbol,
        func: Verified<'_>,
        body_digest: ContentId,
        code_len: u32,
    ) -> Result<Self, HotSigError> {
        let sig_hash = fn_sig_hash_from_lir(func)?;
        Ok(Self { symbol, sig_hash, body_digest, code_len })
    }

    /// `O(1)` hot-swap compatibility decision between `self` (currently loaded in slot) and `new`.
    #[inline]
    pub fn can_hot_swap_to(&self, new: &Self) -> HotSwapVerdict {
        if self.symbol != new.symbol {
            return HotSwapVerdict::RefuseSymbolMismatch { old: self.symbol, new: new.symbol };
        }
        match check_hot_swap(self.sig_hash, new.sig_hash) {
            HotSwapDecision::Compatible => {
                if self.body_digest == new.body_digest {
                    HotSwapVerdict::Unchanged
                } else {
                    HotSwapVerdict::HotSwapCodeOnly
                }
            }
            HotSwapDecision::AbiMismatch { old, new } => {
                HotSwapVerdict::RefuseAbiChanged { old, new }
            }
        }
    }

    /// Encodes this metadata into a fixed-size canonical little-endian byte array.
    pub const fn encode(&self) -> [u8; HOT_META_ENCODED_LEN] {
        let mut out = [0u8; HOT_META_ENCODED_LEN];
        let mut i = 0usize;
        while i < 8 {
            out[i] = HOT_META_MAGIC[i];
            i += 1;
        }
        let mut s = 0usize;
        while s < 32 {
            out[8 + s] = self.symbol.0[s];
            s += 1;
        }
        let sig = self.sig_hash.to_le_bytes();
        let mut h = 0usize;
        while h < 16 {
            out[40 + h] = sig[h];
            h += 1;
        }
        let mut b = 0usize;
        while b < 32 {
            out[56 + b] = self.body_digest.0[b];
            b += 1;
        }
        let cl = self.code_len.to_le_bytes();
        out[88] = cl[0];
        out[89] = cl[1];
        out[90] = cl[2];
        out[91] = cl[3];
        out
    }

    /// Decodes a canonical [`CompiledHotMeta`] from `bytes`, refusing bad magic or length loudly.
    pub fn decode(bytes: &[u8]) -> Result<Self, HotMetaDecodeError> {
        let bad_length = HotMetaDecodeError::BadLength { got: bytes.len(), expected: HOT_META_ENCODED_LEN };
        if bytes.len() != HOT_META_ENCODED_LEN {
            return Err(bad_length);
        }
        let (&magic, rest) = bytes.split_first_chunk::<8>().ok_or(bad_length)?;
        if magic != HOT_META_MAGIC {
            return Err(HotMetaDecodeError::BadMagic(magic));
        }
        let (&sym, rest) = rest.split_first_chunk::<32>().ok_or(bad_length)?;
        let (&sig, rest) = rest.split_first_chunk::<16>().ok_or(bad_length)?;
        let (&body, rest) = rest.split_first_chunk::<32>().ok_or(bad_length)?;
        let code_len = u32::from_le_bytes(rest.try_into().map_err(|_| bad_length)?);
        Ok(Self {
            symbol: Symbol(sym),
            sig_hash: FnSigHash::from_le_bytes(sig),
            body_digest: ContentId(body),
            code_len,
        })
    }
}

#[cfg(test)]
mod tests {
    use blaze_code::record::Symbol;
    use blaze_ids::ContentId;
    use blaze_lir::{
        BlockKind, Builder, Flags, Op, Ty,
        builder::{Full, Param, Variadic},
        func::Conv,
        verify_in,
    };
    use blaze_own::testing::heap;

    use super::{CompiledHotMeta, HotMetaDecodeError, HotSwapVerdict};

    #[test]
    fn hot_meta_round_trips_and_decides_hot_swap_vs_abi_refusal() {
        let h = heap();
        let a = h.alloc();
        let sym = Symbol::of_name("app::tick");

        let mut b1 = Builder::<_, Full>::new_in(64, a);
        let s1 = b1.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b1.set_signature(s1);
        let e1 = b1.create_block(BlockKind::Normal);
        b1.begin(e1);
        let p1 = b1.param(Ty::I32);
        let one = b1.iconst(Ty::I32, 1);
        let r1 = b1.binary(Op::Add, Flags::NONE, p1, one);
        b1.ret(&[r1]);
        let f1 = crate::must_ok(b1.finish(), "finish function");

        // Body-only edit: +1 -> *3
        let mut b2 = Builder::<_, Full>::new_in(64, a);
        let s2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b2.set_signature(s2);
        let e2 = b2.create_block(BlockKind::Normal);
        b2.begin(e2);
        let p2 = b2.param(Ty::I32);
        let three = b2.iconst(Ty::I32, 3);
        let r2 = b2.binary(Op::Mul, Flags::NONE, p2, three);
        b2.ret(&[r2]);
        let f2 = crate::must_ok(b2.finish(), "finish function");

        // Signature edit: i32 -> i64 param
        let mut b3 = Builder::<_, Full>::new_in(64, a);
        let s3 = b3.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
        b3.set_signature(s3);
        let e3 = b3.create_block(BlockKind::Normal);
        b3.begin(e3);
        let _p3 = b3.param(Ty::I64);
        let z = b3.iconst(Ty::I32, 0);
        b3.ret(&[z]);
        let f3 = crate::must_ok(b3.finish(), "finish function");

        let m1 = crate::must_ok(
            CompiledHotMeta::from_lir(sym, crate::must_ok(verify_in(f1.view(), a), "verify function 1"), ContentId([1; 32]), 64),
            "extract metadata for function 1",
        );
        let m2 = crate::must_ok(
            CompiledHotMeta::from_lir(sym, crate::must_ok(verify_in(f2.view(), a), "verify function 2"), ContentId([2; 32]), 72),
            "extract metadata for function 2",
        );
        let m3 = crate::must_ok(
            CompiledHotMeta::from_lir(sym, crate::must_ok(verify_in(f3.view(), a), "verify function 3"), ContentId([3; 32]), 48),
            "extract metadata for function 3",
        );

        assert_eq!(m1.can_hot_swap_to(&m1), HotSwapVerdict::Unchanged);
        assert_eq!(m1.can_hot_swap_to(&m2), HotSwapVerdict::HotSwapCodeOnly);
        assert!(matches!(m1.can_hot_swap_to(&m3), HotSwapVerdict::RefuseAbiChanged { .. }));

        let encoded = m2.encode();
        let decoded = crate::must_ok(CompiledHotMeta::decode(&encoded), "round-trip decode");
        assert_eq!(decoded, m2);

        let mut bad = encoded;
        bad[0] = b'X';
        assert!(matches!(CompiledHotMeta::decode(&bad), Err(HotMetaDecodeError::BadMagic(_))));
    }

    #[test]
    fn hot_state_attr_matches_blaze_and_bare_spellings() {
        use crate::front2::heads::is_hot_state_attr;
        assert!(is_hot_state_attr("blaze::hot_state"));
        assert!(is_hot_state_attr(" blaze :: hot_state "));
        assert!(is_hot_state_attr("hot_state"));
        assert!(!is_hot_state_attr("blaze::linear"));
        assert!(!is_hot_state_attr("clippy::hot_state"));
    }
}
