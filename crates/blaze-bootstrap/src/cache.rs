//! Identity and framing of a single bootstrap function's sealed machine code.
//! The host supplies storage. A cache hit must already be a verified record.

use blaze_build::SiteGap;
use blaze_code::record::{Space, Target, TrapSource};
use blaze_export::Tier;
use blaze_ids::{ContentId, Hasher};
use blaze_lir::Verified;
use blaze_lir::func::RefKind;
use blaze_lir::legalize::SoftFloat;
use blaze_own::Alloc;
use blaze_tier::record::{Declares, read};
use blaze_tier::{Arch, Named, Names, Os, Outside, RoutinePlaces};

use crate::guarded::Buffer;
use crate::target::TargetSpec;

pub const CACHE_KEY_DOMAIN: &str = "blaze-bootstrap-fn-v2";
/// Bump whenever emission, optimization, sealing or position patching changes.
pub const COMPILER_CODEGEN_VERSION: &str = "blaze-bootstrap-codegen-v3";
pub const ENTRY_MAGIC: [u8; 8] = *b"BZFN02\0\0";
const ENTRY_DOMAIN: &str = "blaze-bootstrap-fn-entry-v2";
const HEADER: usize = 8 + 32 + 4 + 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnCacheKey(pub [u8; 32]);

impl FnCacheKey {
    pub fn shard_byte(&self) -> u8 {
        let [first, ..] = self.0;
        first
    }

    pub fn to_hex(&self) -> [u8; 64] {
        blaze_hex::encode_array(&self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FnCacheStats {
    pub hits: usize,
    pub misses: usize,
    pub stores: usize,
    pub corrupt: usize,
}

pub trait FnCodeCache: Sync {
    /// Return the verified record and the length of its machine code alone.
    fn get<'a>(&self, key: &FnCacheKey, alloc: Alloc<'a>) -> Option<(Buffer<'a, u8>, usize)>;
    fn put(&self, key: &FnCacheKey, record_bytes: &[u8]);
    fn stats(&self) -> FnCacheStats;
}

fn hash_name(h: &mut Hasher, names: &dyn Names, declares: &dyn Declares, outside: Outside) {
    match names.name(outside) {
        None => {
            h.part(&[0]);
        }
        Some(Named::C(name)) => {
            h.part(&[1]).part(name.as_bytes());
        }
        Some(Named::Symbol(symbol)) => {
            h.part(&[2]).part(&symbol.0);
            let space = match outside {
                Outside::Func(_) | Outside::TlsGetter => Space::Func,
                Outside::Static(_) | Outside::TlsDesc => Space::Static,
                Outside::Vtable(_) => Space::Vtable,
                Outside::Tls(_) => Space::Tls,
            };
            if let Some(row) = declares.declared(Target { space, symbol }) {
                h.part(&[1, row.kind.byte()]).part(&row.item.to_le_bytes()).part(row.name);
            } else {
                h.part(&[0]);
            }
        }
        Some(Named::WeakC(name)) => {
            h.part(&[3]).part(name.as_bytes());
        }
    }
}

#[derive(Debug)]
pub enum CacheKeyError {
    Position(SiteGap),
    InvalidRefKind(u32),
}

/// Key the final post-inline body and all late-bound inputs to the record.
pub fn compute_fn_cache_key<F>(
    compiler_codegen_version: &str,
    target: TargetSpec,
    tier: Tier,
    verified: Verified<'_>,
    names: &dyn Names,
    declares: &dyn Declares,
    traps: &[TrapSource],
    mut resolve_pos: F,
    scratch: Alloc<'_>,
) -> Result<FnCacheKey, CacheKeyError>
where
    F: FnMut(u128, u32) -> Result<(u32, u32), SiteGap>,
{
    let mut h = Hasher::new(CACHE_KEY_DOMAIN);
    let machine = target.machine();
    h.part(compiler_codegen_version.as_bytes()).part(&blaze_tier::record::MAGIC);
    // Stage builds can invalidate emission and lowering independently of the version.
    let digests: [Option<&str>; 5] = [
        option_env!("BLAZE_STAGE_CODEGEN_DIGEST"),
        option_env!("BLAZE_STAGE_LOWER_DIGEST"),
        // The Blaze CLI supplies stage digests under these names.
        option_env!("BLAZE_STAGE_CODE_BUILDER_DIGEST"),
        option_env!("BLAZE_STAGE_LOWERING_DIGEST"),
        // blaze-export materializes source positions before the record is cached.
        option_env!("BLAZE_STAGE_NATIVE_DIGEST"),
    ];
    for digest in digests {
        match digest {
            Some(value) => h.part(&[1]).part(value.as_bytes()),
            None => h.part(&[0]),
        };
    }
    h.part(target.triple().as_bytes())
        .part(&[match machine.arch {
            Arch::Arm64 => 0,
            Arch::X86_64 => 1,
            Arch::Nvptx64 => 2,
            Arch::Amdgpu => 3,
        }])
        .part(&[match machine.os {
            Os::MacOs => 0,
            Os::Linux => 1,
            Os::Device => 2,
            Os::Windows => 3,
        }])
        .part(&machine.features.to_le_bytes())
        .part(&[match tier {
            Tier::Fast => 0,
            Tier::Optimized => 1,
        }]);

    // persist::write_columns uses the same columns! list as View, plus Head.
    let view = verified.view();
    h.part(blaze_lir::persist::to_bytes_in(&view, scratch).as_slice());
    for rec in view.refs {
        let kind = RefKind::from_word(rec.kind).ok_or(CacheKeyError::InvalidRefKind(rec.kind))?;
        let outside = match kind {
            RefKind::Func => Outside::Func(rec.place),
            RefKind::Static => Outside::Static(rec.place),
            RefKind::Vtable => Outside::Vtable(rec.place),
            RefKind::Tls => Outside::Tls(rec.place),
            RefKind::Data => continue, // Local bytes and relocations are in the LIR.
        };
        hash_name(&mut h, names, declares, outside);
    }
    hash_name(&mut h, names, declares, Outside::TlsDesc);
    hash_name(&mut h, names, declares, Outside::TlsGetter);
    let routines = names.routines();
    if routines == RoutinePlaces::NONE {
        h.part(&[0]);
    } else {
        h.part(&[1]);
        for routine in SoftFloat::ALL {
            if let Some(place) = routines.place(routine) {
                h.part(&place.to_le_bytes());
                hash_name(&mut h, names, declares, Outside::Func(place));
            } else {
                h.part(&[]);
            }
        }
    }

    // A moved caller can have identical item-relative LIR but different
    // line/column words in its final Location data, even without a trap.
    for pos in view.data_positions {
        let (line, col) = resolve_pos(pos.item_key(), pos.site).map_err(CacheKeyError::Position)?;
        h.part(&line.to_le_bytes()).part(&col.to_le_bytes());
    }
    h.part(&crate::len64(traps.len()).to_le_bytes());
    for trap in traps {
        h.part(&trap.ordinal.to_le_bytes()).part(&[trap.kind.wire_byte()]);
        if let Some(subject) = trap.subject {
            h.part(&[1]).part(&subject.item.to_le_bytes()).part(&subject.count.to_le_bytes());
            for value in subject.discriminants {
                h.part(&value.to_le_bytes());
            }
        } else {
            h.part(&[0]);
        }
        if let Some((item, offset)) = trap.site {
            let (line, col) = resolve_pos(item, offset).map_err(CacheKeyError::Position)?;
            h.part(&[1]).part(&item.to_le_bytes()).part(&offset.to_le_bytes())
                .part(&line.to_le_bytes()).part(&col.to_le_bytes());
        } else {
            h.part(&[0]);
        }
    }
    Ok(FnCacheKey(h.finish().0))
}

#[derive(Debug)]
pub enum CacheFrameError {
    RecordTooLarge(usize),
    Allocation(blaze_own::AllocFailure),
}

// A torn write can pair one key with another record and its intact checksum.
fn entry_digest(key: &FnCacheKey, payload: &[u8]) -> ContentId {
    Hasher::new(ENTRY_DOMAIN).part(&key.0).part(payload).finish()
}

pub fn encode_cache_entry<'a>(
    key: &FnCacheKey,
    record_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, u8>, CacheFrameError> {
    let size = record_bytes.len();
    let len = u32::try_from(size).map_err(|_| CacheFrameError::RecordTooLarge(size))?;
    let capacity = HEADER.checked_add(size).ok_or(CacheFrameError::RecordTooLarge(size))?;
    let mut frame = Buffer::try_with_capacity_in(capacity, alloc).map_err(CacheFrameError::Allocation)?;
    frame.extend_from_slice(&ENTRY_MAGIC);
    frame.extend_from_slice(&key.0);
    frame.extend_from_slice(&len.to_le_bytes());
    frame.extend_from_slice(&entry_digest(key, record_bytes).0);
    frame.extend_from_slice(record_bytes);
    Ok(frame)
}

/// Treat incomplete writes, mismatched keys and invalid inner records as misses.
pub fn decode_cache_entry<'a>(
    expected_key: &FnCacheKey,
    frame: &[u8],
    alloc: Alloc<'a>,
) -> Option<(Buffer<'a, u8>, usize)> {
    let payload = frame.get(HEADER..)?;
    if frame.get(..8)? != &ENTRY_MAGIC || frame.get(8..40)? != &expected_key.0 {
        return None;
    }
    let len = u32::from_le_bytes(frame.get(40..44)?.try_into().ok()?);
    if payload.len() != crate::index(len)
        || frame.get(44..HEADER)? != &entry_digest(expected_key, payload).0
    {
        return None;
    }
    let code_bytes = read(payload).ok()?.code().len();
    Some((Buffer::from_slice_in(payload, alloc), code_bytes))
}

#[cfg(test)]
mod tests {
    use super::{
        COMPILER_CODEGEN_VERSION, Declares, Named, Names, Outside, RefKind, RoutinePlaces,
        Space, Target, TargetSpec, Tier, TrapSource, compute_fn_cache_key, decode_cache_entry,
        encode_cache_entry,
    };
    use blaze_code::record::{Symbol, TrapKind};
    use blaze_lir::builder::{DataPosition, Param, Variadic};
    use blaze_lir::func::{Conv, PositionField};
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};
    use blaze_own::HeapArena;
    use blaze_tier::record::{Declare, DeclaredKind, Emitted, encoded, seal_x86_64};

    struct Directory {
        callee: Named<'static>,
        declaration: &'static [u8],
    }

    impl Names for Directory {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            (of == Outside::Func(0)).then_some(self.callee)
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    impl Declares for Directory {
        fn declared(&self, target: Target) -> Option<Declare<'_>> {
            (target.space == Space::Func).then_some(Declare {
                kind: DeclaredKind::Instance, item: 7, name: self.declaration,
            })
        }
    }

    #[test]
    fn late_bound_inputs_invalidate_the_frame() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let result = [Param::of(Ty::I32)];
        let sig = b.sig(Conv::C, Variadic::No, &[], &result);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let pos = DataPosition { offset: 0, item: 9, site: 3, field: PositionField::Line };
        let data = b.data_with_positions(&[0; 4], 2, &[], &[pos]);
        let ptr = b.data_addr(data);
        let callee = b.reference(RefKind::Func, 0);
        let call = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &result);
        let value = b.call(Flags::NONE, callee, call, &[ptr]);
        b.ret(&[value]);
        let func = crate::must_ok(b.finish_verified(), "verify cache test function");

        let trap = TrapSource {
            ordinal: 0, kind: TrapKind::LetElse, site: Some((11, 5)), subject: None,
        };
        let key = |version: &str, target, tier, callee, declaration: &'static [u8], line, col, source| {
            let dir = Directory { callee, declaration };
            let result = compute_fn_cache_key(
                version, target, tier, func.verified(), &dir, &dir, &[source],
                |item, site| {
                    if item == 9 {
                        assert_eq!(site, 3);
                        Ok((line, 1))
                    } else {
                        assert_eq!((item, site), (11, 5));
                        Ok((2, col))
                    }
                },
                alloc,
            );
            crate::must_ok(result, "compute function cache key")
        };
        let version = COMPILER_CODEGEN_VERSION;
        let target = TargetSpec::LinuxX86_64;
        let tier = Tier::Optimized;
        let symbol = Named::Symbol(Symbol([42; 32]));
        let original = key(version, target, tier, symbol, b"a", 1, 1, trap);
        let mut record = Emitted::new_in(alloc);
        with alloc = alloc { record.code.push(0xc3); }
        let bytes = encoded(&crate::must_ok(seal_x86_64(record), "seal x86-64 record"), alloc);
        let frame = crate::must_ok(
            encode_cache_entry(&original, bytes.as_slice(), alloc),
            "encode cache entry",
        );
        let (hit, code_bytes) = crate::must_some(decode_cache_entry(&original, &frame, alloc), "decode cache frame");
        assert_eq!(hit.as_slice(), bytes.as_slice());
        assert_eq!(code_bytes, 1);
        for changed in [
            key("blaze-bootstrap-codegen-v2", target, tier, symbol, b"a", 1, 1, trap),
            key(version, TargetSpec::LinuxArm64, tier, symbol, b"a", 1, 1, trap),
            key(version, target, Tier::Fast, symbol, b"a", 1, 1, trap),
            key(version, target, tier, Named::Symbol(Symbol([43; 32])), b"a", 1, 1, trap),
            key(version, target, tier, symbol, b"b", 1, 1, trap),
            key(version, target, tier, symbol, b"a", 2, 1, trap),
            key(version, target, tier, symbol, b"a", 1, 2, trap),
            key(version, target, tier, symbol, b"a", 1, 1, TrapSource { ordinal: 1, ..trap }),
        ] {
            assert_ne!(original, changed);
            assert!(decode_cache_entry(&changed, &frame, alloc).is_none());
        }
        let foreign = |name| key(version, target, tier, name, b"", 1, 1, trap);
        assert_ne!(foreign(Named::C("foo")), foreign(Named::C("bar")));
        assert_ne!(foreign(Named::C("foo")), foreign(Named::WeakC("foo")));
        let import = |target, name| key(version, target, tier, Named::C(name), b"", 1, 1, trap);
        let windows = import(TargetSpec::WindowsArm64, "kernel32.dll!Sleep");
        assert_ne!(windows, import(TargetSpec::LinuxArm64, "kernel32.dll!Sleep"));
        assert_ne!(windows, import(TargetSpec::WindowsArm64, "other.dll!Sleep"));
        assert_ne!(windows, import(TargetSpec::WindowsArm64, "Sleep"));
    }
}
