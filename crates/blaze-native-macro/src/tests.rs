//! Unit tests and `blaze-sim` deterministic simulation tests (DST) with typed planted-bug
//! controls for `blaze-native-macro`.
//!
//! Pure `#![no_std]`, zero `unsafe`, zero stored allocators, zero `unwrap`/`expect`/`panic!`,
//! zero `as` casts, zero unchecked slice indexing. Every heap allocation is audited for zero
//! leaks via [`blaze_own::testing::Counting`] + [`DropWith`].

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_id::{ContentId, CrateItemKey};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::testing::Counting;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::abi::{
    AbiError, EXPORT_WIRE_LEN, HOST_ABI_VERSION, HOST_CALL_TABLE, HOST_OP_COUNT, HostCallSlot,
    HostOpKind, MODULE_HEADER_LEN, MODULE_MAGIC, NativeExportDesc, NativeExportKind,
    NativeModuleImage, NativeModuleInput, NativeReloc, NativeRelocKind, encode_native_module_image,
    hash_export_symbol,
};
use crate::session::{
    DiagSeverity, ExpansionSeal, NativeMacroSession, NativeModuleTable, SessionError,
    SessionLimits, SessionPlant, SessionState, StatAnswer, TableError, TracedReadKind,
    digest_env_answer, digest_file_answer, digest_stat_answer, digest_tokens,
};
use crate::tier::{
    ExecTier, MacroCrateFacts, NativeModuleKey, ScriptFeatures, TargetIsa, TargetOs, TargetTriple,
    classify_execution_tier,
};

fn make_content_id(tag: u8, salt: u32) -> ContentId {
    let mut material = [0u8; 5];
    if let Some(first) = material.first_mut() {
        *first = tag;
    }
    if let Some(rest) = material.get_mut(1..5) {
        rest.copy_from_slice(&salt.to_le_bytes());
    }
    ContentId(blaze_blake3::hash(&material))
}

fn make_crate_key(tag: u8, id: u32) -> CrateItemKey {
    CrateItemKey(make_content_id(tag, id))
}

fn assert_ok<#[blaze::linear] T, E: fmt::Debug>(res: Result<T, E>) -> Option<T> {
    match res {
        Ok(val) => Some(val),
        Err(err) => {
            let ok = false;
            assert!(ok, "expected Ok, got Err({err:?})");
            None
        }
    }
}

#[test]
fn exec_tier_classification_and_module_key_determinism() {
    // All proc macros execute directly in-process via native ARM64 JIT/SOTA calls.
    assert_eq!(
        classify_execution_tier(MacroCrateFacts::proc_macro(true)),
        ExecTier::InProcessNative
    );
    assert_eq!(
        classify_execution_tier(MacroCrateFacts::proc_macro(false)),
        ExecTier::InProcessNative
    );
    let proc_macro_with_flags = MacroCrateFacts {
        has_command_spawn: true,
        has_c_links: true,
        has_cc_dep: true,
        is_proc_macro: true,
        pure_rust_bstd: false,
    };
    assert_eq!(classify_execution_tier(proc_macro_with_flags), ExecTier::InProcessNative);
    assert!(ExecTier::InProcessNative.is_in_process());
    assert!(!ExecTier::InProcessNative.requires_micro_vm());

    // Pure-Rust build.rs (no host command spawn, no C linking, no cc dep) -> InProcessNative.
    assert!(!ScriptFeatures::PURE_RUST_BSTD.needs_native_toolchain());
    assert_eq!(
        classify_execution_tier(MacroCrateFacts::build_script(ScriptFeatures::PURE_RUST_BSTD)),
        ExecTier::InProcessNative
    );
    let pure_rust_non_bstd = ScriptFeatures {
        has_command_spawn: false,
        has_c_links: false,
        has_cc_dep: false,
        pure_rust_bstd: false,
    };
    assert_eq!(
        classify_execution_tier(MacroCrateFacts::build_script(pure_rust_non_bstd)),
        ExecTier::InProcessNative
    );

    // Command-spawning or C-linking build.rs -> MicroVm.
    let cmd_spawn = ScriptFeatures {
        has_command_spawn: true,
        has_c_links: false,
        has_cc_dep: false,
        pure_rust_bstd: false,
    };
    assert!(cmd_spawn.needs_native_toolchain());
    assert_eq!(
        classify_execution_tier(MacroCrateFacts::build_script(cmd_spawn)),
        ExecTier::MicroVm
    );

    let c_links = ScriptFeatures {
        has_command_spawn: false,
        has_c_links: true,
        has_cc_dep: false,
        pure_rust_bstd: false,
    };
    assert_eq!(classify_execution_tier(MacroCrateFacts::build_script(c_links)), ExecTier::MicroVm);

    let cc_dep = ScriptFeatures {
        has_command_spawn: false,
        has_c_links: false,
        has_cc_dep: true,
        pure_rust_bstd: false,
    };
    let cc_facts = MacroCrateFacts::build_script(cc_dep);
    assert_eq!(cc_facts.script_features(), cc_dep);
    assert_eq!(classify_execution_tier(cc_facts), ExecTier::MicroVm);
    assert!(!ExecTier::MicroVm.is_in_process());
    assert!(ExecTier::MicroVm.requires_micro_vm());

    // Wire tag round-trips.
    assert_eq!(ExecTier::from_u8(ExecTier::InProcessNative.to_u8()), Some(ExecTier::InProcessNative));
    assert_eq!(ExecTier::from_u8(ExecTier::MicroVm.to_u8()), Some(ExecTier::MicroVm));
    assert_eq!(ExecTier::from_u8(0), None);
    assert_eq!(ExecTier::from_u8(3), None);
    assert_eq!(TargetIsa::from_u8(TargetIsa::Arm64.to_u8()), Some(TargetIsa::Arm64));
    assert_eq!(TargetIsa::from_u8(TargetIsa::X86_64.to_u8()), Some(TargetIsa::X86_64));
    assert_eq!(TargetOs::from_u8(TargetOs::MacOs.to_u8()), Some(TargetOs::MacOs));
    assert_eq!(TargetOs::from_u8(TargetOs::Linux.to_u8()), Some(TargetOs::Linux));

    // NativeModuleKey determinism, sensitivity, and canonical order independence.
    let krate_a = make_crate_key(1, 100);
    let krate_b = make_crate_key(1, 101);
    let dep1 = make_content_id(2, 1);
    let dep2 = make_content_id(2, 2);
    let dep3 = make_content_id(2, 3);

    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let Some(k_fwd) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION,
            &[dep1, dep2, dep3],
            &alloc,
        )) else {
            return;
        };
        let Some(k_rev_dup) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION,
            &[dep3, dep1, dep2, dep1, dep3],
            &alloc,
        )) else {
            return;
        };
        assert_eq!(k_fwd, k_rev_dup);

        // Changing any input changes NativeModuleKey.
        let Some(k_other_crate) = assert_ok(NativeModuleKey::compute_canonical(
            krate_b,
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION,
            &[dep1, dep2, dep3],
            &alloc,
        )) else {
            return;
        };
        assert_ne!(k_fwd, k_other_crate);

        let Some(k_other_os) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::ARM64_LINUX,
            HOST_ABI_VERSION,
            &[dep1, dep2, dep3],
            &alloc,
        )) else {
            return;
        };
        assert_ne!(k_fwd, k_other_os);

        let Some(k_other_isa) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::X86_64_LINUX,
            HOST_ABI_VERSION,
            &[dep1, dep2, dep3],
            &alloc,
        )) else {
            return;
        };
        assert_ne!(k_other_os, k_other_isa);

        let Some(k_other_abi) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION + 1,
            &[dep1, dep2, dep3],
            &alloc,
        )) else {
            return;
        };
        assert_ne!(k_fwd, k_other_abi);

        let Some(k_missing_dep) = assert_ok(NativeModuleKey::compute_canonical(
            krate_a,
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION,
            &[dep1, dep2],
            &alloc,
        )) else {
            return;
        };
        assert_ne!(k_fwd, k_missing_dep);
    });
    assert_eq!(counting.check(), Ok(()));
}

#[test]
fn bznm01_round_trip_sorted_exports_and_every_1bit_corruption_rejected() {
    // Verify HOST_CALL_TABLE covers every HostOpKind in canonical slot order.
    assert_eq!(HOST_CALL_TABLE.len(), HOST_OP_COUNT);
    for (idx, &slot) in HOST_CALL_TABLE.iter().enumerate() {
        let Some(idx_u32) = assert_ok(u32::try_from(idx)) else {
            return;
        };
        assert_eq!(slot.slot_index, idx_u32);
        assert_eq!(slot.abi_version, HOST_ABI_VERSION);
        assert_eq!(HostOpKind::from_u32(idx_u32), Some(slot.op));
        assert_eq!(
            (slot.flags & HostCallSlot::FLAG_TRACED_READ) != 0,
            slot.op.is_traced_read()
        );
    }

    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let module_key = NativeModuleKey::compute(
            make_crate_key(9, 42),
            TargetTriple::ARM64_MACOS,
            HOST_ABI_VERSION,
            &[],
        );

        // Intentionally unaligned code (20 bytes -> 4 pad bytes) and rodata (11 bytes -> 5 pad).
        let code: [u8; 20] = [
            0xC0, 0x03, 0x5F, 0xD6, // ret
            0x00, 0x00, 0x00, 0x94, // bl 0
            0x00, 0x00, 0x00, 0x90, // adrp x0, 0
            0x00, 0x00, 0x00, 0x91, // add x0, x0, #0
            0xC0, 0x03, 0x5F, 0xD6, // ret
        ];
        let rodata = b"hello_macro";

        let sym_derive = hash_export_symbol("derive_debug");
        let sym_attr = hash_export_symbol("attr_route");
        let sym_fn = hash_export_symbol("fn_sql");
        let sym_build = hash_export_symbol("build_script_main");

        let e_derive = NativeExportDesc::new(sym_derive, 0, 4, NativeExportKind::Derive);
        let e_attr = NativeExportDesc::new(sym_attr, 4, 4, NativeExportKind::Attr);
        let e_fn = NativeExportDesc::new(sym_fn, 8, 8, NativeExportKind::FnLike);
        let e_build = NativeExportDesc::new(sym_build, 16, 4, NativeExportKind::BuildScriptMain);

        let relocs = [
            NativeReloc::new(4, NativeRelocKind::Call26, sym_fn),
            NativeReloc::new(8, NativeRelocKind::AdrpAdd, hash_export_symbol(".rodata.0")),
            NativeReloc::new(16, NativeRelocKind::GotSlot, sym_derive),
            NativeReloc::new(0, NativeRelocKind::HostAbiSlot, HostOpKind::ReadEnvVar.symbol_hash()),
        ];

        // Encode with two different export orders -> canonical output MUST be bit-identical.
        let Some(encoded_a_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &[e_build, e_fn, e_attr, e_derive],
                relocs: &relocs,
            },
            &alloc,
        )) else {
            return;
        };
        let encoded_a = LinearGuard::new(encoded_a_raw, |v| v.free(&alloc));

        let Some(encoded_b_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &[e_derive, e_attr, e_fn, e_build],
                relocs: &relocs,
            },
            &alloc,
        )) else {
            return;
        };
        let encoded_b = LinearGuard::new(encoded_b_raw, |v| v.free(&alloc));

        assert_eq!(encoded_a.as_slice(), encoded_b.as_slice());

        let Some(img) = assert_ok(NativeModuleImage::open(encoded_a.as_slice())) else {
            return;
        };
        assert_eq!(img.module_key(), module_key);
        assert_eq!(img.abi_version(), HOST_ABI_VERSION);
        assert_eq!(img.code(), code.as_slice());
        assert_eq!(img.rodata(), rodata.as_slice());
        assert_eq!(img.export_count(), 4);
        assert_eq!(img.reloc_count(), 4);
        assert_eq!(img.find_export(sym_derive), Some(e_derive));
        assert_eq!(img.find_export(sym_attr), Some(e_attr));
        assert_eq!(img.find_export(sym_fn), Some(e_fn));
        assert_eq!(img.find_export(sym_build), Some(e_build));
        assert_eq!(img.find_export(hash_export_symbol("nonexistent")), None);
        assert_eq!(img.export_code(e_fn), code.get(8..16));

        // Verify iterators match exact counts and sorted order.
        let mut prev_sym: Option<u64> = None;
        let mut seen_exports = 0usize;
        for desc in img.exports() {
            if let Some(prev) = prev_sym {
                assert!(prev < desc.symbol_hash);
            }
            prev_sym = Some(desc.symbol_hash);
            seen_exports += 1;
        }
        assert_eq!(seen_exports, 4);

        for (idx, reloc) in img.relocs().enumerate() {
            assert_eq!(relocs.get(idx).copied(), Some(reloc));
        }

        // Flip EVERY single bit across the ENTIRE encoded BZNM01 image; every flip MUST fail open().
        let Some(scratch_raw) = assert_ok(UnmanagedVec::try_with_capacity_in(&alloc, encoded_a.len()))
        else {
            return;
        };
        let mut scratch = LinearGuard::new(scratch_raw, |v| v.free(&alloc));
        if assert_ok(scratch.try_extend_from_slice(&alloc, encoded_a.as_slice())).is_none() {
            return;
        }
        let total_bytes = scratch.len();
        let mut byte_idx = 0usize;
        while byte_idx < total_bytes {
            let mut bit = 0u8;
            while bit < 8 {
                let mask = 1u8 << bit;
                if let Some(slot) = scratch.as_mut_slice().get_mut(byte_idx) {
                    *slot ^= mask;
                }
                let opened = NativeModuleImage::open(scratch.as_slice());
                assert!(
                    opened.is_err(),
                    "1-bit flip at byte {byte_idx} bit {bit} MUST be rejected by NativeModuleImage::open"
                );
                if let Some(slot) = scratch.as_mut_slice().get_mut(byte_idx) {
                    *slot ^= mask;
                }
                bit += 1;
            }
            byte_idx += 1;
        }
        // Restored buffer must verify cleanly again.
        assert!(NativeModuleImage::open(scratch.as_slice()).is_ok());
    });
    assert_eq!(counting.check(), Ok(()));
}

#[test]
fn bznm01_rejects_truncation_trailing_bad_header_oob_export_and_oob_reloc() {
    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let module_key = NativeModuleKey::from_bytes([0x42; 32]);
        let code = [0u8; 16];
        let rodata = b"abcd";
        let sym1 = hash_export_symbol("e1");
        let sym2 = hash_export_symbol("e2");

        // Encoder rejects OOB export.
        let oob_export = NativeExportDesc::new(sym1, 12, 8, NativeExportKind::FnLike);
        let oob_res = encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &[oob_export],
                relocs: &[],
            },
            &alloc,
        );
        let is_oob_export = matches!(oob_res, Err(AbiError::ExportOutOfBounds { .. }));
        if let Ok(unexpected) = oob_res {
            unexpected.free(&alloc);
        }
        assert!(is_oob_export);

        // Encoder rejects duplicate export symbol hash.
        let dup_a = NativeExportDesc::new(sym1, 0, 4, NativeExportKind::Derive);
        let dup_b = NativeExportDesc::new(sym1, 4, 4, NativeExportKind::Attr);
        let dup_err = match encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &[dup_a, dup_b],
                relocs: &[],
            },
            &alloc,
        ) {
            Ok(unexpected) => {
                unexpected.free(&alloc);
                None
            }
            Err(err) => Some(err),
        };
        assert_eq!(dup_err, Some(AbiError::DuplicateExportSymbol { symbol_hash: sym1 }));

        // Encoder rejects OOB reloc (AdrpAdd requires 8 bytes, offset 12 exceeds 16).
        let oob_reloc = NativeReloc::new(12, NativeRelocKind::AdrpAdd, sym1);
        let reloc_res = encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &[dup_a],
                relocs: &[oob_reloc],
            },
            &alloc,
        );
        let is_oob_reloc = matches!(reloc_res, Err(AbiError::RelocOutOfBounds { .. }));
        if let Ok(unexpected) = reloc_res {
            unexpected.free(&alloc);
        }
        assert!(is_oob_reloc);

        // Build a valid image to mutate and test open() rejections.
        let valid_exports = [
            NativeExportDesc::new(sym1, 0, 8, NativeExportKind::Derive),
            NativeExportDesc::new(sym2, 8, 8, NativeExportKind::FnLike),
        ];
        let valid_relocs = [NativeReloc::new(0, NativeRelocKind::AdrpAdd, sym2)];
        let Some(encoded_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput {
                module_key,
                code: &code,
                rodata,
                exports: &valid_exports,
                relocs: &valid_relocs,
            },
            &alloc,
        )) else {
            return;
        };
        let encoded = LinearGuard::new(encoded_raw, |v| v.free(&alloc));

        // Every strict prefix must be rejected.
        let mut cut = 0usize;
        while cut < encoded.len() {
            if let Some(prefix) = encoded.as_slice().get(..cut) {
                assert!(
                    NativeModuleImage::open(prefix).is_err(),
                    "truncated prefix len {cut} must fail"
                );
            }
            cut += 1;
        }

        // Trailing bytes (both unaligned +1 and aligned +8) must be rejected.
        let Some(trailing_raw) =
            assert_ok(UnmanagedVec::try_with_capacity_in(&alloc, encoded.len() + 8))
        else {
            return;
        };
        let mut trailing = LinearGuard::new(trailing_raw, |v| v.free(&alloc));
        if assert_ok(trailing.try_extend_from_slice(&alloc, encoded.as_slice())).is_none() {
            return;
        }
        if assert_ok(trailing.try_push(&alloc, 0)).is_none() {
            return;
        }
        assert!(matches!(
            NativeModuleImage::open(trailing.as_slice()),
            Err(AbiError::UnalignedLength { .. })
        ));
        if assert_ok(trailing.try_extend_from_slice(&alloc, &[0u8; 7])).is_none() {
            return;
        }
        assert!(matches!(
            NativeModuleImage::open(trailing.as_slice()),
            Err(AbiError::LengthMismatch { .. })
        ));

        // Bad magic -> BadMagic.
        let Some(bad_raw) = assert_ok(UnmanagedVec::try_with_capacity_in(&alloc, encoded.len()))
        else {
            return;
        };
        let mut bad = LinearGuard::new(bad_raw, |v| v.free(&alloc));
        if assert_ok(bad.try_extend_from_slice(&alloc, encoded.as_slice())).is_none() {
            return;
        }
        if let Some(first) = bad.as_mut_slice().first_mut() {
            *first = b'X';
        }
        assert_eq!(NativeModuleImage::open(bad.as_slice()), Err(AbiError::BadMagic));
        if let Some(magic_dst) = bad.as_mut_slice().get_mut(0..8) {
            magic_dst.copy_from_slice(&MODULE_MAGIC);
        }

        // Unsupported ABI version -> UnsupportedAbiVersion.
        if let Some(ver_dst) = bad.as_mut_slice().get_mut(8..12) {
            ver_dst.copy_from_slice(&99u32.to_le_bytes());
        }
        assert_eq!(
            NativeModuleImage::open(bad.as_slice()),
            Err(AbiError::UnsupportedAbiVersion { found: 99 })
        );
        if let Some(ver_dst) = bad.as_mut_slice().get_mut(8..12) {
            ver_dst.copy_from_slice(&HOST_ABI_VERSION.to_le_bytes());
        }

        // Non-zero flags -> NonZeroFlags.
        if let Some(flags_dst) = bad.as_mut_slice().get_mut(12..16) {
            flags_dst.copy_from_slice(&1u32.to_le_bytes());
        }
        assert_eq!(
            NativeModuleImage::open(bad.as_slice()),
            Err(AbiError::NonZeroFlags { flags: 1 })
        );
        if let Some(flags_dst) = bad.as_mut_slice().get_mut(12..16) {
            flags_dst.copy_from_slice(&0u32.to_le_bytes());
        }

        // Swapping the two sorted exports violates strict ordering -> ExportsNotStrictlySorted.
        let exports_start = MODULE_HEADER_LEN + 16 + 8;
        let mut row0 = [0u8; EXPORT_WIRE_LEN];
        let mut row1 = [0u8; EXPORT_WIRE_LEN];
        if let Some(src0) = bad.as_slice().get(exports_start..exports_start + EXPORT_WIRE_LEN) {
            row0.copy_from_slice(src0);
        }
        if let Some(src1) = bad
            .as_slice()
            .get(exports_start + EXPORT_WIRE_LEN..exports_start + 2 * EXPORT_WIRE_LEN)
        {
            row1.copy_from_slice(src1);
        }
        if let Some(dst0) = bad.as_mut_slice().get_mut(exports_start..exports_start + EXPORT_WIRE_LEN)
        {
            dst0.copy_from_slice(&row1);
        }
        if let Some(dst1) = bad
            .as_mut_slice()
            .get_mut(exports_start + EXPORT_WIRE_LEN..exports_start + 2 * EXPORT_WIRE_LEN)
        {
            dst1.copy_from_slice(&row0);
        }
        assert!(matches!(
            NativeModuleImage::open(bad.as_slice()),
            Err(AbiError::ExportsNotStrictlySorted { .. })
        ));
    });
    assert_eq!(counting.check(), Ok(()));
}

#[test]
fn session_read_tracing_canonical_order_sensitivity_paths_and_zero_leaks() {
    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let module_key = NativeModuleKey::from_bytes([0x11; 32]);
        let export_hash = hash_export_symbol("my_macro");
        let input_tokens = b"struct Point { x: i32, y: i32 }";
        let input_digest = digest_tokens(input_tokens);
        let stat_ok = StatAnswer {
            is_dir: false,
            byte_len: 128,
            content_digest: make_content_id(7, 9),
        };

        // Session A: records reads in forward order, plus a duplicate identical env read.
        let mut sa = LinearGuard::new(
            NativeMacroSession::new(
                brand,
                module_key,
                export_hash,
                input_digest,
                SessionLimits::STANDARD,
            ),
            |s| s.drop_with(&alloc),
        );
        assert!(assert_ok(sa.record_input_read(input_tokens, &alloc)).is_some());
        assert!(assert_ok(sa.record_env_read(b"CARGO_PKG_VERSION", Some(b"1.0.0"), &alloc)).is_some());
        assert!(assert_ok(sa.record_env_read(b"MISSING_VAR", None, &alloc)).is_some());
        assert!(assert_ok(sa.record_env_read(b"CARGO_PKG_VERSION", Some(b"1.0.0"), &alloc)).is_some());
        assert!(assert_ok(sa.record_file_read(b"assets/schema.sql", Some(b"SELECT 1;"), &alloc)).is_some());
        assert!(assert_ok(sa.record_stat_read(b"assets/schema.sql", Some(stat_ok), &alloc)).is_some());
        assert!(assert_ok(sa.write_output_tokens(b"impl Debug for Point {}", &alloc)).is_some());
        assert!(assert_ok(sa.emit_diagnostic(DiagSeverity::Note, 0, 6, b"expanded", &alloc)).is_some());
        assert!(assert_ok(sa.record_out_dir_write(b"gen/bindings.rs", b"pub const X: u32 = 1;", &alloc)).is_some());
        assert!(assert_ok(sa.emit_cargo_directive(b"cargo::rerun-if-changed=assets/schema.sql", &alloc)).is_some());
        assert!(!sa.has_error_diagnostic());

        // Reject escaping/invalid paths & env names without corrupting session state.
        assert_eq!(sa.record_file_read(b"../secret.txt", None, &alloc), Err(SessionError::InvalidRelativePath));
        assert_eq!(sa.record_file_read(b"/etc/passwd", None, &alloc), Err(SessionError::InvalidRelativePath));
        assert_eq!(sa.record_file_read(b"a\\b.txt", None, &alloc), Err(SessionError::InvalidRelativePath));
        assert_eq!(sa.record_file_read(b"a/\0b", None, &alloc), Err(SessionError::InvalidRelativePath));
        assert_eq!(sa.record_out_dir_write(b"./escape/../x", b"hi", &alloc), Err(SessionError::InvalidRelativePath));
        assert_eq!(sa.record_env_read(b"", None, &alloc), Err(SessionError::InvalidEnvName));
        assert_eq!(sa.record_env_read(b"BAD=NAME", None, &alloc), Err(SessionError::InvalidEnvName));

        let Some(seal_a) = assert_ok(sa.seal(&alloc)) else {
            return;
        };
        assert_eq!(sa.state(), SessionState::Sealed);
        // Duplicate CARGO_PKG_VERSION read was deduplicated: 5 unique reads remain.
        assert_eq!(sa.traced_reads().len(), 5);
        // Sealed session refuses further calls.
        assert_eq!(
            sa.write_output_tokens(b"more", &alloc),
            Err(SessionError::NotRunning { state: SessionState::Sealed })
        );

        // Session B: records the exact same observations in REVERSE order -> identical ExpansionSeal!
        let mut sb = LinearGuard::new(
            NativeMacroSession::new(
                brand,
                module_key,
                export_hash,
                input_digest,
                SessionLimits::STANDARD,
            ),
            |s| s.drop_with(&alloc),
        );
        assert!(assert_ok(sb.record_stat_read(b"assets/schema.sql", Some(stat_ok), &alloc)).is_some());
        assert!(assert_ok(sb.record_file_read(b"assets/schema.sql", Some(b"SELECT 1;"), &alloc)).is_some());
        assert!(assert_ok(sb.record_env_read(b"MISSING_VAR", None, &alloc)).is_some());
        assert!(assert_ok(sb.record_env_read(b"CARGO_PKG_VERSION", Some(b"1.0.0"), &alloc)).is_some());
        assert!(assert_ok(sb.record_input_read(input_tokens, &alloc)).is_some());
        assert!(assert_ok(sb.write_output_tokens(b"impl Debug for Point {}", &alloc)).is_some());
        assert!(assert_ok(sb.emit_diagnostic(DiagSeverity::Note, 0, 6, b"expanded", &alloc)).is_some());
        assert!(assert_ok(sb.record_out_dir_write(b"gen/bindings.rs", b"pub const X: u32 = 1;", &alloc)).is_some());
        assert!(assert_ok(sb.emit_cargo_directive(b"cargo::rerun-if-changed=assets/schema.sql", &alloc)).is_some());
        let Some(seal_b) = assert_ok(sb.seal(&alloc)) else {
            return;
        };
        assert_eq!(seal_a, seal_b);
        assert_eq!(sa.traced_reads(), sb.traced_reads());

        // Session C: MISSING_VAR changes from None to Some(b"") -> MUST yield a different seal!
        assert_ne!(digest_env_answer(None), digest_env_answer(Some(b"")));
        assert_ne!(digest_file_answer(None), digest_file_answer(Some(b"")));
        assert_ne!(digest_stat_answer(None), digest_stat_answer(Some(stat_ok)));

        let mut sc = LinearGuard::new(
            NativeMacroSession::new(
                brand,
                module_key,
                export_hash,
                input_digest,
                SessionLimits::STANDARD,
            ),
            |s| s.drop_with(&alloc),
        );
        assert!(assert_ok(sc.record_input_read(input_tokens, &alloc)).is_some());
        assert!(assert_ok(sc.record_env_read(b"CARGO_PKG_VERSION", Some(b"1.0.0"), &alloc)).is_some());
        assert!(assert_ok(sc.record_env_read(b"MISSING_VAR", Some(b""), &alloc)).is_some());
        assert!(assert_ok(sc.record_file_read(b"assets/schema.sql", Some(b"SELECT 1;"), &alloc)).is_some());
        assert!(assert_ok(sc.record_stat_read(b"assets/schema.sql", Some(stat_ok), &alloc)).is_some());
        assert!(assert_ok(sc.write_output_tokens(b"impl Debug for Point {}", &alloc)).is_some());
        assert!(assert_ok(sc.emit_diagnostic(DiagSeverity::Note, 0, 6, b"expanded", &alloc)).is_some());
        assert!(assert_ok(sc.record_out_dir_write(b"gen/bindings.rs", b"pub const X: u32 = 1;", &alloc)).is_some());
        assert!(assert_ok(sc.emit_cargo_directive(b"cargo::rerun-if-changed=assets/schema.sql", &alloc)).is_some());
        let Some(seal_c) = assert_ok(sc.seal(&alloc)) else {
            return;
        };
        assert_ne!(seal_a, seal_c);
    });
    assert_eq!(counting.check(), Ok(()));
}

#[test]
fn session_rejects_conflicting_reads_and_enforces_bounded_limits() {
    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let module_key = NativeModuleKey::from_bytes([0x22; 32]);
        let input_digest = digest_tokens(b"fn f() {}");

        // Conflicting env observations for the same key fail seal().
        let mut s_conflict = LinearGuard::new(
            NativeMacroSession::new(brand, module_key, 7, input_digest, SessionLimits::STANDARD),
            |s| s.drop_with(&alloc),
        );
        assert!(assert_ok(s_conflict.record_env_read(b"MODE", Some(b"debug"), &alloc)).is_some());
        assert!(assert_ok(s_conflict.record_env_read(b"MODE", Some(b"release"), &alloc)).is_some());
        assert_eq!(
            s_conflict.seal(&alloc),
            Err(SessionError::ConflictingTracedRead { kind: TracedReadKind::EnvVar })
        );

        // Tight limits are enforced with typed errors.
        let tight = SessionLimits {
            max_host_calls: 2,
            max_traced_reads: 1,
            max_output_bytes: 4,
            max_diagnostics: 1,
            max_out_writes: 1,
            max_directives: 1,
        };
        let mut s_tight = LinearGuard::new(
            NativeMacroSession::new(brand, module_key, 7, input_digest, tight),
            |s| s.drop_with(&alloc),
        );
        assert_eq!(
            s_tight.write_output_tokens(b"12345", &alloc),
            Err(SessionError::OutputLimitExceeded { limit: 4 })
        );
        assert!(assert_ok(s_tight.write_output_tokens(b"1234", &alloc)).is_some());
        assert_eq!(
            s_tight.write_output_tokens(b"!", &alloc),
            Err(SessionError::HostCallBudgetExceeded { limit: 2 })
        );
        s_tight.mark_failed();
        assert_eq!(
            s_tight.seal(&alloc),
            Err(SessionError::NotRunning { state: SessionState::Failed })
        );
    });
    assert_eq!(counting.check(), Ok(()));
}

#[test]
fn native_module_table_ologn_dispatch_idempotence_conflict_and_zero_leaks() {
    let counting = Counting::new(blaze_own::testing::heap().alloc());
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut table = LinearGuard::new(NativeModuleTable::new(brand, 3), |t| t.drop_with(&alloc));
        assert!(table.is_empty());

        let key_hi = NativeModuleKey::from_bytes([0xCC; 32]);
        let key_lo = NativeModuleKey::from_bytes([0x11; 32]);
        let key_mid = NativeModuleKey::from_bytes([0x77; 32]);
        let key_extra = NativeModuleKey::from_bytes([0xEE; 32]);

        let code_a = [0xC0, 0x03, 0x5F, 0xD6];
        let code_b = [0x1F, 0x20, 0x03, 0xD5];
        let exp = [NativeExportDesc::new(hash_export_symbol("entry"), 0, 4, NativeExportKind::FnLike)];

        let Some(buf_hi_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput { module_key: key_hi, code: &code_a, rodata: b"hi", exports: &exp, relocs: &[] },
            &alloc,
        )) else {
            return;
        };
        let buf_hi = LinearGuard::new(buf_hi_raw, |v| v.free(&alloc));
        let Some(buf_lo_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput { module_key: key_lo, code: &code_a, rodata: b"lo", exports: &exp, relocs: &[] },
            &alloc,
        )) else {
            return;
        };
        let buf_lo = LinearGuard::new(buf_lo_raw, |v| v.free(&alloc));
        let Some(buf_mid_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput { module_key: key_mid, code: &code_a, rodata: b"mid", exports: &exp, relocs: &[] },
            &alloc,
        )) else {
            return;
        };
        let buf_mid = LinearGuard::new(buf_mid_raw, |v| v.free(&alloc));
        let Some(buf_conflict_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput { module_key: key_mid, code: &code_b, rodata: b"diff", exports: &exp, relocs: &[] },
            &alloc,
        )) else {
            return;
        };
        let buf_conflict = LinearGuard::new(buf_conflict_raw, |v| v.free(&alloc));
        let Some(buf_extra_raw) = assert_ok(encode_native_module_image(
            &NativeModuleInput { module_key: key_extra, code: &code_a, rodata: b"ex", exports: &exp, relocs: &[] },
            &alloc,
        )) else {
            return;
        };
        let buf_extra = LinearGuard::new(buf_extra_raw, |v| v.free(&alloc));

        let Some(img_hi) = assert_ok(NativeModuleImage::open(buf_hi.as_slice())) else { return };
        let Some(img_lo) = assert_ok(NativeModuleImage::open(buf_lo.as_slice())) else { return };
        let Some(img_mid) = assert_ok(NativeModuleImage::open(buf_mid.as_slice())) else { return };
        let Some(img_conflict) = assert_ok(NativeModuleImage::open(buf_conflict.as_slice())) else { return };
        let Some(img_extra) = assert_ok(NativeModuleImage::open(buf_extra.as_slice())) else { return };

        // Register out of key order; table maintains strict sorted order for O(log N) lookup.
        let Some(s_hi) = assert_ok(table.register_verified(&img_hi, 10, &alloc)) else { return };
        let Some(s_lo) = assert_ok(table.register_verified(&img_lo, 20, &alloc)) else { return };
        let Some(s_mid) = assert_ok(table.register_verified(&img_mid, 30, &alloc)) else { return };
        assert_eq!(table.len(), 3);
        assert_eq!(table.lookup(key_lo), Some(s_lo));
        assert_eq!(table.lookup(key_mid), Some(s_mid));
        assert_eq!(table.lookup(key_hi), Some(s_hi));
        assert_eq!(table.lookup(key_extra), None);

        // Idempotent re-registration returns existing slot (zero re-linking).
        assert_eq!(table.register_verified(&img_mid, 99, &alloc), Ok(s_mid));

        // Same key with different verified digest is refused.
        assert_eq!(
            table.register_verified(&img_conflict, 40, &alloc),
            Err(TableError::DigestConflict {
                key: key_mid,
                existing: img_mid.image_digest(),
                found: img_conflict.image_digest(),
            })
        );

        // Bounded capacity enforced.
        assert_eq!(
            table.register_verified(&img_extra, 50, &alloc),
            Err(TableError::TableFull { cap: 3 })
        );

        // Repeated dispatch increments call_count with O(log N) lookup.
        let Some(after_1) = assert_ok(table.record_dispatch(key_mid)) else { return };
        let Some(after_2) = assert_ok(table.record_dispatch(key_mid)) else { return };
        assert_eq!(after_1.call_count, 1);
        assert_eq!(after_2.call_count, 2);
        assert_eq!(
            table.record_dispatch(key_extra),
            Err(TableError::NotLoaded { key: key_extra })
        );

        // Removal frees slot and preserves sorted order.
        assert_eq!(table.remove(key_mid), Some(after_2));
        assert_eq!(table.len(), 2);
        assert_eq!(table.lookup(key_mid), None);
        assert!(assert_ok(table.register_verified(&img_extra, 50, &alloc)).is_some());
        assert_eq!(table.len(), 3);
        assert!(table.lookup(key_extra).is_some());
    });
    assert_eq!(counting.check(), Ok(()));
}

// -------------------------------------------------------------------------------------------------
// `blaze-sim` Deterministic Simulation Test (DST) & Typed Planted-Bug Controls
// -------------------------------------------------------------------------------------------------

const MAX_SIM_ENVS: usize = 5;
const MAX_SIM_FILES: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MacroSessionBroken {
    UnexpectedError(SessionError),
    ReadOrderChangedSeal,
    EnvChangeEscapedSeal,
    FileChangeEscapedSeal,
    OutputChangeEscapedSeal,
    LeakyOrCorruptAlloc,
}

impl fmt::Display for MacroSessionBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MacroSessionBroken::UnexpectedError(err) => write!(f, "unexpected session error: {err}"),
            MacroSessionBroken::ReadOrderChangedSeal => {
                f.write_str("reordering identical traced reads produced a different ExpansionSeal")
            }
            MacroSessionBroken::EnvChangeEscapedSeal => {
                f.write_str("mutating a read environment variable did not invalidate ExpansionSeal")
            }
            MacroSessionBroken::FileChangeEscapedSeal => {
                f.write_str("mutating a read workspace file did not invalidate ExpansionSeal")
            }
            MacroSessionBroken::OutputChangeEscapedSeal => {
                f.write_str("mutating output tokens did not invalidate ExpansionSeal")
            }
            MacroSessionBroken::LeakyOrCorruptAlloc => {
                f.write_str("allocator leak or misuse detected after DropWith teardown")
            }
        }
    }
}

blaze_sim::plants! {
    impl SessionPlant breaks MacroSessionBroken {
        None,
        OmitEnvRead => MacroSessionBroken::EnvChangeEscapedSeal,
        NonCanonicalReadOrder => MacroSessionBroken::ReadOrderChangedSeal,
    }
}

#[derive(Clone, Copy)]
struct SimEnv {
    present: bool,
    val_byte: u8,
}

#[derive(Clone, Copy)]
struct SimFile {
    present: bool,
    val_byte: u8,
}

fn env_key_bytes(idx: u8) -> [u8; 6] {
    [b'E', b'N', b'V', b'_', b'0'.wrapping_add(idx), b'X']
}

fn file_path_bytes(idx: u8) -> [u8; 10] {
    [b's', b'r', b'c', b'/', b'f', b'_', b'0'.wrapping_add(idx), b'.', b'r', b's']
}

fn run_one_sim_session<'id, A: Allocator, P: Planted<SessionPlant>>(
    brand: blaze_own::Brand<'id>,
    alloc: &BrandedAlloc<'id, A>,
    module_key: NativeModuleKey,
    export_hash: u64,
    input_digest: ContentId,
    envs: &[SimEnv],
    files: &[SimFile],
    out_byte: u8,
    reverse_order: bool,
    plant: P,
) -> Result<ExpansionSeal, SessionError> {
    let mut session = LinearGuard::new(
        NativeMacroSession::new(
            brand,
            module_key,
            export_hash,
            input_digest,
            SessionLimits::STANDARD,
        ),
        |s| s.drop_with(alloc),
    );

    if !reverse_order {
        let mut i = 0usize;
        while i < envs.len() {
            if let Some(&env) = envs.get(i) {
                let idx_u8 = u8::try_from(i).unwrap_or(0);
                let name = env_key_bytes(idx_u8);
                let val_buf = [b'v', env.val_byte, idx_u8];
                let val_opt = if env.present { Some(val_buf.as_slice()) } else { None };
                session.record_env_read_planted(&name, val_opt, alloc, plant)?;
            }
            i += 1;
        }
        let mut j = 0usize;
        while j < files.len() {
            if let Some(&file) = files.get(j) {
                let idx_u8 = u8::try_from(j).unwrap_or(0);
                let path = file_path_bytes(idx_u8);
                let body_buf = [b'f', file.val_byte, idx_u8];
                let body_opt = if file.present { Some(body_buf.as_slice()) } else { None };
                session.record_file_read(&path, body_opt, alloc)?;
            }
            j += 1;
        }
    } else {
        let mut j = files.len();
        while j > 0 {
            j -= 1;
            if let Some(&file) = files.get(j) {
                let idx_u8 = u8::try_from(j).unwrap_or(0);
                let path = file_path_bytes(idx_u8);
                let body_buf = [b'f', file.val_byte, idx_u8];
                let body_opt = if file.present { Some(body_buf.as_slice()) } else { None };
                session.record_file_read(&path, body_opt, alloc)?;
            }
        }
        let mut i = envs.len();
        while i > 0 {
            i -= 1;
            if let Some(&env) = envs.get(i) {
                let idx_u8 = u8::try_from(i).unwrap_or(0);
                let name = env_key_bytes(idx_u8);
                let val_buf = [b'v', env.val_byte, idx_u8];
                let val_opt = if env.present { Some(val_buf.as_slice()) } else { None };
                session.record_env_read_planted(&name, val_opt, alloc, plant)?;
            }
        }
    }

    let out_buf = [b'O', b'U', b'T', out_byte];
    session.write_output_tokens(&out_buf, alloc)?;
    session.seal_planted(alloc, plant)
}

fn run_session_oracle(
    tape: &Tape,
    plant: impl Planted<SessionPlant>,
) -> Result<(), Broken<MacroSessionBroken>> {
    let n_envs_u8 = tape.int_in(2u8..=5, "n_envs");
    let n_files_u8 = tape.int_in(1u8..=3, "n_files");
    let n_envs = usize::from(n_envs_u8);
    let n_files = usize::from(n_files_u8);

    let mut envs = [SimEnv { present: false, val_byte: 0 }; MAX_SIM_ENVS];
    let mut i = 0usize;
    while i < n_envs {
        let present = tape.coin("env_present");
        let val_byte = tape.int_in(0u8..=255, "env_val");
        if let Some(slot) = envs.get_mut(i) {
            *slot = SimEnv { present, val_byte };
        }
        i += 1;
    }

    let mut files = [SimFile { present: false, val_byte: 0 }; MAX_SIM_FILES];
    let mut j = 0usize;
    while j < n_files {
        let present = tape.coin("file_present");
        let val_byte = tape.int_in(0u8..=255, "file_val");
        if let Some(slot) = files.get_mut(j) {
            *slot = SimFile { present, val_byte };
        }
        j += 1;
    }

    let out_byte = tape.int_in(0u8..=255, "out_byte");
    let env_mut_idx = usize::from(tape.int_in(0u8..=(n_envs_u8 - 1), "env_mut"));
    let file_mut_idx = usize::from(tape.int_in(0u8..=(n_files_u8 - 1), "file_mut"));

    let module_key = NativeModuleKey::from_bytes([0x5A; 32]);
    let export_hash = hash_export_symbol("sim_macro");
    let input_digest = digest_tokens(b"sim_input");

    let counting = Counting::new(blaze_own::testing::heap().alloc());
    let oracle_res = with_brand(|brand| -> Result<(), Broken<MacroSessionBroken>> {
        let alloc = BrandedAlloc::new(&counting, brand);
        let env_slice = envs.get(..n_envs).unwrap_or(&[]);
        let file_slice = files.get(..n_files).unwrap_or(&[]);

        // 1. Order-independence invariant: forward vs reverse order MUST produce the same seal.
        let seal_fwd = run_one_sim_session(
            brand,
            &alloc,
            module_key,
            export_hash,
            input_digest,
            env_slice,
            file_slice,
            out_byte,
            false,
            plant,
        )
        .map_err(|err| Broken::Oracle(MacroSessionBroken::UnexpectedError(err)))?;

        let seal_rev = run_one_sim_session(
            brand,
            &alloc,
            module_key,
            export_hash,
            input_digest,
            env_slice,
            file_slice,
            out_byte,
            true,
            plant,
        )
        .map_err(|err| Broken::Oracle(MacroSessionBroken::UnexpectedError(err)))?;

        if seal_fwd != seal_rev {
            return Err(Broken::Oracle(MacroSessionBroken::ReadOrderChangedSeal));
        }

        // 2. Env sensitivity invariant: mutating any observed env var MUST change ExpansionSeal.
        let mut envs_mut = envs;
        if let Some(slot) = envs_mut.get_mut(env_mut_idx) {
            if slot.present {
                slot.val_byte = slot.val_byte.wrapping_add(1);
            } else {
                slot.present = true;
            }
        }
        let seal_env_mut = run_one_sim_session(
            brand,
            &alloc,
            module_key,
            export_hash,
            input_digest,
            envs_mut.get(..n_envs).unwrap_or(&[]),
            file_slice,
            out_byte,
            false,
            plant,
        )
        .map_err(|err| Broken::Oracle(MacroSessionBroken::UnexpectedError(err)))?;
        if seal_env_mut == seal_fwd {
            return Err(Broken::Oracle(MacroSessionBroken::EnvChangeEscapedSeal));
        }

        // 3. File sensitivity invariant: mutating any observed file MUST change ExpansionSeal.
        let mut files_mut = files;
        if let Some(slot) = files_mut.get_mut(file_mut_idx) {
            if slot.present {
                slot.val_byte = slot.val_byte.wrapping_add(1);
            } else {
                slot.present = true;
            }
        }
        let seal_file_mut = run_one_sim_session(
            brand,
            &alloc,
            module_key,
            export_hash,
            input_digest,
            env_slice,
            files_mut.get(..n_files).unwrap_or(&[]),
            out_byte,
            false,
            plant,
        )
        .map_err(|err| Broken::Oracle(MacroSessionBroken::UnexpectedError(err)))?;
        if seal_file_mut == seal_fwd {
            return Err(Broken::Oracle(MacroSessionBroken::FileChangeEscapedSeal));
        }

        // 4. Output sensitivity invariant: mutating output bytes MUST change ExpansionSeal.
        let seal_out_mut = run_one_sim_session(
            brand,
            &alloc,
            module_key,
            export_hash,
            input_digest,
            env_slice,
            file_slice,
            out_byte.wrapping_add(1),
            false,
            plant,
        )
        .map_err(|err| Broken::Oracle(MacroSessionBroken::UnexpectedError(err)))?;
        if seal_out_mut == seal_fwd {
            return Err(Broken::Oracle(MacroSessionBroken::OutputChangeEscapedSeal));
        }

        Ok(())
    });

    oracle_res?;

    // 5. Zero-leak / zero-misuse invariant across every simulated case.
    if counting.check().is_err() {
        return Err(Broken::Oracle(MacroSessionBroken::LeakyOrCorruptAlloc));
    }
    Ok(())
}

#[test]
fn sim_session_seal_determinism_and_read_sensitivity_oracle() {
    check(Config::cases(300), |tape| run_session_oracle(tape, NoPlant));
}

#[test]
fn sim_planted_controls_catch_omitted_env_and_non_canonical_order() {
    controls(Config::cases(300), |tape, plant: SessionPlant| run_session_oracle(tape, plant));
}
