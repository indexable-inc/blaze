//! Deterministic `#![no_std]` unit tests for `blaze-whole-opt`.
//!
//! Covers Hot/Cold splitting, automatic SoA promotion, range-driven bit-packing & invalid-range
//! rejection, custom internal register-ABI synthesis with strict `ExternC` preservation across
//! AAPCS64/SysV64/Win64, 3-hop cross-boundary specialization & code-size budget enforcement, and
//! `blaze-tab` report formatting.

use crate::abi_synth::{
    AbiBoundary, AbiError, CallEdge, FuncAbiSpec, RegMask, TargetAbi, synthesize_custom_abis,
};
use crate::layout_synth::{
    AffinityPair, FieldAccessProfile, FieldDecl, LayoutConfig, LayoutError, TypeDecl, ValidRange,
    synthesize_layout,
};
use crate::specialize::{
    ArgFact, CallArgExpr, CallBoundary, CallSite, CapabilityWitness, ENTRY_CALLER_ID,
    FuncSpecDecl, GuardKind, GuardSpec, LayoutReportEntry, SpecializeConfig, SpecializeError,
    WholeOptReport, format_whole_opt_blaze_tab, specialize_whole_program,
};

#[test]
fn hot_cold_splitting_reduces_cache_lines_on_256b_struct_with_24b_hot_fields() {
    // Realistic 256B struct with 24B of hot fields (offsets 0, 96, 192 -> cache lines 0, 1, 3)
    // interleaved with 232B of cold debug/error/audit/metadata fields.
    let fields = [
        FieldDecl { name: "price_ticks", byte_size: 8, align: 8, valid_range: None },
        FieldDecl { name: "debug_label", byte_size: 56, align: 8, valid_range: None },
        FieldDecl { name: "error_context", byte_size: 32, align: 8, valid_range: None },
        FieldDecl { name: "qty_remaining", byte_size: 8, align: 8, valid_range: None },
        FieldDecl { name: "audit_payload", byte_size: 88, align: 8, valid_range: None },
        FieldDecl { name: "trader_id", byte_size: 8, align: 8, valid_range: None },
        FieldDecl { name: "cold_metadata", byte_size: 56, align: 8, valid_range: None },
    ];
    let decl = TypeDecl {
        name: "OrderBookEntry",
        module_path: "matching::book",
        fields: &fields,
        array_len_hint: 1_024,
    };
    let profiles = [
        FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 1_000_000 },
        FieldAccessProfile { loop_id: 1, field_idx: 3, weight: 1_000_000 },
        FieldAccessProfile { loop_id: 1, field_idx: 5, weight: 1_000_000 },
    ];
    let config = LayoutConfig::standard_64b();

    let plan = match synthesize_layout(&decl, &profiles, &config) {
        Ok(p) => p,
        Err(e) => panic!("layout synthesis failed: {e:?}"),
    };

    assert_eq!(plan.hot_cold.orig_struct_bytes, 256);
    assert_eq!(plan.orig_offsets[0], 0);
    assert_eq!(plan.orig_offsets[3], 96);
    assert_eq!(plan.orig_offsets[5], 192);

    assert!(plan.hot_cold.split_recommended);
    assert_eq!(plan.hot_cold.hot_part_bytes, 24);
    assert_eq!(plan.hot_cold.cold_part_bytes, 232);
    assert_eq!(plan.hot_cold.hot_slice().len(), 3);
    assert_eq!(plan.hot_cold.cold_slice().len(), 4);

    // Hot fields scattered across 3 cache lines (192B traffic) collapse into 1 cache line (64B).
    assert_eq!(plan.traffic.before_lines_per_iter, 3);
    assert_eq!(plan.traffic.after_lines_per_iter, 1);
    assert_eq!(plan.traffic.before_traffic_bytes_per_iter, 192);
    assert_eq!(plan.traffic.after_traffic_bytes_per_iter, 64);
    assert_eq!(plan.traffic.bytes_saved_pct, 66);
    assert_eq!(plan.traffic.bytes_saved_bps, 6_666);

    // Touching 24B / 256B (9.37% < 50%) over a 1024-element array promotes cleanly to SoA.
    assert!(plan.soa.promoted);
    assert_eq!(plan.soa.touched_bytes, 24);
    assert_eq!(plan.soa.touched_bytes_bps, 937);
    assert_eq!(plan.soa.aos_bytes_per_iter, 256);
    assert_eq!(plan.soa.soa_bytes_per_iter, 24);
    assert_eq!(plan.traffic.streaming_bytes_saved_pct, 90);
    assert!(plan.soa.columns_slice()[0].is_hot);
    assert!(plan.soa.columns_slice()[1].is_hot);
    assert!(plan.soa.columns_slice()[2].is_hot);
    assert!(!plan.soa.columns_slice()[3].is_hot);

    assert_eq!(
        plan.strongest_affinity,
        Some(AffinityPair { field_a: 0, field_b: 3, weight: 1_000_000 })
    );
}

#[test]
fn range_bit_packing_packs_four_fields_into_one_u32_and_rejects_invalid_ranges() {
    // 4 bounded 4B fields (16B total) needing 4 + 6 + 10 + 6 = 26 bits -> packs into 1 u32 (4B).
    let fields = [
        FieldDecl {
            name: "status",
            byte_size: 4,
            align: 4,
            valid_range: ValidRange::new(0, 15),
        },
        FieldDecl {
            name: "priority",
            byte_size: 4,
            align: 4,
            valid_range: ValidRange::new(0, 63),
        },
        FieldDecl {
            name: "shard_id",
            byte_size: 4,
            align: 4,
            valid_range: ValidRange::new(0, 1_023),
        },
        FieldDecl {
            name: "temp_delta",
            byte_size: 4,
            align: 4,
            valid_range: ValidRange::new(-32, 31),
        },
    ];
    let decl = TypeDecl {
        name: "PacketHeader",
        module_path: "net::wire",
        fields: &fields,
        array_len_hint: 64,
    };
    let config = LayoutConfig::standard_64b();

    let plan = match synthesize_layout(&decl, &[], &config) {
        Ok(p) => p,
        Err(e) => panic!("bit-pack synthesis failed: {e:?}"),
    };

    assert_eq!(plan.bit_pack.original_bounded_bytes, 16);
    assert_eq!(plan.bit_pack.packed_bytes, 4);
    assert_eq!(plan.bit_pack.bytes_saved, 12);
    assert_eq!(plan.bit_pack.word_count, 1);
    assert_eq!(plan.bit_pack.words_slice()[0].container_bytes, 4);
    assert_eq!(plan.bit_pack.words_slice()[0].bits_used, 26);
    assert_eq!(plan.bit_pack.words_slice()[0].field_count, 4);

    // Verify every packed field fits non-overlapping inside word 0 (u32) with exact bit widths.
    let mut covered_mask = 0u32;
    let mut saw_biased_field = false;
    for pf in plan.bit_pack.fields_slice() {
        assert_eq!(pf.word_idx, 0);
        let field_mask = ((1u32 << pf.bit_width) - 1) << pf.bit_offset;
        assert_eq!(covered_mask & field_mask, 0, "overlapping bit-packed fields");
        covered_mask |= field_mask;
        if pf.field_idx == 3 {
            assert_eq!(pf.bit_width, 6);
            assert_eq!(pf.bias, -32);
            saw_biased_field = true;
        }
    }
    assert!(saw_biased_field);
    assert_eq!(covered_mask.count_ones(), 26);

    // Exact edge checks on ValidRange::required_bits.
    assert_eq!(ValidRange { min: 7, max: 7 }.required_bits(), Some(0));
    assert_eq!(ValidRange { min: 0, max: 1 }.required_bits(), Some(1));
    assert_eq!(ValidRange { min: i64::MIN, max: i64::MAX }.required_bits(), Some(64));
    assert_eq!(ValidRange::new(10, 5), None);

    // Reject min > max invalid range.
    let bad_range_fields = [FieldDecl {
        name: "broken",
        byte_size: 4,
        align: 4,
        valid_range: Some(ValidRange { min: 10, max: 5 }),
    }];
    let bad_decl = TypeDecl {
        name: "Broken",
        module_path: "bad::mod",
        fields: &bad_range_fields,
        array_len_hint: 0,
    };
    assert_eq!(
        synthesize_layout(&bad_decl, &[], &config),
        Err(LayoutError::InvalidRange { field_idx: 0, min: 10, max: 5 })
    );

    // Reject range requiring more bits than the field's native width (10 bits > 8 bits for u8).
    let too_wide_fields = [FieldDecl {
        name: "tiny_u8",
        byte_size: 1,
        align: 1,
        valid_range: ValidRange::new(0, 1_000),
    }];
    let too_wide_decl = TypeDecl {
        name: "TooWide",
        module_path: "bad::mod",
        fields: &too_wide_fields,
        array_len_hint: 0,
    };
    assert_eq!(
        synthesize_layout(&too_wide_decl, &[], &config),
        Err(LayoutError::RangeExceedsFieldWidth {
            field_idx: 0,
            required_bits: 10,
            field_bits: 8,
        })
    );
}

#[test]
fn custom_internal_abi_eliminates_spills_and_strictly_preserves_extern_c() {
    let funcs = [
        FuncAbiSpec {
            func_id: 1,
            name: "driver",
            boundary: AbiBoundary::Internal,
            param_count: 2,
            ret_count: 1,
            live_across_calls: RegMask::from_slice(&[0, 1, 2, 3]),
            body_clobbers: RegMask::from_slice(&[9, 10]),
            scratch_regs_needed: 2,
        },
        FuncAbiSpec {
            func_id: 2,
            name: "hot_mid",
            boundary: AbiBoundary::Internal,
            param_count: 2,
            ret_count: 1,
            live_across_calls: RegMask::from_slice(&[4, 5]),
            body_clobbers: RegMask::from_slice(&[9, 10, 11]),
            scratch_regs_needed: 3,
        },
        FuncAbiSpec {
            func_id: 3,
            name: "hot_leaf",
            boundary: AbiBoundary::Internal,
            param_count: 2,
            ret_count: 1,
            live_across_calls: RegMask::EMPTY,
            body_clobbers: RegMask::from_slice(&[9, 10, 11]),
            scratch_regs_needed: 3,
        },
        FuncAbiSpec {
            func_id: 4,
            name: "c_ffi_export",
            boundary: AbiBoundary::ExternC,
            param_count: 3,
            ret_count: 1,
            live_across_calls: RegMask::EMPTY,
            body_clobbers: RegMask::from_slice(&[0, 1, 2, 3]),
            scratch_regs_needed: 4,
        },
    ];
    let edges = [
        CallEdge {
            caller: 1,
            callee: 2,
            weight: 100_000,
            arg_regs: RegMask::from_slice(&[10, 11]),
            ret_regs: RegMask::from_slice(&[12]),
        },
        CallEdge {
            caller: 2,
            callee: 3,
            weight: 100_000,
            arg_regs: RegMask::from_slice(&[13, 14]),
            ret_regs: RegMask::from_slice(&[15]),
        },
        CallEdge {
            caller: 1,
            callee: 4,
            weight: 10_000,
            arg_regs: RegMask::from_slice(&[0, 1, 2]),
            ret_regs: RegMask::from_slice(&[0]),
        },
    ];

    let res = match synthesize_custom_abis(TargetAbi::Aapcs64, &funcs, &edges) {
        Ok(r) => r,
        Err(e) => panic!("ABI synthesis failed: {e:?}"),
    };

    assert_eq!(res.internal_customized_count, 3);
    assert_eq!(res.extern_c_preserved_count, 1);

    let mid = match res.plan_for(2) {
        Some(p) => p,
        None => panic!("missing plan for hot_mid"),
    };
    let leaf = match res.plan_for(3) {
        Some(p) => p,
        None => panic!("missing plan for hot_leaf"),
    };
    let ffi = match res.plan_for(4) {
        Some(p) => p,
        None => panic!("missing plan for c_ffi_export"),
    };

    // Internal chain eliminates ALL caller-save spills (4 -> 0 and 2 -> 0) and arg/ret shuffles!
    assert!(!mid.preserved_standard_abi);
    assert_eq!(mid.baseline_spills_per_call, 4);
    assert_eq!(mid.custom_spills_per_call, 0);
    assert_eq!(mid.estimated_spills_saved, 400_000);
    assert_eq!(mid.estimated_moves_saved, 300_000);
    assert!(mid.clobber_mask.is_disjoint(funcs[0].live_across_calls));

    assert!(!leaf.preserved_standard_abi);
    assert_eq!(leaf.baseline_spills_per_call, 2);
    assert_eq!(leaf.custom_spills_per_call, 0);
    assert_eq!(leaf.estimated_spills_saved, 200_000);
    assert!(leaf.clobber_mask.is_disjoint(funcs[1].live_across_calls));
    assert!(leaf.clobber_mask.is_disjoint(funcs[0].live_across_calls));

    assert_eq!(res.total_spills_saved, 600_000);

    // ExternC boundary strictly preserved verbatim under AAPCS64 (including x16/x17 IP0/IP1 clobbers).
    assert!(ffi.preserved_standard_abi);
    assert_eq!(ffi.param_slice(), &[0, 1, 2]);
    assert_eq!(ffi.ret_slice(), &[0]);
    assert_eq!(ffi.clobber_mask, TargetAbi::Aapcs64.std_caller_saved());
    assert!(ffi.clobber_mask.contains(16));
    assert!(ffi.clobber_mask.contains(17));
    assert_eq!(ffi.baseline_spills_per_call, 4);
    assert_eq!(ffi.custom_spills_per_call, 4);
    assert_eq!(ffi.estimated_spills_saved, 0);
    assert_eq!(ffi.estimated_moves_saved, 0);

    // Verify SysV64 and Win64 also strictly preserve their platform ExternC ABIs.
    let sysv_res = match synthesize_custom_abis(TargetAbi::SysV64, &funcs, &edges) {
        Ok(r) => r,
        Err(e) => panic!("SysV64 ABI synthesis failed: {e:?}"),
    };
    let sysv_ffi = match sysv_res.plan_for(4) {
        Some(p) => p,
        None => panic!("missing SysV64 ffi plan"),
    };
    assert!(sysv_ffi.preserved_standard_abi);
    assert_eq!(sysv_ffi.param_slice(), &[7, 6, 2]);
    assert_eq!(sysv_ffi.ret_slice(), &[0]);
    assert_eq!(sysv_ffi.clobber_mask, TargetAbi::SysV64.std_caller_saved());

    let win_res = match synthesize_custom_abis(TargetAbi::Win64, &funcs, &edges) {
        Ok(r) => r,
        Err(e) => panic!("Win64 ABI synthesis failed: {e:?}"),
    };
    let win_ffi = match win_res.plan_for(4) {
        Some(p) => p,
        None => panic!("missing Win64 ffi plan"),
    };
    assert!(win_ffi.preserved_standard_abi);
    assert_eq!(win_ffi.param_slice(), &[1, 2, 8]);
    assert_eq!(win_ffi.ret_slice(), &[0]);
    assert_eq!(win_ffi.clobber_mask, TargetAbi::Win64.std_caller_saved());

    // Reject unknown callee in CallEdge cleanly.
    let bad_edges = [CallEdge {
        caller: 1,
        callee: 999,
        weight: 10,
        arg_regs: RegMask::EMPTY,
        ret_regs: RegMask::EMPTY,
    }];
    assert_eq!(
        synthesize_custom_abis(TargetAbi::Aapcs64, &funcs, &bad_edges),
        Err(AbiError::UnknownFuncId { func_id: 999 })
    );
}

#[test]
fn live_body_writes_force_spills_even_with_free_argument_and_return_registers() {
    let live = RegMask::from_slice(&[0, 1]);
    let caller = FuncAbiSpec {
        func_id: 1,
        name: "caller",
        boundary: AbiBoundary::Internal,
        param_count: 1,
        ret_count: 1,
        live_across_calls: live,
        body_clobbers: RegMask::EMPTY,
        scratch_regs_needed: 0,
    };
    let callee = FuncAbiSpec {
        func_id: 2,
        name: "callee",
        live_across_calls: RegMask::EMPTY,
        body_clobbers: live,
        ..caller
    };
    let edge = CallEdge {
        caller: 1,
        callee: 2,
        weight: 1_000,
        arg_regs: RegMask::from_slice(&[9]),
        ret_regs: RegMask::from_slice(&[10]),
    };
    let result = match synthesize_custom_abis(TargetAbi::Aapcs64, &[caller, callee], &[edge]) {
        Ok(result) => result,
        Err(e) => panic!("ABI synthesis failed: {e:?}"),
    };
    let plan = &result.plans_slice()[1];
    assert_eq!(plan.clobber_mask.intersect(live), live);
    assert_eq!(plan.custom_spills_per_call, 2);
    assert_eq!(result.total_spills_saved, 0);
}

#[test]
fn cross_boundary_specializer_propagates_3_hops_and_enforces_code_budget() {
    // Part A: 3-hop chain propagating ValidRange + CapabilityWitness across RPC & module seams.
    let hop1_guards = [GuardSpec {
        kind: GuardKind::CapabilityBranch { param_idx: 1, witness: CapabilityWitness::BumpAlloc },
        dead_branch_bytes: 40,
        cycles_saved_per_call: 12,
    }];
    let hop2_guards = [GuardSpec {
        kind: GuardKind::BoundsCheck {
            param_idx: 0,
            required: ValidRange { min: 0, max: 200 },
        },
        dead_branch_bytes: 32,
        cycles_saved_per_call: 8,
    }];
    let hop3_guards = [
        GuardSpec {
            kind: GuardKind::BoundsCheck {
                param_idx: 0,
                required: ValidRange { min: 0, max: 255 },
            },
            dead_branch_bytes: 28,
            cycles_saved_per_call: 10,
        },
        GuardSpec {
            kind: GuardKind::CapabilityBranch {
                param_idx: 1,
                witness: CapabilityWitness::BumpAlloc,
            },
            dead_branch_bytes: 44,
            cycles_saved_per_call: 15,
        },
    ];

    let funcs = [
        FuncSpecDecl {
            func_id: 10,
            name: "hop1_decode",
            module_path: "rpc::decode",
            base_code_bytes: 200,
            param_count: 2,
            guards: &hop1_guards,
        },
        FuncSpecDecl {
            func_id: 20,
            name: "hop2_route",
            module_path: "engine::route",
            base_code_bytes: 240,
            param_count: 2,
            guards: &hop2_guards,
        },
        FuncSpecDecl {
            func_id: 30,
            name: "hop3_pack",
            module_path: "storage::pack",
            base_code_bytes: 300,
            param_count: 2,
            guards: &hop3_guards,
        },
    ];

    let site1 = match CallSite::new(
        1,
        ENTRY_CALLER_ID,
        10,
        CallBoundary::CrossRpc,
        100_000,
        &[
            CallArgExpr::Literal(ArgFact::Range(ValidRange { min: 0, max: 100 })),
            CallArgExpr::Literal(ArgFact::Capability(CapabilityWitness::BumpAlloc)),
        ],
    ) {
        Ok(s) => s,
        Err(e) => panic!("site1 build failed: {e:?}"),
    };
    let site2 = match CallSite::new(
        2,
        10,
        20,
        CallBoundary::CrossModule,
        100_000,
        &[
            CallArgExpr::ForwardParamAdd { param_idx: 0, delta: 4 },
            CallArgExpr::ForwardParam(1),
        ],
    ) {
        Ok(s) => s,
        Err(e) => panic!("site2 build failed: {e:?}"),
    };
    let site3 = match CallSite::new(
        3,
        20,
        30,
        CallBoundary::CrossModule,
        100_000,
        &[
            CallArgExpr::ForwardParamClamp {
                param_idx: 0,
                clamp: ValidRange { min: 0, max: 120 },
            },
            CallArgExpr::ForwardParam(1),
        ],
    ) {
        Ok(s) => s,
        Err(e) => panic!("site3 build failed: {e:?}"),
    };
    let sites = [site1, site2, site3];

    let generous =
        SpecializeConfig { max_code_growth_bps: 10_000, max_clones_per_func: 4, min_call_weight: 1 };
    let res = match specialize_whole_program(&funcs, &sites, &generous) {
        Ok(r) => r,
        Err(e) => panic!("3-hop specialization failed: {e:?}"),
    };

    assert_eq!(res.clone_count, 3);
    assert_eq!(res.total_added_bytes, 160 + 208 + 228);
    assert_eq!(res.total_checks_eliminated, 2);
    assert_eq!(res.total_dead_branches_deleted, 2);
    assert_eq!(res.total_dead_branch_bytes_saved, 144);
    assert_eq!(res.budget_rejected_count, 0);

    let c1 = match res.clone_for_site(1) {
        Some(c) => c,
        None => panic!("missing hop1 clone"),
    };
    let c2 = match res.clone_for_site(2) {
        Some(c) => c,
        None => panic!("missing hop2 clone"),
    };
    let c3 = match res.clone_for_site(3) {
        Some(c) => c,
        None => panic!("missing hop3 clone"),
    };

    assert_eq!(c1.hop_depth, 1);
    assert_eq!(c1.facts_slice()[0], ArgFact::Range(ValidRange { min: 0, max: 100 }));
    assert_eq!(c1.dead_branches_deleted, 1);

    assert_eq!(c2.hop_depth, 2);
    assert_eq!(c2.facts_slice()[0], ArgFact::Range(ValidRange { min: 4, max: 104 }));
    assert_eq!(c2.checks_eliminated, 1);

    assert_eq!(c3.hop_depth, 3);
    assert_eq!(c3.facts_slice()[0], ArgFact::Range(ValidRange { min: 4, max: 104 }));
    assert_eq!(c3.facts_slice()[1], ArgFact::Capability(CapabilityWitness::BumpAlloc));
    assert_eq!(c3.checks_eliminated, 1);
    assert_eq!(c3.dead_branches_deleted, 1);
    assert_eq!(c3.clone_code_bytes, 228);

    // Part B: Strict code-size growth budget admits only highest-priority hot clone.
    let guard_40 = [GuardSpec {
        kind: GuardKind::BoundsCheck {
            param_idx: 0,
            required: ValidRange { min: 0, max: 64 },
        },
        dead_branch_bytes: 40,
        cycles_saved_per_call: 10,
    }];
    let budget_funcs = [
        FuncSpecDecl {
            func_id: 100,
            name: "cold_fn",
            module_path: "app::cold",
            base_code_bytes: 200,
            param_count: 1,
            guards: &guard_40,
        },
        FuncSpecDecl {
            func_id: 200,
            name: "hot_fn",
            module_path: "app::hot",
            base_code_bytes: 200,
            param_count: 1,
            guards: &guard_40,
        },
        FuncSpecDecl {
            func_id: 300,
            name: "warm_fn",
            module_path: "app::warm",
            base_code_bytes: 200,
            param_count: 1,
            guards: &guard_40,
        },
    ];
    let s_cold = match CallSite::new(
        10,
        ENTRY_CALLER_ID,
        100,
        CallBoundary::CrossModule,
        1_000,
        &[CallArgExpr::Literal(ArgFact::ConstInt(8))],
    ) {
        Ok(s) => s,
        Err(e) => panic!("s_cold failed: {e:?}"),
    };
    let s_hot = match CallSite::new(
        20,
        ENTRY_CALLER_ID,
        200,
        CallBoundary::CrossModule,
        500_000,
        &[CallArgExpr::Literal(ArgFact::ConstInt(8))],
    ) {
        Ok(s) => s,
        Err(e) => panic!("s_hot failed: {e:?}"),
    };
    let s_warm = match CallSite::new(
        30,
        ENTRY_CALLER_ID,
        300,
        CallBoundary::CrossModule,
        50_000,
        &[CallArgExpr::Literal(ArgFact::ConstInt(8))],
    ) {
        Ok(s) => s,
        Err(e) => panic!("s_warm failed: {e:?}"),
    };
    let budget_sites = [s_cold, s_hot, s_warm];

    // 30% of 600B = 180B budget -> fits exactly 1 clone of 160B (200 - 40), rejects the other 2.
    let tight =
        SpecializeConfig { max_code_growth_bps: 3_000, max_clones_per_func: 4, min_call_weight: 1 };
    let budget_res = match specialize_whole_program(&budget_funcs, &budget_sites, &tight) {
        Ok(r) => r,
        Err(e) => panic!("budget specialization failed: {e:?}"),
    };

    assert_eq!(budget_res.total_base_bytes, 600);
    assert_eq!(budget_res.max_allowed_added_bytes, 180);
    assert_eq!(budget_res.total_added_bytes, 160);
    assert!(budget_res.total_added_bytes <= budget_res.max_allowed_added_bytes);
    assert_eq!(budget_res.clone_count, 1);
    assert_eq!(budget_res.budget_rejected_count, 2);
    assert_eq!(budget_res.clones_slice()[0].orig_func_id, 200);
    assert!(budget_res.clone_for_site(20).is_some());
    assert!(budget_res.clone_for_site(10).is_none());
    assert!(budget_res.clone_for_site(30).is_none());

    // Reject invalid range in call site literal cleanly.
    let bad_site = match CallSite::new(
        99,
        ENTRY_CALLER_ID,
        100,
        CallBoundary::SameModule,
        10,
        &[CallArgExpr::Literal(ArgFact::Range(ValidRange { min: 50, max: 10 }))],
    ) {
        Ok(s) => s,
        Err(e) => panic!("bad_site construction failed: {e:?}"),
    };
    assert_eq!(
        specialize_whole_program(&budget_funcs, &[bad_site], &tight),
        Err(SpecializeError::InvalidRange { min: 50, max: 10 })
    );
}

#[test]
fn blaze_tab_report_emits_layout_abi_and_specialization_metrics() {
    let fields = [
        FieldDecl { name: "price", byte_size: 8, align: 8, valid_range: None },
        FieldDecl { name: "cold_a", byte_size: 88, align: 8, valid_range: None },
        FieldDecl { name: "qty", byte_size: 8, align: 8, valid_range: None },
        FieldDecl { name: "cold_b", byte_size: 152, align: 8, valid_range: None },
    ];
    let decl = TypeDecl {
        name: "QuoteSlot",
        module_path: "md::quote",
        fields: &fields,
        array_len_hint: 512,
    };
    let profiles = [
        FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 50_000 },
        FieldAccessProfile { loop_id: 1, field_idx: 2, weight: 50_000 },
    ];
    let layout_plan = match synthesize_layout(&decl, &profiles, &LayoutConfig::standard_64b()) {
        Ok(p) => p,
        Err(e) => panic!("layout failed: {e:?}"),
    };

    let abi_funcs = [
        FuncAbiSpec {
            func_id: 1,
            name: "caller",
            boundary: AbiBoundary::Internal,
            param_count: 1,
            ret_count: 1,
            live_across_calls: RegMask::from_slice(&[0, 1]),
            body_clobbers: RegMask::from_slice(&[2]),
            scratch_regs_needed: 1,
        },
        FuncAbiSpec {
            func_id: 2,
            name: "callee",
            boundary: AbiBoundary::Internal,
            param_count: 1,
            ret_count: 1,
            live_across_calls: RegMask::EMPTY,
            body_clobbers: RegMask::from_slice(&[9, 10]),
            scratch_regs_needed: 2,
        },
    ];
    let abi_edges = [CallEdge {
        caller: 1,
        callee: 2,
        weight: 1_000,
        arg_regs: RegMask::from_slice(&[9]),
        ret_regs: RegMask::from_slice(&[10]),
    }];
    let mut abi_res = match synthesize_custom_abis(TargetAbi::Aapcs64, &abi_funcs, &abi_edges) {
        Ok(r) => r,
        Err(e) => panic!("abi failed: {e:?}"),
    };

    let guards = [GuardSpec {
        kind: GuardKind::CapabilityBranch { param_idx: 0, witness: CapabilityWitness::BumpAlloc },
        dead_branch_bytes: 32,
        cycles_saved_per_call: 9,
    }];
    let spec_funcs = [FuncSpecDecl {
        func_id: 7,
        name: "encode_frame",
        module_path: "wire::frame",
        base_code_bytes: 128,
        param_count: 1,
        guards: &guards,
    }];
    let site = match CallSite::new(
        1,
        ENTRY_CALLER_ID,
        7,
        CallBoundary::CrossRpc,
        2_000,
        &[CallArgExpr::Literal(ArgFact::Capability(CapabilityWitness::BumpAlloc))],
    ) {
        Ok(s) => s,
        Err(e) => panic!("site failed: {e:?}"),
    };
    let mut spec_res = match specialize_whole_program(
        &spec_funcs,
        &[site],
        &SpecializeConfig { max_code_growth_bps: 10_000, max_clones_per_func: 4, min_call_weight: 1 },
    ) {
        Ok(r) => r,
        Err(e) => panic!("spec failed: {e:?}"),
    };

    let layout_entries = [LayoutReportEntry { type_name: "QuoteSlot", plan: &layout_plan }];
    let report = WholeOptReport {
        layouts: &layout_entries,
        abi_funcs: &abi_funcs,
        abi: &abi_res,
        spec_funcs: &spec_funcs,
        spec: &spec_res,
    };
    let tab = format_whole_opt_blaze_tab::<4096>(&report);
    assert!(!tab.is_truncated());
    let text = tab.as_str();
    assert!(text.contains("[[type orig_bytes hot_bytes before_lines after_lines bytes_saved_pct soa_promoted bitpack_bytes_saved];"));
    assert!(text.contains("[QuoteSlot 256 16 2 1 50 true 0]"));
    assert!(text.contains("[callee aapcs64 internal true 2 0 2000 2000]"));
    assert!(text.contains("[1 encode_frame cross_rpc 1 0 1 32 96]"));
    assert!(text.contains("[1 0 2000 1 0 1 7500 0]]"));

    // Public counts can be corrupted after synthesis. Never expose padding or
    // return a previously valid lookup through a malformed prefix.
    let callee = &mut abi_res.plans[1];
    callee.param_count = u8::MAX;
    callee.ret_count = u8::MAX;
    assert!(callee.param_slice().is_empty());
    assert!(callee.ret_slice().is_empty());
    abi_res.plan_count = usize::MAX;
    assert!(abi_res.plans_slice().is_empty());
    assert!(abi_res.plan_for(2).is_none());

    spec_res.clones[0].arg_count = u8::MAX;
    assert!(spec_res.clones[0].facts_slice().is_empty());
    spec_res.binding_count = usize::MAX;
    assert!(spec_res.bindings_slice().is_empty());
    assert!(spec_res.clone_for_site(1).is_none());
    spec_res.binding_count = 1;
    spec_res.clone_count = usize::MAX;
    assert!(spec_res.clones_slice().is_empty());
    assert!(spec_res.clone_for_site(1).is_none());
    assert_eq!(spec_res.clones_for_func(7), 0);
}

const fn table_field(index: u16, bits: u16, reads: u64, writes: u64) -> crate::TableFieldProfile {
    crate::TableFieldProfile {
        field_index: index,
        byte_size: 1,
        bit_width: bits,
        reads_per_tick: reads,
        writes_per_tick: writes,
    }
}

#[test]
fn table_policy_checks_size_before_packing_and_packing_before_traffic() {
    use crate::{TableLayoutChoice::*, choose_layout_from_pgo};
    const FLAGS: [crate::TableFieldProfile; 2] =
        [table_field(0, 1, 0, 0), table_field(1, 4, 0, 0)];
    const PACKED: crate::TableLayoutChoice = choose_layout_from_pgo(&FLAGS, 32);
    assert_eq!(PACKED, BitPacked);
    assert_eq!(choose_layout_from_pgo(&[], 32), AoS);
    assert_eq!(choose_layout_from_pgo(&FLAGS[..1], usize::MAX), AoS);
    assert_eq!(choose_layout_from_pgo(&FLAGS, 31), AoS);
    for width in [0, 5, 8, u16::MAX] {
        let fields = [FLAGS[0], table_field(1, width, 0, 0)];
        assert_eq!(choose_layout_from_pgo(&fields, 32), AoS);
    }
}

#[test]
fn table_policy_and_planner_agree_on_peak_and_total_traffic_boundaries() {
    use crate::{TableLayoutChoice::*, choose_layout_from_pgo};
    let field = FieldDecl { name: "byte", byte_size: 1, align: 1, valid_range: None };
    let fields = [field; 5];
    let decl = TypeDecl { name: "Row", module_path: "test", fields: &fields, array_len_hint: 32 };
    for (weights, expected) in [
        ([0, 0, 0, 0, 0], AoS),
        ([100, 20, 20, 20, 20], AoS),
        ([100, 19, 0, 0, 0], Soa),
        ([100, 20, 0, 0, 0], HybridHotCold),
        ([100, 20, 6, 6, 6], Soa),
        ([100, 20, 6, 6, 5], HybridHotCold),
        // Hot traffic is 120. At 150 total it carries exactly 80%.
        ([100, 20, 12, 12, 5], HybridHotCold),
        ([100, 20, 12, 13, 5], HybridHotCold),
        ([100, 20, 13, 13, 5], Soa),
        ([u64::MAX, u64::MAX, 0, 0, 0], HybridHotCold),
    ] {
        let mut inputs = [table_field(0, 8, 0, 0); 5];
        let mut samples = [FieldAccessProfile { loop_id: 1, field_idx: 0, weight: 0 }; 5];
        for (idx, ((input, sample), weight)) in
            (0u16..).zip(inputs.iter_mut().zip(&mut samples).zip(weights))
        {
            *input = table_field(idx, 8, 0, weight);
            *sample = FieldAccessProfile { loop_id: 1, field_idx: idx, weight };
        }
        assert_eq!(choose_layout_from_pgo(&inputs, 32), expected);
        for config in [LayoutConfig::standard_64b(), LayoutConfig::apple_silicon_128b()] {
            let plan = synthesize_layout(&decl, &samples, &config).expect("valid telemetry");
            assert_eq!(plan.table_layout, expected);
        }
    }
}

#[test]
fn planner_uses_proved_widths_saturating_loop_totals_and_actual_row_count() {
    use crate::{TableLayoutChoice::*, choose_layout_from_pgo};
    let first = table_field(0, 8, u64::MAX, 1);
    assert_eq!(first.traffic(), u64::MAX);
    let inputs = [first, table_field(1, 8, 0, 0)];
    assert_eq!(choose_layout_from_pgo(&inputs, 32), Soa);
    let profile = [
        FieldAccessProfile { loop_id: 7, field_idx: 0, weight: u64::MAX },
        FieldAccessProfile { loop_id: 8, field_idx: 0, weight: 1 },
    ];
    let flag = FieldDecl { name: "flag", byte_size: 1, align: 1, valid_range: ValidRange::new(0, 1) };
    let config = LayoutConfig::default();
    for (range, rows, expected) in [
        (None, 16, AoS),
        (None, 31, AoS),
        (None, 32, Soa),
        (ValidRange::new(0, 0), 32, Soa),
        (ValidRange::new(-8, 7), 31, AoS),
        (ValidRange::new(-8, 7), 32, BitPacked),
        (ValidRange::new(-8, 8), 32, Soa),
    ] {
        let fields = [flag, FieldDecl { name: "tag", valid_range: range, ..flag }];
        let decl = TypeDecl { name: "Row", module_path: "test", fields: &fields, array_len_hint: rows };
        let plan = synthesize_layout(&decl, &profile, &config).expect("valid fields");
        assert_eq!(plan.table_layout, expected);
        assert_eq!(plan.soa.columns_slice()[0].weight, first.traffic());
    }
}

#[test]
fn ceiling_ratio_keeps_maximal_sums_and_rounds_only_remainders() {
    assert_eq!(crate::ceil_ratio(0, 2), 0);
    assert_eq!(crate::ceil_ratio(6, 2), 3);
    assert_eq!(crate::ceil_ratio(7, 2), 4);
    assert_eq!(crate::ceil_ratio(u128::MAX, 1), u128::MAX);
    assert_eq!(crate::ceil_ratio(u128::MAX, 2), 1u128 << 127);
}
