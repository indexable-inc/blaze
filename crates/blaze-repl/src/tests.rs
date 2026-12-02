//! Unit and property tests for `blaze-repl`:
//! - zero-stored-allocator layout proofs and leak-checked `Counting` + `DropWith` verification,
//! - multi-turn persistent variable survival (zero re-execution, zero `Serialize`),
//! - `&T` / `&mut T` / `Move` variable-access inference & lattice promotion,
//! - direct & transitive struct/enum redefinition stale-var eviction,
//! - transactional compile-error / panic rollback leaving prior state 100% untouched,
//! - item redefinition & meta-commands,
//! - `EvalResponse` strict JSON round-trip,
//! - deterministic randomized multi-turn state-machine property test.

use core::mem::size_of;

use blaze_api::DiagnosticSeverity;
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{
    BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec, with_brand,
};

use crate::{
    DropFnAddr, EvalDiagnostic, EvalResponse, EvictReason, ItemKind, MetaCommand, RenderOpts,
    ReplDefKey, ReplEdition, ReplError, ReplSession, ReplStateTable, SlotAddr, Snippet, StateError,
    VarAccess, classify_snippet, compute_type_layout_hash, decode_eval_response_json,
    encode_eval_response_json,
};

#[test]
fn zero_stored_allocator_hardware_floor_layouts() {
    assert_eq!(size_of::<ReplDefKey<'_>>(), 24);
    assert_eq!(size_of::<ReplStateTable<'_>>(), 16);
    assert_eq!(size_of::<Option<ReplStateTable<'_>>>(), 16);
    assert_eq!(size_of::<ReplSession<'_>>(), 64);
}

#[test]
fn multi_turn_variable_survival_and_zero_reexecution() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        // Turn 1: define a non-Serialize handle type `CodeDb`.
        let st1 = session
            .stage("pub struct CodeDb { pub epochs: u64 }", RenderOpts::default(), &alloc)
            .expect("stage struct");
        assert!(
            matches!(st1.snippet, Snippet::Item { ref key, .. } if key.kind == ItemKind::Struct)
        );
        let defs_after_t1 = LinearGuard::new(
            st1.rendered.as_ref().unwrap().defs_rs.clone_in(&alloc),
            |s| s.drop_with(&alloc),
        );
        let out1 = session.commit(st1, &alloc);
        assert_eq!(out1.turn, 1);
        assert!(out1.evicted_slots.is_empty());
        out1.drop_with(&alloc);

        // Turn 2: bind a live `CodeDb` handle in RAM (simulated runtime ptr/drop_fn).
        let st2 = session
            .stage("let mut db: CodeDb = CodeDb { epochs: 1 };", RenderOpts::default(), &alloc)
            .expect("stage binding");
        let cell2 = st2.rendered.as_ref().unwrap();
        assert_eq!(cell2.defs_rs.as_str(), defs_after_t1.as_str());
        assert!(cell2.cell_rs.as_str().contains("state.store(\"db\""));
        assert!(cell2.cargo_toml.as_str().contains("edition = \"blaze-2026.11\""));

        let out2 =
            session.commit_with_slot(st2, SlotAddr(0x1000), DropFnAddr(0xD001), None, &alloc);
        assert_eq!(out2.turn, 2);
        assert_eq!(out2.bound_var.as_ref().map(|s| s.as_str()), Some("db"));
        assert_eq!(session.vars().len(), 1);
        assert_eq!(session.state_table().len(), 1);
        out2.drop_with(&alloc);

        // Turn 3: read `db` in a side-effecting expression (must borrow `&CodeDb`).
        let st3 = session
            .stage("db.epochs + 10", RenderOpts::default(), &alloc)
            .expect("stage read expr");
        assert_eq!(st3.var_uses.len(), 1);
        assert_eq!(st3.var_uses[0].name.as_str(), "db");
        assert_eq!(st3.var_uses[0].access, VarAccess::Borrow);
        assert!(
            st3.rendered
                .as_ref()
                .unwrap()
                .cell_rs
                .as_str()
                .contains("let db: &CodeDb = state.borrow::<CodeDb>(\"db\"")
        );
        let out3 = session.commit(st3, &alloc);
        assert_eq!(out3.turn, 3);
        assert!(out3.evicted_slots.is_empty());
        out3.drop_with(&alloc);

        // Turn 4: mutate `db` in place (`&mut CodeDb`) — turn 3's expression is NOT re-emitted!
        let st4 = session
            .stage("db.epochs += 1;", RenderOpts::default(), &alloc)
            .expect("stage mut stmt");
        assert_eq!(st4.var_uses.len(), 1);
        assert_eq!(st4.var_uses[0].access, VarAccess::BorrowMut);
        let cell4 = st4.rendered.as_ref().unwrap();
        assert!(
            cell4
                .cell_rs
                .as_str()
                .contains("let db: &mut CodeDb = state.borrow_mut::<CodeDb>(\"db\"")
        );
        assert!(
            !cell4.cell_rs.as_str().contains("db.epochs + 10"),
            "prior expression must never be re-executed"
        );
        let out4 = session.commit(st4, &alloc);
        assert_eq!(out4.turn, 4);
        out4.drop_with(&alloc);

        let slot = session.state_table().get("db").expect("db still live");
        assert_eq!(slot.ptr, SlotAddr(0x1000));
        assert_eq!(slot.drop_fn, DropFnAddr(0xD001));
    });
    counting.assert_empty();
}

#[test]
fn infer_borrow_borrow_mut_and_move_precisely() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let s1 = session
            .stage("let cfg: Config = Config::new();", RenderOpts::default(), &alloc)
            .unwrap();
        session.commit_with_slot(s1, SlotAddr(0x10), DropFnAddr(0xA1), None, &alloc).drop_with(&alloc);

        let s2 = session
            .stage("let mut buf: GpuBuf = GpuBuf::alloc(64);", RenderOpts::default(), &alloc)
            .unwrap();
        session.commit_with_slot(s2, SlotAddr(0x20), DropFnAddr(0xA2), None, &alloc).drop_with(&alloc);

        let s3 = session.stage("let mut count: i64 = 0;", RenderOpts::default(), &alloc).unwrap();
        session.commit_with_slot(s3, SlotAddr(0x30), DropFnAddr(0x0), None, &alloc).drop_with(&alloc);

        // 1. Macro formatting + comment + string literal + field name must NOT trigger move.
        let st_read = session
            .stage(
                r#"/* drop(buf) */ let s = "buf = 1"; println!("{:?} {}", cfg, count + 1); other.buf"#,
                RenderOpts::default(),
                &alloc,
            )
            .unwrap();
        assert_eq!(st_read.var_uses.len(), 2, "buf only appeared in comment/string/.field");
        assert_eq!(st_read.var_uses[0].name.as_str(), "cfg");
        assert_eq!(st_read.var_uses[0].access, VarAccess::Borrow);
        assert_eq!(st_read.var_uses[1].name.as_str(), "count");
        assert_eq!(st_read.var_uses[1].access, VarAccess::Borrow);
        session.rollback(st_read, &alloc);

        // 2. Explicit `&mut buf` and mutating method `buf.push(1)` infer `BorrowMut`.
        let st_mut_ref = session.stage("upload(&mut buf);", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(st_mut_ref.var_uses.len(), 1);
        assert_eq!(st_mut_ref.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_ref, &alloc);

        let st_mut_method = session.stage("buf.push(42);", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(st_mut_method.var_uses.len(), 1);
        assert_eq!(st_mut_method.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_method, &alloc);

        // 3. Direct read-only method `buf.len()` infers `Borrow`.
        let st_len = session.stage("buf.len()", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(st_len.var_uses.len(), 1);
        assert_eq!(st_len.var_uses[0].access, VarAccess::Borrow);
        session.rollback(st_len, &alloc);

        // 4. Combined read + move (`buf.len()` then `drop(buf)`) joins to `Move`.
        let st_move =
            session.stage("let n = buf.len(); drop(buf); n", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(st_move.var_uses.len(), 1);
        assert_eq!(st_move.var_uses[0].name.as_str(), "buf");
        assert_eq!(st_move.var_uses[0].access, VarAccess::Move);
        assert!(
            st_move
                .rendered
                .as_ref()
                .unwrap()
                .cell_rs
                .as_str()
                .contains("let buf: GpuBuf = state.take::<GpuBuf>(\"buf\"")
        );

        let out = session.commit(st_move, &alloc);
        assert_eq!(out.moved_vars.len(), 1);
        assert_eq!(out.moved_vars[0].as_str(), "buf");
        assert_eq!(out.evicted_slots.len(), 1);
        assert_eq!(out.evicted_slots[0].reason, EvictReason::Moved);
        assert_eq!(out.evicted_slots[0].ptr, SlotAddr(0x20));
        out.drop_with(&alloc);

        assert!(session.var("buf").is_none());
        assert!(session.state_table().get("buf").is_none());
        assert!(session.var("cfg").is_some());
        assert!(session.var("count").is_some());
    });
    counting.assert_empty();
}

#[test]
fn struct_redefinition_evicts_direct_and_transitive_stale_vars() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let st = session.stage("struct Point { x: i32, y: i32 }", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        let st = session.stage("struct Wrapper { inner: Point }", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        let st = session.stage("struct Tag(u32);", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);

        let st = session.stage("let p = Point { x: 1, y: 2 };", RenderOpts::default(), &alloc).unwrap();
        session.commit_with_slot(st, SlotAddr(0xA001), DropFnAddr(0xF001), None, &alloc).drop_with(&alloc);
        let st = session
            .stage("let w: Wrapper = Wrapper { inner: Point { x: 3, y: 4 } };", RenderOpts::default(), &alloc)
            .unwrap();
        session.commit_with_slot(st, SlotAddr(0xA002), DropFnAddr(0xF002), None, &alloc).drop_with(&alloc);
        let st = session.stage("let t: Tag = Tag(7);", RenderOpts::default(), &alloc).unwrap();
        session.commit_with_slot(st, SlotAddr(0xA003), DropFnAddr(0xF003), None, &alloc).drop_with(&alloc);

        let old_point_hash = session.var("p").unwrap().layout_hash;
        let old_tag_hash = session.var("t").unwrap().layout_hash;

        // Redefine `Point` with a different layout!
        let redef = session
            .stage("struct Point { x: f64, y: f64, z: f64 }", RenderOpts::default(), &alloc)
            .unwrap();
        assert_eq!(redef.stale_var_names.len(), 2);
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "p"));
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "w"));

        // Before commit, old state is still untouched!
        assert_eq!(session.vars().len(), 3);
        assert!(session.state_table().check_slot("p", old_point_hash, &alloc).is_ok());

        let out = session.commit(redef, &alloc);
        assert_eq!(out.evicted_slots.len(), 2);
        assert!(
            out.evicted_slots.iter().any(|e| e.name.as_str() == "p"
                && e.reason == EvictReason::StaleType
                && e.ptr == SlotAddr(0xA001)
                && e.drop_fn == DropFnAddr(0xF001))
        );
        assert!(
            out.evicted_slots.iter().any(|e| e.name.as_str() == "w"
                && e.reason == EvictReason::StaleType
                && e.ptr == SlotAddr(0xA002)
                && e.drop_fn == DropFnAddr(0xF002))
        );
        out.drop_with(&alloc);

        assert!(session.var("p").is_none());
        assert!(session.var("w").is_none());
        assert_eq!(session.vars().len(), 1);
        assert_eq!(session.vars()[0].name.as_str(), "t");
        assert_eq!(session.vars()[0].layout_hash, old_tag_hash);

        let wrong_hash = [0xFFu8; 32];
        let err = session
            .state_table()
            .check_slot("t", wrong_hash, &alloc)
            .expect_err("must reject stale hash");
        assert!(matches!(err, StateError::LayoutMismatch { .. }));
        err.drop_with(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn compile_error_and_panic_rollback_leaves_session_untouched() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let s1 = session.stage("struct S { a: u64 }", RenderOpts::default(), &alloc).unwrap();
        session.commit(s1, &alloc).drop_with(&alloc);
        let s2 = session.stage("let x: S = S { a: 42 };", RenderOpts::default(), &alloc).unwrap();
        session.commit_with_slot(s2, SlotAddr(0x5555), DropFnAddr(0x6666), None, &alloc).drop_with(&alloc);

        let turn_before = session.turn();
        let items_before = session.items().len();
        let vars_before = session.vars().len();
        let hash_before = session.var("x").unwrap().layout_hash;

        // 1. Broken type redefinition → rollback.
        let bad_redef =
            session.stage("struct S { a: NonExistentType }", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(bad_redef.stale_var_names.len(), 1);
        session.rollback(bad_redef, &alloc);

        // 2. Runtime panic after move → rollback.
        let panic_move =
            session.stage("drop(x); panic!(\"boom\");", RenderOpts::default(), &alloc).unwrap();
        assert_eq!(panic_move.var_uses[0].access, VarAccess::Move);
        session.rollback(panic_move, &alloc);

        // 3. Broken rebinding → rollback.
        let bad_rebind =
            session.stage("let x: i32 = \"not an int\";", RenderOpts::default(), &alloc).unwrap();
        session.rollback(bad_rebind, &alloc);

        assert_eq!(session.turn(), turn_before);
        assert_eq!(session.items().len(), items_before);
        assert_eq!(session.vars().len(), vars_before);
        assert_eq!(session.var("x").unwrap().layout_hash, hash_before);
        let slot = session.state_table().get("x").expect("x survived rollback");
        assert_eq!(slot.ptr, SlotAddr(0x5555));
        assert_eq!(slot.drop_fn, DropFnAddr(0x6666));
    });
    counting.assert_empty();
}

#[test]
fn item_redefinition_replaces_same_key_and_preserves_distinct_impls() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let st = session.stage("fn double(x: i64) -> i64 { x * 2 }", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        let st = session.stage("fn double(x: i64) -> i64 { x + x }", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        assert_eq!(session.items().len(), 1);
        assert!(session.items()[0].src.as_str().contains("x + x"));

        let st = session.stage("impl Foo { fn a(&self) {} }", RenderOpts::default(), &alloc).unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        let st = session
            .stage("impl Clone for Foo { fn clone(&self) -> Self { *self } }", RenderOpts::default(), &alloc)
            .unwrap();
        session.commit(st, &alloc).drop_with(&alloc);
        assert_eq!(session.items().len(), 3);
    });
    counting.assert_empty();
}

#[test]
fn meta_commands_and_unknown_refusal() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let s_help = classify_snippet(":help", &alloc);
        assert_eq!(s_help, Snippet::Meta(MetaCommand::Help));
        s_help.drop_with(&alloc);

        let s_ed = classify_snippet(":edition 2024", &alloc);
        assert_eq!(s_ed, Snippet::Meta(MetaCommand::Edition(ReplEdition::Rust2024)));
        s_ed.drop_with(&alloc);

        let err1 = session.stage(":edition rust1999", RenderOpts::default(), &alloc).unwrap_err();
        assert!(matches!(err1, ReplError::UnknownMetaCommand(_)));
        err1.drop_with(&alloc);

        let err2 = session.stage(":bogus", RenderOpts::default(), &alloc).unwrap_err();
        assert!(matches!(err2, ReplError::UnknownMetaCommand(_)));
        err2.drop_with(&alloc);

        let ed = session.stage(":edition 2024", RenderOpts::default(), &alloc).unwrap();
        session.commit(ed, &alloc).drop_with(&alloc);
        assert_eq!(session.edition(), ReplEdition::Rust2024);

        let bind = session.stage("let a: i64 = 1;", RenderOpts::default(), &alloc).unwrap();
        session.commit_with_slot(bind, SlotAddr(0x11), DropFnAddr(0x22), None, &alloc).drop_with(&alloc);
        let reset = session.stage(":reset", RenderOpts::default(), &alloc).unwrap();
        let out = session.commit(reset, &alloc);
        assert_eq!(out.turn, 0);
        assert_eq!(out.evicted_slots.len(), 1);
        assert_eq!(out.evicted_slots[0].reason, EvictReason::SessionReset);
        out.drop_with(&alloc);
        assert!(session.vars().is_empty());
        assert!(session.state_table().is_empty());
    });
    counting.assert_empty();
}

#[test]
fn eval_response_json_round_trip_and_strict_refusal() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let mut diags = UnmanagedVec::new();
        diags.push(
            &alloc,
            EvalDiagnostic {
                severity: DiagnosticSeverity::Error,
                code: Some(UnmanagedString::from_str_in(&alloc, "E0425")),
                message: UnmanagedString::from_str_in(&alloc, "cannot find value `z` in this scope"),
                file: Some(UnmanagedString::from_str_in(&alloc, "src/cell.rs")),
                line: Some(12),
                column: Some(9),
            },
        );

        let err_resp = LinearGuard::new(
            EvalResponse {
                ok: false,
                turn: 4,
                value: None,
                stdout: UnmanagedString::new(),
                stderr: UnmanagedString::from_str_in(&alloc, "error[E0425]\n"),
                diagnostics: diags,
                wall_ms: 17,
            },
            |r| r.drop_with(&alloc),
        );
        let json = LinearGuard::new(encode_eval_response_json(&err_resp, &alloc), |s| {
            s.drop_with(&alloc)
        });
        let back = LinearGuard::new(
            decode_eval_response_json(json.as_str(), &alloc).expect("round-trip err EvalResponse"),
            |r| r.drop_with(&alloc),
        );
        assert_eq!(*back, *err_resp);

        let ok_resp = LinearGuard::new(
            EvalResponse::ok(
                5,
                Some(UnmanagedString::from_str_in(&alloc, "42")),
                UnmanagedString::from_str_in(&alloc, "hello\n"),
                UnmanagedString::new(),
                3,
            ),
            |r| r.drop_with(&alloc),
        );
        let ok_json = LinearGuard::new(encode_eval_response_json(&ok_resp, &alloc), |s| {
            s.drop_with(&alloc)
        });
        assert_eq!(
            ok_json.as_str(),
            r#"{"diagnostics":[],"ok":true,"stderr":"","stdout":"hello\n","turn":5,"value":"42","wall_ms":3}"#
        );
        let ok_back = LinearGuard::new(
            decode_eval_response_json(ok_json.as_str(), &alloc).expect("round-trip ok"),
            |r| r.drop_with(&alloc),
        );
        assert_eq!(*ok_back, *ok_resp);

        let bad = r#"{"diagnostics":[],"extra":1,"ok":true,"stderr":"","stdout":"","turn":1,"wall_ms":0}"#;
        assert!(decode_eval_response_json(bad, &alloc).is_err());
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// Deterministic randomized multi-turn property test (500 operations, zero leaks)
// ---------------------------------------------------------------------------

struct Rng64(u64);

impl Rng64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, upper: usize) -> usize {
        (self.next() as usize) % upper
    }
}

#[test]
fn property_multi_turn_session_invariants_across_500_random_ops() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut rng = Rng64(0xB1A2_E5E5_5104_2026);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(&alloc)
        });

        let struct_defs = [
            "struct A { x: i32 }",
            "struct A { x: i64, y: i64 }",
            "struct A { tag: u8, val: f64 }",
            "struct B { inner: A }",
            "struct B { inner: A, extra: bool }",
            "struct C { flag: bool }",
        ];
        let var_names = ["v0", "v1", "v2", "v3"];
        let types = ["A", "B", "C", "i64"];

        let mut next_ptr = 0x1_0000usize;

        for step in 0..500usize {
            let prev_turn = session.turn();
            let prev_items_len = session.items().len();
            let prev_vars_len = session.vars().len();
            let prev_table_len = session.state_table().len();

            let op = rng.range(7);
            let mut snippet: UnmanagedString<'_> = UnmanagedString::new();
            match op {
                0 => snippet.push_str(&alloc, struct_defs[rng.range(struct_defs.len())]),
                1 => {
                    let vn = var_names[rng.range(var_names.len())];
                    let ty = types[rng.range(types.len())];
                    snippet.push_str(&alloc, "let mut ");
                    snippet.push_str(&alloc, vn);
                    snippet.push_str(&alloc, ": ");
                    snippet.push_str(&alloc, ty);
                    snippet.push_str(&alloc, " = Default::default();");
                }
                2 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str(&alloc, "println!(\"{:?}\", ");
                    snippet.push_str(&alloc, vn);
                    snippet.push_str(&alloc, ")");
                }
                3 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str(&alloc, vn);
                    snippet.push_str(&alloc, ".set_val(1);");
                }
                4 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str(&alloc, "drop(");
                    snippet.push_str(&alloc, vn);
                    snippet.push_str(&alloc, ");");
                }
                5 => snippet.push_str(&alloc, "1 + 2"),
                _ => snippet.push_str(&alloc, ":reset"),
            };

            let staged = session.stage(snippet.as_str(), RenderOpts::default(), &alloc).expect("valid stage");
            snippet.free(&alloc);

            let simulate_failure = op != 6 && rng.range(4) == 0;
            if simulate_failure {
                session.rollback(staged, &alloc);
                assert_eq!(session.turn(), prev_turn, "step {step}: rollback mutated turn");
                assert_eq!(session.items().len(), prev_items_len, "step {step}: rollback mutated items");
                assert_eq!(session.vars().len(), prev_vars_len, "step {step}: rollback mutated vars");
                assert_eq!(
                    session.state_table().len(),
                    prev_table_len,
                    "step {step}: rollback mutated state_table"
                );
            } else {
                next_ptr += 0x10;
                let out = session.commit_with_slot(
                    staged,
                    SlotAddr(next_ptr),
                    DropFnAddr(next_ptr | 1),
                    None,
                    &alloc,
                );
                out.drop_with(&alloc);
            }

            assert_eq!(
                session.vars().len(),
                session.state_table().len(),
                "step {step}: vars/state_table length drift"
            );
            for var in session.vars() {
                let slot = session
                    .state_table()
                    .get(var.name.as_str())
                    .expect("every var must have a matching state slot");
                assert_eq!(slot.layout_hash, var.layout_hash, "step {step}: slot/var hash drift");
                assert_eq!(slot.ty_text.as_str(), var.ty_text.as_str());
                let expected_hash =
                    compute_type_layout_hash(var.ty_text.as_str(), session.items(), &alloc);
                assert_eq!(
                    var.layout_hash,
                    expected_hash,
                    "step {step}: stale live variable `{}` survived type redefinition",
                    var.name.as_str()
                );
            }
        }
    });
    counting.assert_empty();
}
