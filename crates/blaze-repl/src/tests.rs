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
    ReplDefKey, ReplEdition, ReplError, ReplSession, ReplStateTable, SlotAddr, Snippet,
    StagedCell, StateError, VarAccess, classify_snippet, compute_type_layout_hash,
    decode_eval_response_json, encode_eval_response_json, infer_rhs_type_hint,
    render_session_main_rs, split_repl_output, split_snippet_units,
};

fn stage_ok<'id, A: core::alloc::Allocator>(
    session: &ReplSession<'id>,
    snippet: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> StagedCell<'id> {
    match session.stage(snippet, RenderOpts::default(), alloc) {
        Ok(staged) => staged,
        Err(err) => {
            err.free(alloc);
            panic!("expected stage Ok for `{snippet}`");
        }
    }
}

fn stage_err<'id, A: core::alloc::Allocator>(
    session: &ReplSession<'id>,
    snippet: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> ReplError<'id> {
    match session.stage(snippet, RenderOpts::default(), alloc) {
        Ok(staged) => {
            staged.free(alloc);
            panic!("expected stage Err for `{snippet}`");
        }
        Err(err) => err,
    }
}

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
        let st1 = stage_ok(&session, "pub struct CodeDb { pub epochs: u64 }", &alloc);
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
        let st2 = stage_ok(&session, "let mut db: CodeDb = CodeDb { epochs: 1 };", &alloc);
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
        let st3 = stage_ok(&session, "db.epochs + 10", &alloc);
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
        let st4 = stage_ok(&session, "db.epochs += 1;", &alloc);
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

        let s1 = stage_ok(&session, "let cfg: Config = Config::new();", &alloc);
        session.commit_with_slot(s1, SlotAddr(0x10), DropFnAddr(0xA1), None, &alloc).drop_with(&alloc);

        let s2 = stage_ok(&session, "let mut buf: GpuBuf = GpuBuf::alloc(64);", &alloc);
        session.commit_with_slot(s2, SlotAddr(0x20), DropFnAddr(0xA2), None, &alloc).drop_with(&alloc);

        let s3 = stage_ok(&session, "let mut count: i64 = 0;", &alloc);
        session.commit_with_slot(s3, SlotAddr(0x30), DropFnAddr(0x0), None, &alloc).drop_with(&alloc);

        // 1. Macro formatting + comment + string literal + field name must NOT trigger move.
        let st_read = stage_ok(
            &session,
            r#"/* drop(buf) */ let s = "buf = 1"; println!("{:?} {}", cfg, count + 1); other.buf"#,
            &alloc,
        );
        assert_eq!(st_read.var_uses.len(), 2, "buf only appeared in comment/string/.field");
        assert_eq!(st_read.var_uses[0].name.as_str(), "cfg");
        assert_eq!(st_read.var_uses[0].access, VarAccess::Borrow);
        assert_eq!(st_read.var_uses[1].name.as_str(), "count");
        assert_eq!(st_read.var_uses[1].access, VarAccess::Borrow);
        session.rollback(st_read, &alloc);

        // 2. Explicit `&mut buf` and mutating method `buf.push(1)` infer `BorrowMut`.
        let st_mut_ref = stage_ok(&session, "upload(&mut buf);", &alloc);
        assert_eq!(st_mut_ref.var_uses.len(), 1);
        assert_eq!(st_mut_ref.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_ref, &alloc);

        let st_mut_method = stage_ok(&session, "buf.push(42);", &alloc);
        assert_eq!(st_mut_method.var_uses.len(), 1);
        assert_eq!(st_mut_method.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_method, &alloc);

        // 3. Direct read-only method `buf.len()` infers `Borrow`.
        let st_len = stage_ok(&session, "buf.len()", &alloc);
        assert_eq!(st_len.var_uses.len(), 1);
        assert_eq!(st_len.var_uses[0].access, VarAccess::Borrow);
        session.rollback(st_len, &alloc);

        // 4. Combined read + move (`buf.len()` then `drop(buf)`) joins to `Move`.
        let st_move = stage_ok(&session, "let n = buf.len(); drop(buf); n", &alloc);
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

        let st = stage_ok(&session, "struct Point { x: i32, y: i32 }", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "struct Wrapper { inner: Point }", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "struct Tag(u32);", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);

        let st = stage_ok(&session, "let p = Point { x: 1, y: 2 };", &alloc);
        session.commit_with_slot(st, SlotAddr(0xA001), DropFnAddr(0xF001), None, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "let w: Wrapper = Wrapper { inner: Point { x: 3, y: 4 } };", &alloc);
        session.commit_with_slot(st, SlotAddr(0xA002), DropFnAddr(0xF002), None, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "let t: Tag = Tag(7);", &alloc);
        session.commit_with_slot(st, SlotAddr(0xA003), DropFnAddr(0xF003), None, &alloc).drop_with(&alloc);

        let old_point_hash = session.var("p").unwrap().layout_hash;
        let old_tag_hash = session.var("t").unwrap().layout_hash;

        // Redefine `Point` with a different layout!
        let redef = stage_ok(&session, "struct Point { x: f64, y: f64, z: f64 }", &alloc);
        assert_eq!(redef.stale_var_names.len(), 2);
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "p"));
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "w"));

        // Before commit, old state is still untouched!
        assert_eq!(session.vars().len(), 3);
        match session.state_table().check_slot("p", old_point_hash, &alloc) {
            Ok(_) => {}
            Err(err) => {
                err.free(&alloc);
                panic!("expected check_slot Ok");
            }
        }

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
        let err = match session.state_table().check_slot("t", wrong_hash, &alloc) {
            Ok(_) => panic!("must reject stale hash"),
            Err(err) => err,
        };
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

        let s1 = stage_ok(&session, "struct S { a: u64 }", &alloc);
        session.commit(s1, &alloc).drop_with(&alloc);
        let s2 = stage_ok(&session, "let x: S = S { a: 42 };", &alloc);
        session.commit_with_slot(s2, SlotAddr(0x5555), DropFnAddr(0x6666), None, &alloc).drop_with(&alloc);

        let turn_before = session.turn();
        let items_before = session.items().len();
        let vars_before = session.vars().len();
        let hash_before = session.var("x").unwrap().layout_hash;

        // 1. Broken type redefinition → rollback.
        let bad_redef = stage_ok(&session, "struct S { a: NonExistentType }", &alloc);
        assert_eq!(bad_redef.stale_var_names.len(), 1);
        session.rollback(bad_redef, &alloc);

        // 2. Runtime panic after move → rollback.
        let panic_move = stage_ok(&session, "drop(x); panic!(\"boom\");", &alloc);
        assert_eq!(panic_move.var_uses[0].access, VarAccess::Move);
        session.rollback(panic_move, &alloc);

        // 3. Broken rebinding → rollback.
        let bad_rebind = stage_ok(&session, "let x: i32 = \"not an int\";", &alloc);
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

        let st = stage_ok(&session, "fn double(x: i64) -> i64 { x * 2 }", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "fn double(x: i64) -> i64 { x + x }", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);
        assert_eq!(session.items().len(), 1);
        assert!(session.items()[0].src.as_str().contains("x + x"));

        let st = stage_ok(&session, "impl Foo { fn a(&self) {} }", &alloc);
        session.commit(st, &alloc).drop_with(&alloc);
        let st = stage_ok(&session, "impl Clone for Foo { fn clone(&self) -> Self { *self } }", &alloc);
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
        let expected_help = Snippet::Meta(MetaCommand::Help);
        assert_eq!(s_help, expected_help);
        expected_help.free(&alloc);
        s_help.drop_with(&alloc);

        let s_ed = classify_snippet(":edition 2024", &alloc);
        let expected_ed = Snippet::Meta(MetaCommand::Edition(ReplEdition::Rust2024));
        assert_eq!(s_ed, expected_ed);
        expected_ed.free(&alloc);
        s_ed.drop_with(&alloc);

        let err1 = stage_err(&session, ":edition rust1999", &alloc);
        assert!(matches!(err1, ReplError::UnknownMetaCommand(_)));
        err1.drop_with(&alloc);

        let err2 = stage_err(&session, ":bogus", &alloc);
        assert!(matches!(err2, ReplError::UnknownMetaCommand(_)));
        err2.drop_with(&alloc);

        let ed = stage_ok(&session, ":edition 2024", &alloc);
        session.commit(ed, &alloc).drop_with(&alloc);
        assert_eq!(session.edition(), ReplEdition::Rust2024);

        let bind = stage_ok(&session, "let a: i64 = 1;", &alloc);
        session.commit_with_slot(bind, SlotAddr(0x11), DropFnAddr(0x22), None, &alloc).drop_with(&alloc);
        let reset = stage_ok(&session, ":reset", &alloc);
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
            match decode_eval_response_json(json.as_str(), &alloc) {
                Ok(v) => v,
                Err(err) => panic!("round-trip err EvalResponse: {err}"),
            },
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
            match decode_eval_response_json(ok_json.as_str(), &alloc) {
                Ok(v) => v,
                Err(err) => panic!("round-trip ok: {err}"),
            },
            |r| r.drop_with(&alloc),
        );
        assert_eq!(*ok_back, *ok_resp);

        let bad = r#"{"diagnostics":[],"extra":1,"ok":true,"stderr":"","stdout":"","turn":1,"wall_ms":0}"#;
        match decode_eval_response_json(bad, &alloc) {
            Ok(v) => {
                v.free(&alloc);
                panic!("expected decode_eval_response_json Err");
            }
            Err(_) => {}
        }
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

            let staged = stage_ok(&session, snippet.as_str(), &alloc);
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

#[test]
fn split_snippet_units_and_session_main_helpers() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);

        let u1 = split_snippet_units("let x: i64 = 40 + 2;\nx", &alloc);
        assert_eq!(u1.len(), 2);
        assert_eq!(u1[0].as_str(), "let x: i64 = 40 + 2;");
        assert_eq!(u1[1].as_str(), "x");
        u1.free_elements_with(&alloc);

        let u2 = split_snippet_units(
            "pub struct Pair { pub a: i64 }\nlet p = Pair { a: 7 };\nif p.a > 0 { p.a } else { 0 }",
            &alloc,
        );
        assert_eq!(u2.len(), 3);
        assert_eq!(u2[0].as_str(), "pub struct Pair { pub a: i64 }");
        assert_eq!(u2[1].as_str(), "let p = Pair { a: 7 };");
        assert_eq!(u2[2].as_str(), "if p.a > 0 { p.a } else { 0 }");
        u2.free_elements_with(&alloc);

        let u_meta = split_snippet_units("  :reset  ", &alloc);
        assert_eq!(u_meta.len(), 1);
        assert_eq!(u_meta[0].as_str(), ":reset");
        u_meta.free_elements_with(&alloc);

        let hint_int = infer_rhs_type_hint("40 + 2", &[], &alloc);
        assert_eq!(hint_int.as_str(), "i64");
        hint_int.free(&alloc);

        let hint_float = infer_rhs_type_hint("1.5 * 2.0", &[], &alloc);
        assert_eq!(hint_float.as_str(), "f64");
        hint_float.free(&alloc);

        let main_rs = render_session_main_rs(&[1], &[2, 3], "<<TURN>>", "<<VAL>>", &alloc);
        assert!(main_rs.as_str().contains("mod cell_1;"));
        assert!(main_rs.as_str().contains("mod cell_2;"));
        assert!(main_rs.as_str().contains("mod cell_3;"));
        assert!(main_rs.as_str().contains("cell_1::cell_1(&mut state)"));
        assert!(main_rs.as_str().contains("print!(\"<<TURN>>\")"));
        assert!(main_rs.as_str().contains("print!(\"<<VAL>>{val}\")"));
        main_rs.free(&alloc);

        assert_eq!(
            split_repl_output("old noise<<TURN>>hello\n<<VAL>>84", "<<TURN>>", "<<VAL>>"),
            ("hello\n", Some("84"))
        );
        assert_eq!(
            split_repl_output("<<TURN>>just stdout", "<<TURN>>", "<<VAL>>"),
            ("just stdout", None)
        );
    });
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// Relational pipeline, Datalog fixpoint/SCCs, batched BuildSpec, and .blzrepl persistence tests
// ---------------------------------------------------------------------------

struct RecordingHost<'id> {
    changed: UnmanagedVec<'id, UnmanagedString<'id>>,
    check_calls: u32,
    last_check_certify: Option<bool>,
    last_check_matrix: Option<blaze_api::CfgMatrixMode>,
    build_calls: u32,
    test_calls: u32,
    last_build_packages: UnmanagedVec<'id, UnmanagedString<'id>>,
    last_build_emit: Option<blaze_api::EmitMode>,
    last_build_profile: Option<blaze_api::Profile>,
    last_test_packages: UnmanagedVec<'id, UnmanagedString<'id>>,
    last_test_filter: Option<UnmanagedString<'id>>,
    store_usage_calls: usize,
    last_store_query: Option<crate::StoreUsageQuery>,
    telemetry_calls: usize,
    kpi_calls: usize,
    ab_calls: usize,
    profile_txt: Option<UnmanagedString<'id>>,
    start_txt: Option<UnmanagedString<'id>>,
    kpis_tab: Option<UnmanagedString<'id>>,
    ab_obs: UnmanagedVec<'id, crate::AbPairObs>,
    fail_build: bool,
}

impl<'id> RecordingHost<'id> {
    const fn new() -> Self {
        Self {
            changed: UnmanagedVec::new(),
            check_calls: 0,
            last_check_certify: None,
            last_check_matrix: None,
            build_calls: 0,
            test_calls: 0,
            last_build_packages: UnmanagedVec::new(),
            last_build_emit: None,
            last_build_profile: None,
            last_test_packages: UnmanagedVec::new(),
            last_test_filter: None,
            store_usage_calls: 0,
            last_store_query: None,
            telemetry_calls: 0,
            kpi_calls: 0,
            ab_calls: 0,
            profile_txt: None,
            start_txt: None,
            kpis_tab: None,
            ab_obs: UnmanagedVec::new(),
            fail_build: false,
        }
    }

    fn free<A: core::alloc::Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.changed.free_elements_with(alloc);
        self.last_build_packages.free_elements_with(alloc);
        self.last_test_packages.free_elements_with(alloc);
        self.last_test_filter.drop_with(alloc);
        self.profile_txt.drop_with(alloc);
        self.start_txt.drop_with(alloc);
        self.kpis_tab.drop_with(alloc);
        self.ab_obs.free(alloc);
    }
}

impl<'id, A: core::alloc::Allocator> crate::PipelineHost<'id, A> for RecordingHost<'id> {
    fn changed_files(
        &mut self,
        _git_ref: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, UnmanagedString<'id>> {
        let mut out = UnmanagedVec::with_capacity_in(alloc, self.changed.len());
        for f in self.changed.iter() {
            out.push(alloc, f.clone_in(alloc));
        }
        Ok(out)
    }

    fn execute_check(
        &mut self,
        spec: &blaze_api::CheckSpec<blaze_own::Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> crate::ActionExecution<'id> {
        self.check_calls += 1;
        self.last_check_certify = Some(spec.certify);
        self.last_check_matrix = Some(spec.matrix);
        crate::ActionExecution::ok_in("checked ok", 5, alloc)
    }

    fn execute_build(
        &mut self,
        spec: &blaze_api::BuildSpec<blaze_own::Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> crate::ActionExecution<'id> {
        self.build_calls += 1;
        while let Some(s) = self.last_build_packages.pop() {
            s.free(alloc);
        }
        for p in spec.packages.iter() {
            self.last_build_packages.push(alloc, UnmanagedString::from_str_in(alloc, p.as_str()));
        }
        self.last_build_emit = Some(spec.emit);
        self.last_build_profile = Some(spec.profile);
        if self.fail_build {
            crate::ActionExecution::err_in(1, "build failed", 12, alloc)
        } else {
            crate::ActionExecution::ok_in("built batch ok", 18, alloc)
        }
    }

    fn execute_test(
        &mut self,
        spec: &blaze_api::TestSpec<blaze_own::Alloc<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> crate::ActionExecution<'id> {
        self.test_calls += 1;
        while let Some(s) = self.last_test_packages.pop() {
            s.free(alloc);
        }
        for p in spec.packages.iter() {
            self.last_test_packages.push(alloc, UnmanagedString::from_str_in(alloc, p.as_str()));
        }
        if let Some(old) = self.last_test_filter.take() {
            old.free(alloc);
        }
        self.last_test_filter = spec
            .filter
            .as_ref()
            .map(|f| UnmanagedString::from_str_in(alloc, f.as_str()));
        crate::ActionExecution::ok_in("all dst tests passed", 9, alloc)
    }

    fn store_usage(
        &mut self,
        query: &crate::StoreUsageQuery,
        format: crate::OutputFormat,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<crate::TableValue<'id>, UnmanagedString<'id>> {
        self.store_usage_calls += 1;
        self.last_store_query = Some(*query);

        let cols = ["path", "kind", "bytes", "human", "pct", "records", "reclaimable_bytes"];
        let mut columns = UnmanagedVec::with_capacity_in(alloc, cols.len());
        for c in cols {
            columns.push(alloc, UnmanagedString::from_str_in(alloc, c));
        }

        let seed_rows: &[(&str, &str, i64, &str, i64, i64, i64)] = &[
            ("store/CodeRecord", "CodeRecord", 120_000, "117K", 60, 42, 0),
            ("store/AIR", "AIR", 40_000, "39K", 20, 18, 0),
            ("store/reclaimable", "reclaimable", 20_000, "20K", 10, 5, 20_000),
            ("bin", "dir", 20_000, "20K", 10, 2, 0),
            ("repl", "dir", 0, "0B", 0, 0, 0),
        ];
        let mut rows = UnmanagedVec::with_capacity_in(alloc, seed_rows.len());
        for &(path, kind, bytes, human, pct, records, reclaimable) in seed_rows {
            let mut row = UnmanagedVec::with_capacity_in(alloc, cols.len());
            row.push(alloc, crate::CellValue::Text(UnmanagedString::from_str_in(alloc, path)));
            row.push(alloc, crate::CellValue::Text(UnmanagedString::from_str_in(alloc, kind)));
            row.push(alloc, crate::CellValue::Int(bytes));
            row.push(alloc, crate::CellValue::Text(UnmanagedString::from_str_in(alloc, human)));
            row.push(alloc, crate::CellValue::Int(pct));
            row.push(alloc, crate::CellValue::Int(records));
            row.push(alloc, crate::CellValue::Int(reclaimable));
            rows.push(alloc, row);
        }

        let tty_view = (format == crate::OutputFormat::Tty).then(|| {
            UnmanagedString::from_str_in(
                alloc,
                " 117K ┌── CodeRecord │████████████▒▒▒▒▒▒▒▒│  60%\n 195K └── ~/.blaze   │████████████████████│ 100%",
            )
        });
        Ok(crate::TableValue::with_tty_view(columns, rows, tty_view))
    }

    fn load_run_telemetry(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<crate::RunTelemetry<'id>, UnmanagedString<'id>> {
        self.telemetry_calls += 1;
        Ok(crate::RunTelemetry {
            profile_txt: self.profile_txt.as_ref().map(|s| s.clone_in(alloc)),
            start_txt: self.start_txt.as_ref().map(|s| s.clone_in(alloc)),
            logical_cores: 16,
        })
    }

    fn load_kpi_ledger(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<crate::KpiLedger<'id>, UnmanagedString<'id>> {
        self.kpi_calls += 1;
        Ok(crate::KpiLedger {
            repo_tab: self.kpis_tab.as_ref().map(|s| s.clone_in(alloc)),
            local_tab: None,
        })
    }

    fn run_ab(
        &mut self,
        _req: &crate::AbRequest<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, crate::AbPairObs>, UnmanagedString<'id>> {
        self.ab_calls += 1;
        let mut out = UnmanagedVec::with_capacity_in(alloc, self.ab_obs.len());
        for &o in self.ab_obs.iter() {
            out.push(alloc, o);
        }
        Ok(out)
    }
}

fn sample_workspace<'id, A: core::alloc::Allocator>(
    alloc: &BrandedAlloc<'id, A>,
) -> crate::WorkspaceCatalog<'id> {
    // Dependency DAG:
    //   blaze-anchor  (leaf, lib, blaze-2026.11)
    //     <- blaze-lir       (lib, blaze-2026.11)
    //     <- blaze-macros    (proc-macro, 2024)
    //          <- blaze-app  (bin+lib, 2024, depends ONLY on blaze-macros!)
    //     <- blaze-cli       (bin+lib, 2024, depends on blaze-lir + blaze-macros)
    //   blaze-solo (isolated lib, 2024)
    let mut crates = UnmanagedVec::new();
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-anchor", "crates/blaze-anchor", "blaze-2026.11", false, false, true, &[], alloc),
    );
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-lir", "crates/blaze-lir", "blaze-2026.11", false, false, true, &["blaze-anchor"], alloc),
    );
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-macros", "crates/blaze-macros", "2024", true, false, true, &["blaze-anchor"], alloc),
    );
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-app", "crates/blaze-app", "2024", false, true, true, &["blaze-macros"], alloc),
    );
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-cli", "crates/blaze-cli", "2024", false, true, true, &["blaze-lir", "blaze-macros"], alloc),
    );
    crates.push(
        alloc,
        crate::CrateRecord::new_in("blaze-solo", "crates/blaze-solo", "2024", false, false, true, &[], alloc),
    );
    crate::WorkspaceCatalog::from_crates(crates, alloc)
}

#[test]
fn pipeline_rdeps_where_build_test_dispatches_single_parallel_batch() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        let code = r#"
            crates
              .rdeps("blaze-anchor")
              .where(|c| !c.is_proc_macro)
              .build(.{ emit: Precompiled, profile: Release })
              .test(.{ filter: "dst" })
        "#;
        assert!(crate::is_pipeline_snippet(code, &env, &alloc));

        let outcome = crate::eval_pipeline(
            code,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("pipeline must succeed");

        assert!(outcome.ok);
        // CRITICAL: ONE single parallel batch per action (never N serial calls!).
        assert_eq!(host.build_calls, 1, "must dispatch exactly 1 batched build");
        assert_eq!(host.test_calls, 1, "must dispatch exactly 1 batched test");
        assert_eq!(outcome.actions_dispatched, 2);

        // BuildSpec carried exact EmitMode::Precompiled + Profile::Release + topo-ordered non-proc-macro rdeps.
        assert_eq!(host.last_build_emit, Some(blaze_api::EmitMode::Precompiled));
        assert_eq!(host.last_build_profile, Some(blaze_api::Profile::Release));
        assert_eq!(host.last_build_packages.len(), 3);
        // Deterministic topological order: blaze-lir comes before blaze-cli; blaze-macros excluded!
        let build_names = [
            host.last_build_packages[0].as_str(),
            host.last_build_packages[1].as_str(),
            host.last_build_packages[2].as_str(),
        ];
        assert!(build_names.contains(&"blaze-lir"));
        assert!(build_names.contains(&"blaze-app"));
        assert!(build_names.contains(&"blaze-cli"));
        assert!(!build_names.contains(&"blaze-macros"));
        let pos_lir = build_names.iter().position(|&n| n == "blaze-lir").unwrap();
        let pos_cli = build_names.iter().position(|&n| n == "blaze-cli").unwrap();
        assert!(pos_lir < pos_cli, "topological order must place blaze-lir before blaze-cli");

        // TestSpec carried the exact same selected packages + filter "dst".
        assert_eq!(host.last_test_packages.len(), 3);
        assert_eq!(host.last_test_filter.as_ref().map(|s| s.as_str()), Some("dst"));

        // Non-TTY / MCP output MUST be compact blaze-tab (no ANSI escapes, header once).
        let rendered = outcome.rendered.as_str();
        assert!(rendered.starts_with("[["), "expected blaze-tab table, got:\n{rendered}");
        assert!(!rendered.contains('\x1b'), "non-TTY blaze-tab output must contain zero ANSI codes");
        assert!(rendered.contains("precompiled"), "{rendered}");
        assert!(rendered.contains("dst"), "{rendered}");

        outcome.free(&alloc);

        // Empty-set safety: matching 0 crates must dispatch 0 builds (never silently build workspace!).
        let empty_out = crate::eval_pipeline(
            r#"crates.named("no-such-crate-*").build(.{ emit: Precompiled })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("empty pipeline");
        assert!(empty_out.ok);
        assert_eq!(host.build_calls, 1, "empty CrateSet must NOT trigger a build");
        assert_eq!(empty_out.actions_dispatched, 0);
        assert!(empty_out.rendered.as_str().contains("skipped"), "{}", empty_out.rendered.as_str());
        empty_out.free(&alloc);

        // Fail-fast chaining: if build fails, chained .test(...) must not run.
        host.fail_build = true;
        let fail_out = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Standalone { link: Full }, profile: Release }).test(.{ filter: "dst" })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("fail-fast pipeline");
        assert!(!fail_out.ok);
        assert_eq!(host.build_calls, 2);
        assert_eq!(host.test_calls, 1, "test must be skipped when chained build failed");
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        fail_out.free(&alloc);

        // Leading-dot shorthand: `.Standalone` defaults to `LtoMode::Thin`, while
        // `.Standalone(.{ link: .Full, lto: .Full })` and `LtoMode::Full` select whole-program LTO.
        host.fail_build = false;
        let thin_default = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: .Standalone, profile: .Release })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("standalone default thin lto");
        assert!(thin_default.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        thin_default.free(&alloc);

        let full_explicit = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: .Standalone(.{ link: .Full, lto: .Full }), profile: .Release })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("standalone explicit full lto");
        assert!(full_explicit.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Full,
            })
        );
        full_explicit.free(&alloc);

        let qualified_lto = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Standalone { link: Incremental, lto: LtoMode::Full } })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("qualified LtoMode::Full");
        assert!(qualified_lto.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Incremental,
                lto: blaze_api::LtoMode::Full,
            })
        );
        qualified_lto.free(&alloc);

        // Invalid lto string and invalid qualified LtoMode variant must be refused strictly.
        let bad_lto = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: .Standalone(.{ lto: "turbo" }) })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("invalid lto string must be refused");
        assert!(bad_lto.message.as_str().contains("invalid `lto` mode"), "{}", bad_lto.message.as_str());
        bad_lto.free(&alloc);

        let bad_qual = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Standalone { lto: LtoMode::Incremental } })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("LtoMode::Incremental must be refused");
        assert!(
            bad_qual.message.as_str().contains("LtoMode::Incremental"),
            "{}",
            bad_qual.message.as_str()
        );
        bad_qual.free(&alloc);

        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn datalog_fixpoint_reachable_from_sccs_and_dual_tab_vs_tty_rendering() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        // 1. Conditional transitive reachability via `fixpoint`:
        // Unlike `crates.rdeps("blaze-anchor").where(|c| !c.is_proc_macro)` (which includes `blaze-app`
        // reachable through proc-macro `blaze-macros`), `fixpoint` stops at proc-macro edges!
        let fp = crate::eval_pipeline(
            r#"fixpoint(crates.package("blaze-anchor"), |s| s.direct_rdeps().where(|c| !c.is_proc_macro)).names()"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("fixpoint query");
        let fp_text = fp.rendered.as_str();
        assert!(fp_text.contains("blaze-anchor"), "{fp_text}");
        assert!(fp_text.contains("blaze-lir"), "{fp_text}");
        assert!(fp_text.contains("blaze-cli"), "{fp_text}");
        assert!(!fp_text.contains("blaze-macros"), "proc-macro barrier must block traversal: {fp_text}");
        assert!(!fp_text.contains("blaze-app"), "crate behind proc-macro barrier must NOT be reached: {fp_text}");
        fp.free(&alloc);

        // 2. Arbitrary edge predicate via `reachable_from`: follow deps ONLY into `blaze-2026.11` crates.
        let reach = crate::eval_pipeline(
            r#"reachable_from(crates.package("blaze-cli"), |a, b| a.depends_on(b) && b.edition == "blaze-2026.11").names()"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("reachable_from query");
        let r_text = reach.rendered.as_str();
        assert!(r_text.contains("blaze-cli"), "{r_text}");
        assert!(r_text.contains("blaze-lir"), "{r_text}");
        assert!(r_text.contains("blaze-anchor"), "{r_text}");
        assert!(!r_text.contains("blaze-macros"), "{r_text}");
        reach.free(&alloc);

        // 3. Dual rendering: Tab (non-TTY/MCP) vs aligned human Tty table over exact same rows.
        let tab_out = crate::eval_pipeline(
            r#"crates.named("blaze-*").inspect().sort_by("name").take(2)"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("tab inspect");
        assert!(tab_out.rendered.as_str().starts_with("[["), "{}", tab_out.rendered.as_str());
        assert!(!tab_out.rendered.as_str().contains('\x1b'));
        tab_out.free(&alloc);

        let tty_out = crate::eval_pipeline(
            r#"crates.named("blaze-*").inspect().sort_by("name").take(2)"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
            &alloc,
        )
        .expect("tty inspect");
        assert!(tty_out.rendered.as_str().contains("────"), "expected aligned TTY header rule:\n{}", tty_out.rendered.as_str());
        assert!(tty_out.rendered.as_str().contains("blaze-anchor"), "{}", tty_out.rendered.as_str());
        tty_out.free(&alloc);

        // 4. Iterative Tarjan SCC + cycle detection on a cyclic graph.
        let mut cyc_crates = UnmanagedVec::new();
        cyc_crates.push(&alloc, crate::CrateRecord::new_in("a", "crates/a", "2024", false, false, true, &["b"], &alloc));
        cyc_crates.push(&alloc, crate::CrateRecord::new_in("b", "crates/b", "2024", false, false, true, &["a"], &alloc));
        cyc_crates.push(&alloc, crate::CrateRecord::new_in("c", "crates/c", "2024", false, false, true, &["a"], &alloc));
        let cyc_cat = crate::WorkspaceCatalog::from_crates(cyc_crates, &alloc);

        let cycles = crate::eval_pipeline(
            "crates.cycles()",
            &cyc_cat,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("cycles query");
        let cyc_text = cycles.rendered.as_str();
        assert!(cyc_text.contains("true"), "expected is_cycle=true: {cyc_text}");
        assert!(cyc_text.contains("[a b]"), "expected cycle [a b]: {cyc_text}");
        assert!(!cyc_text.contains(" c"), "acyclic node c must not be in cycles: {cyc_text}");
        cycles.free(&alloc);

        // Strict error refusal on unknown BuildSpec field.
        let bad = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Precompiled, bogus: true })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("unknown BuildSpec field must be refused");
        assert!(bad.message.as_str().contains("bogus"), "{}", bad.message.as_str());
        bad.free(&alloc);

        cyc_cat.free(&alloc);
        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn blzrepl_orthogonal_persistence_round_trip_reloads_bindings_closures_and_skips_ephemeral() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut host = RecordingHost::new();

        // Session A: bind CrateSet, BuildSpec record, AST closure with capture, relocatable
        // compiled closure (CodeId + env_bytes + using_caps), AND a non-persistent EphemeralHandle.
        let snapshot_text = {
            let mut env_a = crate::PipelineEnv::new();
            let r1 = crate::eval_pipeline(
                r#"let core = crates.rdeps("blaze-anchor").where(|c| !c.is_proc_macro)"#,
                &catalog,
                &mut env_a,
                &mut host,
                crate::OutputFormat::Tab,
                &alloc,
            )
            .expect("bind core");
            r1.free(&alloc);

            let r2 = crate::eval_pipeline(
                r#"let spec = .{ emit: Precompiled, profile: Release }"#,
                &catalog,
                &mut env_a,
                &mut host,
                crate::OutputFormat::Tab,
                &alloc,
            )
            .expect("bind spec");
            r2.free(&alloc);

            let r3 = crate::eval_pipeline(
                r#"let want_bins = |c| c.has_bin"#,
                &catalog,
                &mut env_a,
                &mut host,
                crate::OutputFormat::Tab,
                &alloc,
            )
            .expect("bind closure");
            r3.free(&alloc);

            // Attach a relocatable compiled closure (CodeId + env_bytes + base_offset + using_caps).
            let mut comp_params = UnmanagedVec::new();
            comp_params.push(&alloc, UnmanagedString::from_str_in(&alloc, "c"));
            let mut comp_using = UnmanagedVec::new();
            comp_using.push(&alloc, UnmanagedString::from_str_in(&alloc, "fs:ro"));
            let compiled_ref = crate::CompiledClosureRef::new_in(
                [0xAB; 32],
                &[0x10, 0x20, 0x30, 0x40],
                0x80,
                &["fs:ro", "clock"],
                &alloc,
            );
            env_a.set(
                "compiled_fn",
                crate::PipelineValue::Closure(crate::PersistedClosure {
                    params: comp_params,
                    body_src: UnmanagedString::from_str_in(&alloc, "c.has_lib"),
                    captures: UnmanagedVec::new(),
                    using_caps: comp_using,
                    compiled: Some(compiled_ref),
                }),
                &alloc,
            );

            // Bind an explicitly non-persistent runtime handle (must be skipped cleanly!).
            env_a.set(
                "live_job",
                crate::PipelineValue::EphemeralHandle {
                    kind: UnmanagedString::from_str_in(&alloc, "BuildJob"),
                    label: UnmanagedString::from_str_in(&alloc, "pid-9999"),
                },
                &alloc,
            );

            let (snap, stats) = crate::encode_session_snapshot_json(
                &env_a,
                &catalog,
                ReplEdition::Blaze2026_11,
                4,
                &alloc,
            );
            assert_eq!(stats.persisted_bindings, 4);
            assert_eq!(stats.skipped_ephemeral, 1);
            // Drop Session A completely!
            env_a.free(&alloc);
            snap
        };

        // Session B (cold restart!): reload `.blzrepl` snapshot and run follow-up pipeline!
        let mut restored =
            crate::decode_session_snapshot_json(snapshot_text.as_str(), &catalog, &alloc)
                .expect("decode snapshot into fresh session");
        snapshot_text.free(&alloc);

        assert_eq!(restored.edition, ReplEdition::Blaze2026_11);
        assert_eq!(restored.turn, 4);
        assert!(restored.fingerprint_matched);
        assert!(restored.env.get("live_job").is_none(), "ephemeral handle must not be persisted");

        // Verify relocatable compiled closure survived byte-for-byte with its `using_caps`.
        match restored.env.get("compiled_fn") {
            Some(crate::PipelineValue::Closure(cl)) => {
                let comp = cl.compiled.as_ref().expect("compiled closure ref preserved");
                assert_eq!(comp.code_id, [0xAB; 32]);
                assert_eq!(comp.env_bytes.as_slice(), &[0x10, 0x20, 0x30, 0x40]);
                assert_eq!(comp.base_offset, 0x80);
                assert_eq!(comp.using_caps.len(), 2);
                assert_eq!(comp.using_caps[0].as_str(), "fs:ro");
                assert_eq!(comp.using_caps[1].as_str(), "clock");
            }
            _ => panic!("expected restored compiled closure"),
        }

        // Evaluate follow-up expression using reloaded `core`, `want_bins`, and `spec`!
        let follow = crate::eval_pipeline(
            "core.where(want_bins).build(spec)",
            &catalog,
            &mut restored.env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("follow-up evaluation after reload");
        assert!(follow.ok);
        assert_eq!(host.build_calls, 1);
        assert_eq!(host.last_build_emit, Some(blaze_api::EmitMode::Precompiled));
        assert_eq!(host.last_build_profile, Some(blaze_api::Profile::Release));
        assert_eq!(host.last_build_packages.len(), 2); // blaze-app + blaze-cli (both have bins!)
        follow.free(&alloc);

        restored.free(&alloc);
        host.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn session_wire_validates_names_paths_and_round_trips_frames() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        assert!(crate::validate_session_name("dev").is_ok());
        assert!(crate::validate_session_name("wave_3-ci").is_ok());
        assert!(crate::validate_session_name("").is_err());
        assert!(crate::validate_session_name("../escape").is_err());
        assert!(crate::validate_session_name("a/b").is_err());
        assert!(crate::validate_session_name("has space").is_err());

        let ws = crate::workspace_hash_hex("/Volumes/Projects/blaze");
        let snap_rel = crate::session_snapshot_rel(&ws, "dev", &alloc).expect("valid snapshot rel");
        let sock_rel = crate::session_socket_rel(&ws, "dev", &alloc).expect("valid socket rel");
        assert!(snap_rel.as_str().starts_with("repl/"));
        assert!(snap_rel.as_str().ends_with("-dev.blzrepl"));
        assert!(sock_rel.as_str().ends_with("-dev.sock"));
        snap_rel.free(&alloc);
        sock_rel.free(&alloc);
        assert!(crate::session_snapshot_rel(&ws, "../bad", &alloc).is_err());
        assert!(crate::session_socket_rel(b"NOTHEX123456", "dev", &alloc).is_err());

        let req = crate::SessionRequest::Eval {
            code: UnmanagedString::from_str_in(&alloc, "crates.count()"),
            reset: false,
            edition: Some(ReplEdition::Blaze2026_11),
            format: crate::OutputFormat::Tab,
        };
        let encoded = crate::encode_session_request(&req, &alloc).expect("encode req");
        req.free(&alloc);
        let decoded = crate::decode_session_request(encoded.as_bytes(), &alloc).expect("decode req");
        encoded.free(&alloc);
        match decoded {
            crate::SessionRequest::Eval { code, reset, edition, format } => {
                assert_eq!(code.as_str(), "crates.count()");
                assert!(!reset);
                assert_eq!(edition, Some(ReplEdition::Blaze2026_11));
                assert_eq!(format, crate::OutputFormat::Tab);
                code.free(&alloc);
            }
            other => {
                other.free(&alloc);
                panic!("expected Eval");
            }
        }

        // Unknown trailing field must reject cleanly with zero unmanaged memory leak!
        let bad_req = crate::decode_session_request(
            br#"{"op":"eval","code":"crates.count()","bogus":1}"#,
            &alloc,
        )
        .expect_err("unknown field in session request must be refused");
        bad_req.free(&alloc);

        let pong = crate::SessionReply::Pong { turn: 3, bindings: 2, items: 1, idle_secs: 42 };
        let enc_pong = crate::encode_session_reply(&pong, &alloc).expect("encode pong");
        pong.free(&alloc);
        let dec_pong = crate::decode_session_reply(enc_pong.as_bytes(), &alloc).expect("decode pong");
        enc_pong.free(&alloc);
        assert!(matches!(
            dec_pong,
            crate::SessionReply::Pong { turn: 3, bindings: 2, items: 1, idle_secs: 42 }
        ));
        dec_pong.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn pipeline_store_usage_options_filter_sort_and_dual_rendering() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        assert!(crate::is_pipeline_snippet("store.usage()", &env, &alloc));
        assert!(crate::is_pipeline_snippet(
            "store.usage(.{ depth: 2, by: .Kind })",
            &env,
            &alloc
        ));
        assert!(crate::is_pipeline_snippet(
            "let u = store.usage(.{ depth: 2 }).where(|r| r.bytes > 0).sort_by_desc(\"bytes\")",
            &env,
            &alloc
        ));

        // 1. Non-TTY / MCP (`OutputFormat::Tab`) emits pure `blaze-tab` with zero ANSI/box chrome.
        let tab_out = crate::eval_pipeline(
            "store.usage(.{ depth: 2, by: .Kind, top: 16 })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("store.usage tab");
        assert!(tab_out.ok);
        assert_eq!(host.store_usage_calls, 1);
        assert_eq!(
            host.last_store_query,
            Some(crate::StoreUsageQuery { depth: 2, top: 16, by: crate::StoreUsageBy::Kind })
        );
        let tab_s = tab_out.rendered.as_str();
        assert!(!tab_s.contains('\x1b'), "Tab mode must contain zero ANSI: {tab_s}");
        assert!(!tab_s.contains('█'), "Tab mode must not draw TTY bar blocks: {tab_s}");
        assert!(tab_s.contains("path") && tab_s.contains("reclaimable_bytes"), "{tab_s}");
        assert!(tab_s.contains("CodeRecord") && tab_s.contains("120000"), "{tab_s}");
        tab_out.free(&alloc);

        // 2. Interactive TTY (`OutputFormat::Tty`) renders the `dust`-style bar tree view directly.
        let tty_out = crate::eval_pipeline(
            "store.usage()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
            &alloc,
        )
        .expect("store.usage tty");
        assert!(tty_out.ok);
        assert_eq!(host.last_store_query, Some(crate::StoreUsageQuery::default()));
        assert!(tty_out.rendered.as_str().contains("└── ~/.blaze"), "{}", tty_out.rendered.as_str());
        assert!(tty_out.rendered.as_str().contains('█'), "{}", tty_out.rendered.as_str());
        tty_out.free(&alloc);

        // 3. Filtering & sorting via `.where(|r| r.bytes > 0).sort_by_desc("bytes")` works as a
        //    first-class TableValue and drops the raw-tree tty_view so filtered rows render!
        let filtered = crate::eval_pipeline(
            "let u = store.usage(.{ depth: 2 }).where(|r| r.bytes > 0).sort_by_desc(\"bytes\")",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("filtered store.usage");
        assert!(filtered.ok);
        assert_eq!(filtered.bound_name.as_ref().map(|s| s.as_str()), Some("u"));
        let fs = filtered.rendered.as_str();
        assert!(!fs.contains("repl"), "zero-byte row should be filtered out: {fs}");
        let pos_code = fs.find("CodeRecord").expect("CodeRecord present");
        let pos_air = fs.find("AIR").expect("AIR present");
        assert!(pos_code < pos_air, "expected bytes descending order: {fs}");
        filtered.free(&alloc);

        // Bound `u` in TTY renders the filtered table, NOT the unfiltered dust tree.
        let bound_tty = crate::eval_pipeline(
            "u",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
            &alloc,
        )
        .expect("bound u in tty");
        assert!(!bound_tty.rendered.as_str().contains("└── ~/.blaze"));
        assert!(bound_tty.rendered.as_str().contains("CodeRecord"));
        bound_tty.free(&alloc);

        // 4. Strict option validation refuses unknown keys and invalid `by` modes.
        let bad_key = crate::eval_pipeline(
            "store.usage(.{ bogus: 1 })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("unknown option key must fail");
        assert!(bad_key.message.as_str().contains("bogus"));
        bad_key.free(&alloc);

        let bad_by = crate::eval_pipeline(
            "store.usage(.{ by: .Invalid })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("invalid by mode must fail");
        assert!(bad_by.message.as_str().contains("by"));
        bad_by.free(&alloc);

        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn pipeline_check_certify_and_cfg_matrix_options_default_zero_overhead() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        // 1. Default `.check()` leaves `certify == false` and `matrix == Default` (0 ms overhead).
        let def_out = crate::eval_pipeline(
            "crates.check()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("default check");
        assert!(def_out.ok);
        assert_eq!(host.check_calls, 1);
        assert_eq!(host.last_check_certify, Some(false));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::Default));
        def_out.free(&alloc);

        // 2. Opt-in certifying compilation: `crates.check(.{ certify: true })`.
        let cert_out = crate::eval_pipeline(
            "crates.check(.{ certify: true })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("certify check");
        assert!(cert_out.ok);
        assert_eq!(host.last_check_certify, Some(true));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::Default));
        cert_out.free(&alloc);

        // 3. Opt-in cfg matrix mode: `crates.check(.{ matrix: .AllCfgs })`.
        let matrix_out = crate::eval_pipeline(
            "crates.check(.{ matrix: .AllCfgs })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("all_cfgs matrix check");
        assert!(matrix_out.ok);
        assert_eq!(host.last_check_certify, Some(false));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::AllCfgs));
        matrix_out.free(&alloc);

        // 4. Combined with path-qualified enum: `crates.check(.{ certify: true, matrix: CfgMatrixMode::AllCfgs })`.
        let both_out = crate::eval_pipeline(
            "crates.check(.{ certify: true, matrix: CfgMatrixMode::AllCfgs })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("combined certify + matrix check");
        assert!(both_out.ok);
        assert_eq!(host.last_check_certify, Some(true));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::AllCfgs));
        both_out.free(&alloc);

        // 5. Invalid `matrix` variant and non-boolean `certify` are strictly refused.
        let bad_matrix = crate::eval_pipeline(
            "crates.check(.{ matrix: .Bogus })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("invalid matrix variant must fail");
        assert!(bad_matrix.message.as_str().contains("matrix"));
        bad_matrix.free(&alloc);

        let bad_certify = crate::eval_pipeline(
            "crates.check(.{ certify: \"yes\" })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("non-bool certify must fail");
        assert!(bad_certify.message.as_str().contains("certify"));
        bad_certify.free(&alloc);

        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn pipeline_runs_last_bottlenecks_filter_sort_and_explain() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();
        host.profile_txt = Some(UnmanagedString::from_str_in(
            &alloc,
            "phases       process start to runtime start 1000000 · runtime start to main 2000000 · open_store 15000000 · in main 950000000 (ns)\n\
             phase used   front: user 180ms sys 20ms\n\
             phase used   lto: user 720ms sys 30ms\n\
             build phases mode=aot front=120ms walk=90ms (verify=35ms) lto=600ms assemble=45ms link=80ms io=25ms (compiled=120 cached=40 edge_hits=30 unkeyed=0 stubs=0)\n\
             lto phases   bfs=15ms pgo=5ms inline=180ms prep=20ms emit=380ms (lir_hit=90/100 emit_hit=80/100 lto_thin_cache_hits=80 lto_thin_recompiled=20 hot_opt=0 mid_opt=10 cold_fast=240 direct_isel=50/100 lir_dedup=12)\n\
             link phases  assemble=45ms eh_room=2ms order=5ms fold=8ms reloc=15ms fixups=3ms eh=2ms write=25ms uuid=1ms sign=14ms io=5ms\n",
        ));

        assert!(crate::is_pipeline_snippet("runs.last().bottlenecks()", &env, &alloc));
        assert!(crate::is_pipeline_snippet(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\")",
            &env,
            &alloc
        ));

        // 1. `runs.last().bottlenecks()` ranks Lever #1 (`lto`) at row 0 and flags `cold_fast_leak`.
        let bn = crate::eval_pipeline(
            "runs.last().bottlenecks()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("runs.last().bottlenecks()");
        assert!(bn.ok);
        assert_eq!(host.telemetry_calls, 1);
        let s = bn.rendered.as_str();
        for col in [
            "phase",
            "wall_ms",
            "cpu_ms",
            "avg_cores",
            "effective_p_par",
            "wasted_core_ms",
            "floor_ms",
            "floor_ratio",
            "cold_fast_leak",
            "max_recoverable_ms",
        ] {
            assert!(s.contains(col), "missing bottleneck column `{col}` in: {s}");
        }
        // Lever #1 (`lto`, wall=600ms) must appear before `front` (120ms) and `link` (80ms).
        let pos_lto = s.find("lto").expect("lto present");
        let pos_front = s.find("front").expect("front present");
        let pos_link = s.find("link").expect("link present");
        assert!(pos_lto < pos_front && pos_lto < pos_link, "expected lto as Lever #1: {s}");
        assert!(s.contains("true"), "expected cold_fast_leak=true when hot_opt=0 & cold_fast=240: {s}");
        bn.free(&alloc);

        // 2. Direct query-planned filter + sort on `runs.last()`.
        let filtered = crate::eval_pipeline(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\")",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("filtered runs.last()");
        assert!(filtered.ok);
        let fs = filtered.rendered.as_str();
        assert!(fs.contains("lto"), "lto has floor_ratio > 10: {fs}");
        assert!(fs.contains("io"), "io has floor_ratio = 25/0.5 = 50 > 10: {fs}");
        filtered.free(&alloc);

        // 3. `.explain()` renders Logical vs Optimized plan for the pipeline.
        let exp = crate::eval_pipeline(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\").project([\"phase\", \"max_recoverable_ms\"]).take(2).explain()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("runs.last() explain");
        assert!(exp.ok);
        let es = exp.rendered.as_str();
        assert!(es.contains("== Logical Plan =="), "{es}");
        assert!(es.contains("== Optimized Plan (bstd::frame) =="), "{es}");
        assert!(es.contains("projected_cols=2"), "{es}");
        assert!(es.contains("[pushed down]"), "{es}");
        exp.free(&alloc);

        // 4. `runs.spans()` exposes granular sub-phases (`lto.emit`, `link.write`).
        let spans = crate::eval_pipeline(
            "runs.spans()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("runs.spans()");
        assert!(spans.ok);
        assert!(spans.rendered.as_str().contains("lto.emit"), "{}", spans.rendered.as_str());
        assert!(spans.rendered.as_str().contains("link.write"), "{}", spans.rendered.as_str());
        spans.free(&alloc);

        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn pipeline_runs_kpis_bocpd_changepoints_and_ab_bayes_factor() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let catalog = sample_workspace(&alloc);
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        // 6 stable baseline observations (~2000ms) followed by a sharp +65% regression (~3300ms)
        // in the exact same confounder stratum (`cold:c16:idle`).
        host.kpis_tab = Some(UnmanagedString::from_str_in(
            &alloc,
            "[[revision_id crate cold_ms warm_ms inc_ms rss_mb binary_bytes fsyncs inlines parallelism brier_score cores cpu_load_milli warm_vs_cold thermal ts_epoch_s];\n\
              [r01 blaze_cli 2000.0 180.0 42.0 1800.0 48000000 96 590000 11.2 0.08 16 140 cold nominal 1796790001]\n\
              [r02 blaze_cli 2010.0 182.0 43.0 1805.0 48000000 96 590500 11.1 0.08 16 145 cold nominal 1796790002]\n\
              [r03 blaze_cli 1995.0 179.0 41.0 1798.0 48000000 96 590200 11.3 0.08 16 135 cold nominal 1796790003]\n\
              [r04 blaze_cli 2005.0 181.0 42.0 1802.0 48000000 96 590400 11.2 0.08 16 150 cold nominal 1796790004]\n\
              [r05 blaze_cli 1998.0 180.0 42.0 1800.0 48000000 96 590100 11.2 0.08 16 142 cold nominal 1796790005]\n\
              [r06 blaze_cli 2002.0 181.0 42.0 1801.0 48000000 96 590300 11.2 0.08 16 138 cold nominal 1796790006]\n\
              [r07 blaze_cli 3300.0 181.0 42.0 1850.0 48200000 96 595000 10.5 0.08 16 140 cold nominal 1796790007]\n\
              [r08 blaze_cli 3320.0 182.0 43.0 1855.0 48200000 96 595100 10.4 0.08 16 145 cold nominal 1796790008]\n\
              [r09 blaze_cli 3290.0 180.0 41.0 1848.0 48200000 96 595200 10.6 0.08 16 141 cold nominal 1796790009]\n\
              [r01 hello_world 21000.0 140.0 135.0 110.0 3479552 17 1432 5.6 0.03 16 120 warm nominal 1796790001]]\n",
        ));

        // 1. `runs.kpis("blaze-cli").changepoints()` normalizes `-` to `_`, filters out hello_world,
        //    and detects the BOCPD changepoint at r07 with non-confounded Pearl stratification!
        let cp = crate::eval_pipeline(
            "runs.kpis(\"blaze-cli\").changepoints().where(|r| r.alert == true)",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("runs.kpis changepoints");
        assert!(cp.ok);
        assert_eq!(host.kpi_calls, 1);
        let cps = cp.rendered.as_str();
        assert!(cps.contains("r07"), "expected BOCPD changepoint alert at r07: {cps}");
        assert!(!cps.contains("hello_world"), "crate filter must exclude hello_world: {cps}");
        assert!(cps.contains("cold:c16:idle"), "expected Pearl back-door stratum: {cps}");
        assert!(cps.contains("false"), "expected unconfounded shift (confounded=false): {cps}");
        cp.free(&alloc);

        // 2. `runs.ab(.{ a: "main", b: "HEAD", cmd: "...", pairs: 6 })` computes exact BF10 & verdict.
        for (i, (a, b)) in [
            (100.0, 82.0),
            (102.0, 81.0),
            (99.0, 80.0),
            (101.0, 83.0),
            (100.5, 81.5),
            (99.5, 80.5),
        ]
        .into_iter()
        .enumerate()
        {
            host.ab_obs.push(
                &alloc,
                crate::AbPairObs {
                    pair_index: i,
                    order_ab: i % 2 == 0,
                    a_wall_ms: a,
                    b_wall_ms: b,
                },
            );
        }

        let ab = crate::eval_pipeline(
            "runs.ab(.{ a: \"main\", b: \"HEAD\", cmd: \"blaze check -p blaze-repl\", pairs: 6 })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect("runs.ab");
        assert!(ab.ok);
        assert_eq!(host.ab_calls, 1);
        let abs = ab.rendered.as_str();
        assert!(abs.contains("CausalSpeedup"), "expected CausalSpeedup with large BF10: {abs}");
        assert!(abs.contains("bayes_factor_10"), "{abs}");
        assert!(abs.contains("hodges_lehmann_ms"), "{abs}");
        ab.free(&alloc);

        // 3. Unknown option key on `runs.ab(...)` is strictly refused.
        let bad_ab = crate::eval_pipeline(
            "runs.ab(.{ a: \"main\", b: \"HEAD\", cmd: \"true\", bogus: 1 })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
            &alloc,
        )
        .expect_err("unknown ab option must fail");
        assert!(bad_ab.message.as_str().contains("bogus"));
        bad_ab.free(&alloc);

        host.free(&alloc);
        env.free(&alloc);
        catalog.free(&alloc);
    });
    counting.assert_empty();
}
