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
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, replace_linear};

use crate::{
    DropFnAddr, EvalDiagnostic, EvalResponse, EvictReason, ItemKind, MetaCommand, RenderOpts,
    ReplDefKey, ReplEdition, ReplError, ReplSession, ReplStateTable, SlotAddr, Snippet,
    StagedCell, StateError, VarAccess, classify_snippet, compute_type_layout_hash,
    decode_eval_response_json, encode_eval_response_json, infer_rhs_type_hint,
    needs_continuation, render_session_main_rs, split_repl_output, split_snippet_units,
};

#[track_caller]
fn some<T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}: expected Some"),
    }
}

#[track_caller]
fn ok<T, E: core::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[track_caller]
fn require_err<E>(result: Result<(), E>, context: &str) -> E {
    match result {
        Err(error) => error,
        Ok(()) => panic!("{context}: expected an error"),
    }
}

fn unexpected(#[blaze::consumes] message: CompactString, context: &str) -> ! using alloc: Alloc<'_> {
    let message = LinearGuard::new(message, |s| s.drop_with(alloc));
    panic!("{context}: {}", message.as_str());
}

fn stage_ok(
    session: &ReplSession,
    snippet: &str,
) -> StagedCell using alloc: Alloc<'_> {
    match session.stage(snippet, RenderOpts::default()) {
        Ok(staged) => staged,
        Err(err) => {
            err.free();
            panic!("expected stage Ok for `{snippet}`");
        }
    }
}

fn stage_err(
    session: &ReplSession,
    snippet: &str,
) -> ReplError using alloc: Alloc<'_> {
    match session.stage(snippet, RenderOpts::default()) {
        Ok(staged) => {
            staged.free();
            panic!("expected stage Err for `{snippet}`");
        }
        Err(err) => err,
    }
}

#[test]
fn zero_stored_allocator_hardware_floor_layouts() {
    assert_eq!(size_of::<ReplDefKey>(), 24);
    assert_eq!(size_of::<ReplStateTable>(), 16);
    assert_eq!(size_of::<Option<ReplStateTable>>(), 16);
    assert_eq!(size_of::<ReplSession>(), 64);
}

#[test]
fn sorting_keeps_owned_strings_with_equal_keys() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut rows = CompactVec::new();
        for text in ["bb", "z", "aaa", "aa", "aaa", "x"] {
            rows.push(CompactString::from_str(text));
        }
        crate::pipeline_data::sort_linear_by(rows.as_mut_slice(), |a, b| {
            let (a, b) = (a.as_str(), b.as_str());
            b.len().cmp(&a.len()).then(a.cmp(b))
        });
        let expected = ["aaa", "aaa", "aa", "bb", "x", "z"];
        assert_eq!(rows.len(), expected.len());
        for (row, text) in rows.iter().zip(expected) {
            assert_eq!(row.as_str(), text);
        }
        rows.drop_with_alloc_elems(alloc);
    }
    counting.assert_empty();
}

#[test]
fn multi_turn_variable_survival_and_zero_reexecution() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        // Turn 1: define a non-Serialize handle type `CodeDb`.
        let st1 = stage_ok(&session, "pub struct CodeDb { pub epochs: u64 }");
        assert!(
            matches!(st1.snippet, Snippet::Item { ref key, .. } if key.kind == ItemKind::Struct)
        );
        let defs_after_t1 = LinearGuard::new(
            CompactString::from_str(some(st1.rendered.as_ref(), "rendered cell").defs_rs.as_str()),
            |s| s.drop_with(alloc),
        );
        let out1 = session.commit(st1);
        assert_eq!(out1.turn, 1);
        assert!(out1.evicted_slots.is_empty());
        out1.drop_with(alloc);

        // Turn 2: bind a live `CodeDb` handle in RAM (simulated runtime ptr/drop_fn).
        let st2 = stage_ok(&session, "let mut db: CodeDb = CodeDb { epochs: 1 };");
        let cell2 = some(st2.rendered.as_ref(), "rendered cell");
        assert_eq!(cell2.defs_rs.as_str(), defs_after_t1.as_str());
        assert!(cell2.cell_rs.as_str().contains("state.store(\"db\""));
        assert!(cell2.cargo_toml.as_str().contains("edition = \"blaze-2026.11\""));

        let out2 =
            session.commit_with_slot(st2, SlotAddr(0x1000), DropFnAddr(0xD001), None);
        assert_eq!(out2.turn, 2);
        assert_eq!(out2.bound_var.as_ref().map(|s| s.as_str()), Some("db"));
        assert_eq!(session.vars().len(), 1);
        assert_eq!(session.state_table().len(), 1);
        out2.drop_with(alloc);

        // Turn 3: read `db` in a side-effecting expression (must borrow `&CodeDb`).
        let st3 = stage_ok(&session, "db.epochs + 10");
        assert_eq!(st3.var_uses.len(), 1);
        assert_eq!(st3.var_uses[0].name.as_str(), "db");
        assert_eq!(st3.var_uses[0].access, VarAccess::Borrow);
        assert!(
            some(st3.rendered.as_ref(), "rendered borrow cell")
                .cell_rs
                .as_str()
                .contains("let db: &CodeDb = state.borrow::<CodeDb>(\"db\"")
        );
        let out3 = session.commit(st3);
        assert_eq!(out3.turn, 3);
        assert!(out3.evicted_slots.is_empty());
        out3.drop_with(alloc);

        // Turn 4: mutate `db` in place (`&mut CodeDb`) — turn 3's expression is NOT re-emitted!
        let st4 = stage_ok(&session, "db.epochs += 1;");
        assert_eq!(st4.var_uses.len(), 1);
        assert_eq!(st4.var_uses[0].access, VarAccess::BorrowMut);
        let cell4 = some(st4.rendered.as_ref(), "rendered cell");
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
        let out4 = session.commit(st4);
        assert_eq!(out4.turn, 4);
        out4.drop_with(alloc);

        let slot = some(session.state_table().get("db"), "db still live");
        assert_eq!(slot.ptr, SlotAddr(0x1000));
        assert_eq!(slot.drop_fn, DropFnAddr(0xD001));
    }
    counting.assert_empty();
}

#[test]
fn infer_borrow_borrow_mut_and_move_precisely() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        let s1 = stage_ok(&session, "let cfg: Config = Config::new();");
        session.commit_with_slot(s1, SlotAddr(0x10), DropFnAddr(0xA1), None).drop_with(alloc);

        let s2 = stage_ok(&session, "let mut buf: GpuBuf = GpuBuf::alloc(64);");
        session.commit_with_slot(s2, SlotAddr(0x20), DropFnAddr(0xA2), None).drop_with(alloc);

        let s3 = stage_ok(&session, "let mut count: i64 = 0;");
        session.commit_with_slot(s3, SlotAddr(0x30), DropFnAddr(0x0), None).drop_with(alloc);

        // 1. Macro formatting + comment + string literal + field name must NOT trigger move.
        let st_read = stage_ok(
            &session,
            r#"/* drop(buf) */ let s = "buf = 1"; println!("{:?} {}", cfg, count + 1); other.buf"#,
        );
        assert_eq!(st_read.var_uses.len(), 2, "buf only appeared in comment/string/.field");
        assert_eq!(st_read.var_uses[0].name.as_str(), "cfg");
        assert_eq!(st_read.var_uses[0].access, VarAccess::Borrow);
        assert_eq!(st_read.var_uses[1].name.as_str(), "count");
        assert_eq!(st_read.var_uses[1].access, VarAccess::Borrow);
        session.rollback(st_read);

        // 2. Explicit `&mut buf` and mutating method `buf.push(1)` infer `BorrowMut`.
        let st_mut_ref = stage_ok(&session, "upload(&mut buf);");
        assert_eq!(st_mut_ref.var_uses.len(), 1);
        assert_eq!(st_mut_ref.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_ref);

        let st_mut_method = stage_ok(&session, "buf.push(42);");
        assert_eq!(st_mut_method.var_uses.len(), 1);
        assert_eq!(st_mut_method.var_uses[0].access, VarAccess::BorrowMut);
        session.rollback(st_mut_method);

        // 3. Direct read-only method `buf.len()` infers `Borrow`.
        let st_len = stage_ok(&session, "buf.len()");
        assert_eq!(st_len.var_uses.len(), 1);
        assert_eq!(st_len.var_uses[0].access, VarAccess::Borrow);
        session.rollback(st_len);

        for (raw, access) in [
            ("buf |> consume", VarAccess::Move),
            ("let y = buf |> f(_, 2);", VarAccess::Move),
            ("buf.match { _ => 1 } |> g", VarAccess::Borrow),
            ("&buf |> inspect", VarAccess::Borrow),
            ("&mut buf |> update", VarAccess::BorrowMut),
        ] {
            let staged = stage_ok(&session, raw);
            assert_eq!(staged.var_uses.len(), 1, "{raw}");
            assert_eq!(staged.var_uses.first().map(|u| u.access), Some(access));
            session.rollback(staged);
        }

        // 4. Combined read + move (`buf.len()` then `drop(buf)`) joins to `Move`.
        let st_move = stage_ok(&session, "let n = buf.len(); drop(buf); n");
        assert_eq!(st_move.var_uses.len(), 1);
        assert_eq!(st_move.var_uses[0].name.as_str(), "buf");
        assert_eq!(st_move.var_uses[0].access, VarAccess::Move);
        assert!(
            some(st_move.rendered.as_ref(), "rendered move cell")
                .cell_rs
                .as_str()
                .contains("let buf: GpuBuf = state.take::<GpuBuf>(\"buf\"")
        );

        let out = session.commit(st_move);
        assert_eq!(out.moved_vars.len(), 1);
        assert_eq!(out.moved_vars[0].as_str(), "buf");
        assert_eq!(out.evicted_slots.len(), 1);
        assert_eq!(out.evicted_slots[0].reason, EvictReason::Moved);
        assert_eq!(out.evicted_slots[0].ptr, SlotAddr(0x20));
        out.drop_with(alloc);

        assert!(session.var("buf").is_none());
        assert!(session.state_table().get("buf").is_none());
        assert!(session.var("cfg").is_some());
        assert!(session.var("count").is_some());
    }
    counting.assert_empty();
}

#[test]
fn mixed_slot_access_takes_moves_before_splitting_borrows() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::new(ReplEdition::Rust2024);
        for src in [
            "let mut a: Vec<usize> = Vec::new();",
            "let b: Vec<usize> = Vec::new();",
            "let c: Vec<usize> = Vec::new();",
        ] {
            let staged = stage_ok(&session, src);
            session.commit(staged).free();
        }
        let staged = stage_ok(&session, "a.push(b.len()); drop(c);");
        assert_eq!(staged.var_uses.len(), 3);
        assert_eq!(staged.var_uses[0].access, VarAccess::BorrowMut);
        assert_eq!(staged.var_uses[1].access, VarAccess::Borrow);
        assert_eq!(staged.var_uses[2].access, VarAccess::Move);
        let cell = some(staged.rendered.as_ref(), "rendered cell").cell_rs.as_str();
        let take = some(cell.find("state.take::<"), "move c");
        let split = some(cell.find("state.split_mut("), "split a and b");
        assert!(take < split);
        assert!(cell.contains(".into_mut::<"));
        assert!(cell.contains(".into_ref::<"));
        session.rollback(staged);
        session.free();
    }
    counting.assert_empty();
}

#[test]
fn struct_redefinition_evicts_direct_and_transitive_stale_vars() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        let st = stage_ok(&session, "struct Point { x: i32, y: i32 }");
        session.commit(st).drop_with(alloc);
        let st = stage_ok(&session, "struct Wrapper { inner: Point }");
        session.commit(st).drop_with(alloc);
        let st = stage_ok(&session, "struct Tag(u32);");
        session.commit(st).drop_with(alloc);

        let st = stage_ok(&session, "let p = Point { x: 1, y: 2 };");
        session.commit_with_slot(st, SlotAddr(0xA001), DropFnAddr(0xF001), None).drop_with(alloc);
        let st = stage_ok(&session, "let w: Wrapper = Wrapper { inner: Point { x: 3, y: 4 } };");
        session.commit_with_slot(st, SlotAddr(0xA002), DropFnAddr(0xF002), None).drop_with(alloc);
        let st = stage_ok(&session, "let t: Tag = Tag(7);");
        session.commit_with_slot(st, SlotAddr(0xA003), DropFnAddr(0xF003), None).drop_with(alloc);

        let old_point_hash = some(session.var("p"), "p").layout_hash;
        let old_tag_hash = some(session.var("t"), "t").layout_hash;

        // Redefine `Point` with a different layout!
        let redef = stage_ok(&session, "struct Point { x: f64, y: f64, z: f64 }");
        let redef = LinearGuard::new(redef, |cell| cell.drop_with(alloc));
        assert_eq!(redef.stale_var_names.len(), 2);
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "p"));
        assert!(redef.stale_var_names.iter().any(|n| n.as_str() == "w"));

        // Before commit, old state is still untouched!
        assert_eq!(session.vars().len(), 3);
        match session.state_table().check_slot("p", old_point_hash) {
            Ok(_) => {}
            Err(err) => {
                err.free();
                panic!("expected check_slot Ok");
            }
        }

        let out = session.commit(LinearGuard::dismiss(redef));
        let out = LinearGuard::new(out, |out| out.drop_with(alloc));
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
        assert!(session.var("p").is_none());
        assert!(session.var("w").is_none());
        assert_eq!(session.vars().len(), 1);
        assert_eq!(session.vars()[0].name.as_str(), "t");
        assert_eq!(session.vars()[0].layout_hash, old_tag_hash);

        let wrong_hash = [0xFFu8; 32];
        let err = match session.state_table().check_slot("t", wrong_hash) {
            Ok(_) => panic!("must reject stale hash"),
            Err(err) => err,
        };
        let layout_mismatch = matches!(err, StateError::LayoutMismatch { .. });
        err.drop_with(alloc);
        assert!(layout_mismatch);
    }
    counting.assert_empty();
}

#[test]
fn compile_error_and_panic_rollback_leaves_session_untouched() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        let s1 = stage_ok(&session, "struct S { a: u64 }");
        session.commit(s1).drop_with(alloc);
        let s2 = stage_ok(&session, "let x: S = S { a: 42 };");
        session.commit_with_slot(s2, SlotAddr(0x5555), DropFnAddr(0x6666), None).drop_with(alloc);

        let turn_before = session.turn();
        let items_before = session.items().len();
        let vars_before = session.vars().len();
        let hash_before = some(session.var("x"), "x").layout_hash;

        // 1. Broken type redefinition → rollback.
        let bad_redef = stage_ok(&session, "struct S { a: NonExistentType }");
        assert_eq!(bad_redef.stale_var_names.len(), 1);
        session.rollback(bad_redef);

        // 2. Runtime panic after move → rollback.
        let panic_move = stage_ok(&session, "drop(x); panic!(\"boom\");");
        assert_eq!(panic_move.var_uses[0].access, VarAccess::Move);
        session.rollback(panic_move);

        // 3. Broken rebinding → rollback.
        let bad_rebind = stage_ok(&session, "let x: i32 = \"not an int\";");
        session.rollback(bad_rebind);

        assert_eq!(session.turn(), turn_before);
        assert_eq!(session.items().len(), items_before);
        assert_eq!(session.vars().len(), vars_before);
        assert_eq!(some(session.var("x"), "x after rollback").layout_hash, hash_before);
        let slot = some(session.state_table().get("x"), "x survived rollback");
        assert_eq!(slot.ptr, SlotAddr(0x5555));
        assert_eq!(slot.drop_fn, DropFnAddr(0x6666));
    }
    counting.assert_empty();
}

#[test]
fn item_redefinition_replaces_same_key_and_preserves_distinct_impls() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        let st = stage_ok(&session, "fn double(x: i64) -> i64 { x * 2 }");
        session.commit(st).drop_with(alloc);
        let st = stage_ok(&session, "fn double(x: i64) -> i64 { x + x }");
        session.commit(st).drop_with(alloc);
        assert_eq!(session.items().len(), 1);
        assert!(session.items()[0].src.as_str().contains("x + x"));

        let st = stage_ok(&session, "impl Foo { fn a(&self) {} }");
        session.commit(st).drop_with(alloc);
        let st = stage_ok(&session, "impl Clone for Foo { fn clone(&self) -> Self { *self } }");
        session.commit(st).drop_with(alloc);
        assert_eq!(session.items().len(), 3);
    }
    counting.assert_empty();
}

#[test]
fn meta_commands_and_unknown_refusal() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
        });

        let s_help = classify_snippet(":help");
        let expected_help = Snippet::Meta(MetaCommand::Help);
        assert_eq!(s_help, expected_help);
        expected_help.free();
        s_help.drop_with(alloc);

        let s_ed = classify_snippet(":edition 2024");
        let expected_ed = Snippet::Meta(MetaCommand::Edition(ReplEdition::Rust2024));
        assert_eq!(s_ed, expected_ed);
        expected_ed.free();
        s_ed.drop_with(alloc);

        let err1 = stage_err(&session, ":edition rust1999");
        assert!(matches!(err1, ReplError::UnknownMetaCommand(_)));
        err1.drop_with(alloc);

        let err2 = stage_err(&session, ":bogus");
        assert!(matches!(err2, ReplError::UnknownMetaCommand(_)));
        err2.drop_with(alloc);

        let ed = stage_ok(&session, ":edition 2024");
        session.commit(ed).drop_with(alloc);
        assert_eq!(session.edition(), ReplEdition::Rust2024);

        let bind = stage_ok(&session, "let a: i64 = 1;");
        let cell = some(bind.rendered.as_ref(), "binding cell");
        assert!(cell.cargo_toml.as_str().contains("edition = \"2024\""));
        session.commit_with_slot(bind, SlotAddr(0x11), DropFnAddr(0x22), None).drop_with(alloc);
        let reset = stage_ok(&session, ":reset");
        let out = session.commit(reset);
        assert_eq!(out.turn, 0);
        assert_eq!(out.evicted_slots.len(), 1);
        assert_eq!(out.evicted_slots[0].reason, EvictReason::SessionReset);
        out.drop_with(alloc);
        assert!(session.vars().is_empty());
        assert!(session.state_table().is_empty());
    }
    counting.assert_empty();
}

#[test]
fn eval_response_json_round_trip_and_strict_refusal() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut diags = CompactVec::new();
        diags.push(EvalDiagnostic {
            severity: DiagnosticSeverity::Error,
            code: Some(CompactString::from_str("E0425")),
            message: CompactString::from_str("cannot find value `z` in this scope"),
            file: Some(CompactString::from_str("src/cell.rs")),
            line: Some(12),
            column: Some(9),
        });

        let err_resp = LinearGuard::new(
            EvalResponse {
                ok: false,
                turn: 4,
                value: None,
                stdout: CompactString::new(),
                stderr: CompactString::from_str("error[E0425]\n"),
                diagnostics: diags,
                wall_ms: 17,
            },
            |r| r.drop_with(alloc),
        );
        let json = LinearGuard::new(encode_eval_response_json(&err_resp), |s| {
            s.drop_with(alloc)
        });
        let back = LinearGuard::new(
            match decode_eval_response_json(json.as_str()) {
                Ok(v) => v,
                Err(err) => panic!("round-trip err EvalResponse: {err}"),
            },
            |r| r.drop_with(alloc),
        );
        assert_eq!(*back, *err_resp);

        let ok_resp = LinearGuard::new(
            EvalResponse::ok(
                5,
                Some(CompactString::from_str("42")),
                CompactString::from_str("hello\n"),
                CompactString::new(),
                3,
            ),
            |r| r.drop_with(alloc),
        );
        let ok_json = LinearGuard::new(encode_eval_response_json(&ok_resp), |s| {
            s.drop_with(alloc)
        });
        assert_eq!(
            ok_json.as_str(),
            r#"{"diagnostics":[],"ok":true,"stderr":"","stdout":"hello\n","turn":5,"value":"42","wall_ms":3}"#
        );
        let ok_back = LinearGuard::new(
            match decode_eval_response_json(ok_json.as_str()) {
                Ok(v) => v,
                Err(err) => panic!("round-trip ok: {err}"),
            },
            |r| r.drop_with(alloc),
        );
        assert_eq!(*ok_back, *ok_resp);

        // Reject extra fields both inside the response and after building the nested reply.
        let mut bad = CompactString::from_str(json.as_str().strip_suffix('}').expect("response ends with an object"));
        bad.push_str(r#","extra":1}"#);
        require_err(
            decode_eval_response_json(bad.as_str())
                .map(|response| response.drop_with(alloc)),
            "unknown response field must be refused",
        );
        bad.free();

        let mut frame = CompactString::from_str(r#"{"kind":"eval","response":"#);
        frame.push_str(json.as_str());
        let before_close = frame.len();
        frame.push('}');
        crate::decode_session_reply(frame.as_bytes())
            .unwrap_or_else(|err| unexpected(err, "valid nested reply"))
            .free();
        frame.truncate(before_close);
        frame.push_str(r#","extra":1}"#);
        require_err(
            crate::decode_session_reply(frame.as_bytes())
                .map(|reply| reply.free()),
            "unknown outer field must tear down the nested reply",
        ).free();
        frame.free();
    }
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
        let bound = ok(u64::try_from(upper), "bound fits u64");
        ok(usize::try_from(self.next() % bound), "index fits usize")
    }
}

#[test]
fn property_multi_turn_session_invariants_across_500_random_ops() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut rng = Rng64(0xB1A2_E5E5_5104_2026);
        let mut session = LinearGuard::new(ReplSession::new(ReplEdition::Blaze2026_11), |s| {
            s.drop_with(alloc)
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
            let mut snippet = CompactString::new();
            match op {
                0 => snippet.push_str(struct_defs[rng.range(struct_defs.len())]),
                1 => {
                    let vn = var_names[rng.range(var_names.len())];
                    let ty = types[rng.range(types.len())];
                    snippet.push_str("let mut ");
                    snippet.push_str(vn);
                    snippet.push_str(": ");
                    snippet.push_str(ty);
                    snippet.push_str(" = Default::default();");
                }
                2 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str("println!(\"{:?}\", ");
                    snippet.push_str(vn);
                    snippet.push_str(")");
                }
                3 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str(vn);
                    snippet.push_str(".set_val(1);");
                }
                4 => {
                    let vn = var_names[rng.range(var_names.len())];
                    snippet.push_str("drop(");
                    snippet.push_str(vn);
                    snippet.push_str(");");
                }
                5 => snippet.push_str("1 + 2"),
                _ => snippet.push_str(":reset"),
            };

            let staged = stage_ok(&session, snippet.as_str());
            snippet.free();

            let simulate_failure = op != 6 && rng.range(4) == 0;
            if simulate_failure {
                session.rollback(staged);
                assert_eq!(session.turn(), prev_turn, "step {step}: rollback mutated turn");
                assert_eq!(session.items().len(), prev_items_len, "step {step}: rollback mutated items");
                assert_eq!(session.vars().len(), prev_vars_len, "step {step}: rollback mutated vars");
                assert_eq!(
                    session.state_table().len(),
                    prev_table_len,
                    "step {step}: rollback mutated state_table"
                );
            } else {
                next_ptr = next_ptr.strict_add(0x10);
                let out = session.commit_with_slot(
                    staged,
                    SlotAddr(next_ptr),
                    DropFnAddr(next_ptr | 1),
                    None,
                );
                out.drop_with(alloc);
            }

            assert_eq!(
                session.vars().len(),
                session.state_table().len(),
                "step {step}: vars/state_table length drift"
            );
            for var in session.vars() {
                let slot = some(
                    session.state_table().get(var.name.as_str()),
                    "every var must have a matching state slot",
                );
                assert_eq!(slot.layout_hash, var.layout_hash, "step {step}: slot/var hash drift");
                assert_eq!(slot.ty_text.as_str(), var.ty_text.as_str());
                let expected_hash =
                    compute_type_layout_hash(var.ty_text.as_str(), session.items());
                assert_eq!(
                    var.layout_hash,
                    expected_hash,
                    "step {step}: stale live variable `{}` survived type redefinition",
                    var.name.as_str()
                );
            }
        }
    }
    counting.assert_empty();
}

#[test]
fn comptime_functions_wait_for_bodies_and_invalidate_dependent_slots_on_commit() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::default();
        for raw in [
            "comptime fn", "pub comptime fn Id(T: type)", "comptime fn Id(T: type) ->",
            "pub(crate) comptime /* header */ fn Id(T: type) -> type // body follows",
            "comptime fn Id(T: type) -> type {", "b'x", r"'\n", "'", "'!", "'7",
        ] {
            let err = stage_err(&session, raw);
            assert!(matches!(&err, ReplError::Incomplete), "{raw}");
            err.free();
        }
        assert!(!needs_continuation("fn view<'a>(x: &'a str) {}"));
        assert!(!needs_continuation("let c = '!';"));
        let units = split_snippet_units(
            "pub comptime fn Id(T: type) -> type { T }\nx |> f.match { _ => 0 }",
        );
        assert_eq!(units.len(), 2);
        let item = stage_ok(&session, some(units.first(), "definition").as_str());
        assert!(matches!(&item.snippet, Snippet::Item { key, .. }
            if key.kind == ItemKind::Fn && key.name.as_str() == "Id"));
        session.commit(item).free();
        units.drop_with_alloc_elems(alloc);
        let binding = stage_ok(&session, "let x: Id(u8) = 1;");
        session.commit(binding).free();
        let revised = "comptime fn Id(T: type) -> type { u32 }";
        let item = stage_ok(&session, revised);
        assert_eq!(item.stale_var_names.len(), 1);
        session.rollback(item);
        assert_eq!(session.turn(), 2);
        assert!(session.var("x").is_some());
        let item = stage_ok(&session, revised);
        session.commit(item).free();
        assert_eq!(session.items().len(), 1);
        assert!(session.var("x").is_none());
        session.free();
    }
    counting.assert_empty();
}

#[test]
fn pipe_and_postfix_match_continuation_uses_tokens() {
    for src in [
        "x|>", "x |> // target", "let y = x |> /* next */", "x |> f |>",
        "x.match", "x. /* arms */ match", "x.match {", "x.match { _ => { 1 }",
        "x |> match", "x |> f.match { Some(v) => v,",
    ] {
        assert!(needs_continuation(src), "{src}");
    }
    for src in [
        "x |> f", "x\n  |> f\n  |> g", "x.match { _ => 0 }", "x.r#match()",
        "x // |>", "x /* .match { */", r#""|>""#, r##"r#"x.match {"#"##,
        "|x| > 0", "|x| x > 0", "x | > f", "x |/**/> f", ":help",
    ] {
        assert!(!needs_continuation(src), "{src}");
    }
    let mut tokens = crate::syntax::TokenIter::new("x|>f(_, 2)").map(|tok| tok.text);
    assert_eq!(tokens.nth(1), Some("|>"));
    assert_eq!(tokens.nth(2), Some("_"));
}

#[test]
fn split_snippet_units_and_session_main_helpers() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {

        let u1 = split_snippet_units("let x: i64 = 40 + 2;\nx");
        assert_eq!(u1.len(), 2);
        assert_eq!(u1[0].as_str(), "let x: i64 = 40 + 2;");
        assert_eq!(u1[1].as_str(), "x");
        u1.drop_with_alloc_elems(alloc);

        let u2 = split_snippet_units(
            "pub struct Pair { pub a: i64 }\nlet p = Pair { a: 7 };\nif p.a > 0 { p.a } else { 0 }",
        );
        assert_eq!(u2.len(), 3);
        assert_eq!(u2[0].as_str(), "pub struct Pair { pub a: i64 }");
        assert_eq!(u2[1].as_str(), "let p = Pair { a: 7 };");
        assert_eq!(u2[2].as_str(), "if p.a > 0 { p.a } else { 0 }");
        u2.drop_with_alloc_elems(alloc);

        let u_meta = split_snippet_units("  :reset  ");
        assert_eq!(u_meta.len(), 1);
        assert_eq!(u_meta[0].as_str(), ":reset");
        u_meta.drop_with_alloc_elems(alloc);

        let session = ReplSession::default();
        for raw in ["x |>", "x.match", "let y = x.match {"] {
            let error = stage_err(&session, raw);
            assert!(matches!(&error, ReplError::Incomplete));
            error.free();
        }
        for raw in [
            "x |> f", "x |> f(_, 2)", "x |> f |> g", "x\n  |> f\n  |> g",
            "x.match { _ => 1 }", "x |> f.match { Some(v) => v, None => 0 }",
            "(x |> f).match { Some(v) => v, None => 0 }", "x.match { a => a } |> g",
            "x |> match { _ => 1 }", "x |> f // done",
        ] {
            let units = split_snippet_units(raw);
            assert_eq!(units.len(), 1, "{raw}");
            units.drop_with_alloc_elems(alloc);
            let staged = stage_ok(&session, raw);
            assert!(matches!(&staged.snippet, Snippet::Expr { src } if src.as_str() == raw));
            let cell = some(staged.rendered.as_ref(), "expression cell");
            assert!(cell.cargo_toml.as_str().contains("edition = \"blaze-2026.11\""));
            assert!(cell.cargo_toml.as_str().contains("default = [\"blaze_entry\"]"));
            assert!(cell.main_rs.as_str().contains("fn main(cx: &Cx, out: Out, host: Host)"));
            assert!(cell.main_rs.as_str().contains("extern crate alloc;"));
            assert!(cell.state_rt_rs.as_str().contains("::alloc::boxed::Box::new(value)"));
            let body = some(cell.cell_rs.as_str().split_once("let __val = { "), "value").1;
            assert!(body.strip_prefix(raw).is_some_and(|s| s.starts_with("\n    };")));
            assert!(body.contains("Option::Some(::alloc::fmt::format(::core::format_args!(\"{:?}\", &__val)))"));
            session.rollback(staged);
        }
        for (raw, expected) in [
            ("let y = x |> f;", "x |> f"),
            ("let y = x.match { a => a } |> g;", "x.match { a => a } |> g"),
            ("let y = (x |> f).match { _ => 1 };", "(x |> f).match { _ => 1 }"),
        ] {
            let staged = stage_ok(&session, raw);
            assert!(matches!(&staged.snippet, Snippet::Binding { name, rhs, .. }
                if name.as_str() == "y" && rhs.as_str() == expected));
            let cell = some(staged.rendered.as_ref(), "binding cell");
            assert!(cell.cell_rs.as_str().contains("state.store(\"y\""));
            session.rollback(staged);
        }
        session.free();

        let hint_int = infer_rhs_type_hint("40 + 2", &[]);
        assert_eq!(hint_int.as_str(), "i64");
        hint_int.free();

        let hint_float = infer_rhs_type_hint("1.5 * 2.0", &[]);
        assert_eq!(hint_float.as_str(), "f64");
        hint_float.free();

        for (rhs, expected) in [
            ("1.25f32", "f32"),
            ("0xff32", "i64"),
            ("1e-2", "f64"),
            ("1.", "f64"),
            ("1u32 << 2u8", "u32"),
            ("1 << 2u8", "i64"),
            ("b\".\"", "_"),
            ("br\"a\"", "_"),
            ("Some(1).match { _ => 0 }", "_"),
            ("Thing::new() |> f", "_"),
            ("Thing(x |> f)", "Thing"),
        ] {
            let hint = infer_rhs_type_hint(rhs, &[]);
            assert_eq!(hint.as_str(), expected);
            hint.free();
        }

        let units = split_snippet_units("#[cfg(test)] fn f() {} let x=π; x==東京");
        assert_eq!(units.len(), 3);
        assert_eq!(units[1].as_str(), "let x=π;");
        assert_eq!(units[2].as_str(), "x==東京");
        units.drop_with_alloc_elems(alloc);

        let main_rs = render_session_main_rs(&[1], &[2, 3], "<<TURN>>", "<<VAL>>");
        assert!(main_rs.as_str().contains("mod cell_1;"));
        assert!(main_rs.as_str().contains("mod cell_2;"));
        assert!(main_rs.as_str().contains("mod cell_3;"));
        assert!(main_rs.as_str().contains("cell_1::cell_1(&mut state)"));
        assert!(main_rs.as_str().contains("emit(\"<<TURN>>\")?"));
        // Keep the driver splice point for draining state and appending its final marker.
        let body = some(main_rs.as_str().strip_suffix("}\n"), "run body");
        let (_, tail) = some(body.rsplit_once("    match res {\n"), "driver splice");
        assert!(tail.contains("emit(\"<<VAL>>\")?;\n            emit(&val)?;"));
        assert!(tail.ends_with("    use ::core::concat as print;\n    return ..\n"));
        assert!(tail.contains("Bound::Excluded(text) => emit(text)?"));
        assert!(!main_rs.as_str().contains("macro_rules!"));
        main_rs.free();

        assert_eq!(
            split_repl_output("old noise<<TURN>>hello\n<<VAL>>84", "<<TURN>>", "<<VAL>>"),
            ("hello\n", Some("84"))
        );
        assert_eq!(
            split_repl_output("<<TURN>>just stdout", "<<TURN>>", "<<VAL>>"),
            ("just stdout", None)
        );
    }
    counting.assert_empty();
}

#[test]
fn user_prelude_names_do_not_shadow_generated_cell_results() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::new(ReplEdition::Rust2024);
        for src in ["struct Option;", "struct String;", "struct Some;", "struct None;"] {
            let item = stage_ok(&session, src);
            let rendered = some(item.rendered.as_ref(), "rendered cell");
            assert!(rendered.cell_rs.as_str().contains("    ::core::option::Option::None\n"));
            session.commit(item).drop_with(alloc);
        }
        let expr = stage_ok(&session, "42");
        let rendered = some(expr.rendered.as_ref(), "rendered cell");
        assert!(rendered.defs_rs.as_str().contains("struct Option;"));
        assert!(rendered.defs_rs.as_str().contains("struct String;"));
        assert!(rendered.cargo_toml.as_str().contains("edition = \"2024\""));
        assert!(!rendered.cargo_toml.as_str().contains("default = [\"blaze_entry\"]"));
        let cell = rendered.cell_rs.as_str();
        assert!(cell.contains("-> ::core::option::Option<::alloc::string::String>"));
        assert!(cell.contains("::core::option::Option::Some(::alloc::fmt::format(::core::format_args!("));
        let main = render_session_main_rs(&[], &[5], "TURN", "VALUE");
        assert!(main.as_str().contains("core::option::Option<::alloc::string::String> = ::core::option::Option::None"));
        main.free();
        session.rollback(expr);
        session.free();
    }
    counting.assert_empty();
}

#[test]
fn staged_definitions_reserve_cell_module_names_for_both_harnesses() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::new(ReplEdition::Rust2024);
        let first = stage_ok(&session, "struct cell;");
        session.commit(first).drop_with(alloc);
        let second = stage_ok(&session, "struct cell_1;");
        let rendered = some(second.rendered.as_ref(), "rendered cell");
        let defs = rendered.defs_rs.as_str();
        assert!(defs.contains("struct cell;"));
        assert!(defs.contains("struct cell_1;"));
        let main = render_session_main_rs(&[1], &[2], "TURN", "VALUE");
        for source in [rendered.main_rs.as_str(), main.as_str()] {
            assert!(source.contains("::core::include!(\"defs.rs\");\n    const _: () = {"));
            assert!(source.contains("impl crate::Runner {"));
        }
        main.free();
        session.rollback(second);
        session.free();
    }
    counting.assert_empty();
}

#[test]
fn private_definitions_are_ancestors_of_isolated_replayed_and_active_cells() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::new(ReplEdition::Rust2024);
        let definition = stage_ok(&session, "struct Point { x: u32 }");
        session.commit(definition).drop_with(alloc);
        let binding = stage_ok(&session, "let p: Point = Point { x: 1 };");
        let rendered = some(binding.rendered.as_ref(), "rendered cell");
        assert!(rendered.defs_rs.as_str().contains("struct Point { x: u32 }"));
        assert!(rendered.cell_rs.as_str().contains("use crate::defs::*;"));
        let mount = "#[path = \"\"]\nmod defs {\n    ::core::include!(\"defs.rs\");\n    const _: () = {";
        assert!(rendered.main_rs.as_str().contains(mount));
        assert!(rendered.main_rs.as_str().contains("#[path = \"cell.rs\"] mod cell;"));
        session.commit(binding).drop_with(alloc);
        let read = stage_ok(&session, "p.x");
        assert!(some(read.rendered.as_ref(), "read cell").cell_rs.as_str().contains("p.x"));
        let main = render_session_main_rs(&[2], &[3], "TURN", "VALUE");
        assert!(main.as_str().contains(mount));
        assert!(main.as_str().contains("#[path = \"cell_2.rs\"] mod cell_2;"));
        assert!(main.as_str().contains("#[path = \"cell_3.rs\"] mod cell_3;"));
        main.free();
        session.rollback(read);
        session.free();
    }
    counting.assert_empty();
}

// ---------------------------------------------------------------------------
// Relational pipeline, Datalog fixpoint/SCCs, batched BuildSpec, and .blzrepl persistence tests
// ---------------------------------------------------------------------------

#[blaze::linear]
struct RecordingHost {
    changed: CompactVec<CompactString>,
    check_calls: u32,
    last_check_certify: Option<bool>,
    last_check_matrix: Option<blaze_api::CfgMatrixMode>,
    build_calls: u32,
    test_calls: u32,
    last_build_packages: CompactVec<CompactString>,
    last_build_emit: Option<blaze_api::EmitMode>,
    last_build_profile: Option<blaze_api::Profile>,
    last_test_packages: CompactVec<CompactString>,
    last_test_filter: Option<CompactString>,
    store_usage_calls: usize,
    last_store_query: Option<crate::StoreUsageQuery>,
    telemetry_calls: usize,
    kpi_calls: usize,
    ab_calls: usize,
    profile_txt: Option<CompactString>,
    start_txt: Option<CompactString>,
    kpis_tab: Option<CompactString>,
    ab_obs: CompactVec<crate::AbPairObs>,
    fail_build: bool,
}

impl RecordingHost {
    const fn new() -> Self {
        Self {
            changed: CompactVec::new(),
            check_calls: 0,
            last_check_certify: None,
            last_check_matrix: None,
            build_calls: 0,
            test_calls: 0,
            last_build_packages: CompactVec::new(),
            last_build_emit: None,
            last_build_profile: None,
            last_test_packages: CompactVec::new(),
            last_test_filter: None,
            store_usage_calls: 0,
            last_store_query: None,
            telemetry_calls: 0,
            kpi_calls: 0,
            ab_calls: 0,
            profile_txt: None,
            start_txt: None,
            kpis_tab: None,
            ab_obs: CompactVec::new(),
            fail_build: false,
        }
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.changed.drop_with_alloc_elems(alloc);
        self.last_build_packages.drop_with_alloc_elems(alloc);
        self.last_test_packages.drop_with_alloc_elems(alloc);
        self.last_test_filter.drop_with(alloc);
        self.profile_txt.drop_with(alloc);
        self.start_txt.drop_with(alloc);
        self.kpis_tab.drop_with(alloc);
        self.ab_obs.free();
    }
}

impl crate::PipelineHost for RecordingHost {
    fn changed_files(
        &mut self,
        _git_ref: Option<&str>,
    ) -> Result<CompactVec<CompactString>, CompactString> using alloc: Alloc<'_> {
        let mut out = CompactVec::with_capacity(self.changed.len());
        for f in self.changed.iter() {
            out.push(CompactString::from_str(f.as_str()));
        }
        Ok(out)
    }

    fn execute_check(
        &mut self,
        spec: &blaze_api::CheckSpec<blaze_own::Alloc<'_>>,
    ) -> crate::ActionExecution using alloc: Alloc<'_> {
        self.check_calls = self.check_calls.strict_add(1);
        self.last_check_certify = Some(spec.certify);
        self.last_check_matrix = Some(spec.matrix);
        crate::ActionExecution::ok_in("checked ok", 5)
    }

    fn execute_build(
        &mut self,
        spec: &blaze_api::BuildSpec<blaze_own::Alloc<'_>>,
    ) -> crate::ActionExecution using alloc: Alloc<'_> {
        self.build_calls = self.build_calls.strict_add(1);
        while let Some(s) = self.last_build_packages.pop() {
            s.free();
        }
        for p in spec.packages.iter() {
            self.last_build_packages.push(CompactString::from_str(p.as_str()));
        }
        self.last_build_emit = Some(spec.emit);
        self.last_build_profile = Some(spec.profile);
        if self.fail_build {
            crate::ActionExecution::err_in(73, "build failed", 12)
        } else {
            crate::ActionExecution::ok_in("built batch ok", 18)
        }
    }

    fn execute_test(
        &mut self,
        spec: &blaze_api::TestSpec<blaze_own::Alloc<'_>>,
    ) -> crate::ActionExecution using alloc: Alloc<'_> {
        self.test_calls = self.test_calls.strict_add(1);
        while let Some(s) = self.last_test_packages.pop() {
            s.free();
        }
        for p in spec.packages.iter() {
            self.last_test_packages.push(CompactString::from_str(p.as_str()));
        }
        let filter = spec
            .filter
            .as_ref()
            .map(|f| CompactString::from_str(f.as_str()));
        replace_linear(&mut self.last_test_filter, filter).drop_with(alloc);
        crate::ActionExecution::ok_in("all dst tests passed", 9)
    }

    fn store_usage(
        &mut self,
        query: &crate::StoreUsageQuery,
        format: crate::OutputFormat,
    ) -> Result<crate::TableValue, CompactString> using alloc: Alloc<'_> {
        self.store_usage_calls = self.store_usage_calls.strict_add(1);
        self.last_store_query = Some(*query);

        let cols = ["path", "kind", "bytes", "human", "pct", "records", "reclaimable_bytes"];
        let mut columns = CompactVec::with_capacity(cols.len());
        for c in cols {
            columns.push(CompactString::from_str(c));
        }

        let seed_rows: &[(&str, &str, i64, &str, i64, i64, i64)] = &[
            ("store/CodeRecord", "CodeRecord", 120_000, "117K", 60, 42, 0),
            ("store/AIR", "AIR", 40_000, "39K", 20, 18, 0),
            ("store/reclaimable", "reclaimable", 20_000, "20K", 10, 5, 20_000),
            ("bin", "dir", 20_000, "20K", 10, 2, 0),
            ("repl", "dir", 0, "0B", 0, 0, 0),
        ];
        let mut rows = CompactVec::with_capacity(seed_rows.len());
        for &(path, kind, bytes, human, pct, records, reclaimable) in seed_rows {
            let mut row = CompactVec::with_capacity(cols.len());
            row.push(crate::CellValue::Text(CompactString::from_str(path)));
            row.push(crate::CellValue::Text(CompactString::from_str(kind)));
            row.push(crate::CellValue::Int(bytes));
            row.push(crate::CellValue::Text(CompactString::from_str(human)));
            row.push(crate::CellValue::Int(pct));
            row.push(crate::CellValue::Int(records));
            row.push(crate::CellValue::Int(reclaimable));
            rows.push(row);
        }

        let tty_view = (format == crate::OutputFormat::Tty).then(|| {
            CompactString::from_str(
                " 117K ┌── CodeRecord │████████████▒▒▒▒▒▒▒▒│  60%\n 195K └── ~/.blaze   │████████████████████│ 100%",
            )
        });
        Ok(crate::TableValue::with_tty_view(columns, rows, tty_view))
    }

    fn load_run_telemetry(
        &mut self,
    ) -> Result<crate::RunTelemetry, CompactString> using alloc: Alloc<'_> {
        self.telemetry_calls = self.telemetry_calls.strict_add(1);
        Ok(crate::RunTelemetry {
            profile_txt: self.profile_txt.as_ref().map(|s| CompactString::from_str(s.as_str())),
            start_txt: self.start_txt.as_ref().map(|s| CompactString::from_str(s.as_str())),
            logical_cores: 16,
        })
    }

    fn load_kpi_ledger(
        &mut self,
    ) -> Result<crate::KpiLedger, CompactString> using alloc: Alloc<'_> {
        self.kpi_calls = self.kpi_calls.strict_add(1);
        Ok(crate::KpiLedger {
            repo_tab: self.kpis_tab.as_ref().map(|s| CompactString::from_str(s.as_str())),
            local_tab: None,
        })
    }

    fn run_ab(
        &mut self,
        _req: &crate::AbRequest,
    ) -> Result<CompactVec<crate::AbPairObs>, CompactString> using alloc: Alloc<'_> {
        self.ab_calls = self.ab_calls.strict_add(1);
        let mut out = CompactVec::with_capacity(self.ab_obs.len());
        for &o in self.ab_obs.iter() {
            out.push(o);
        }
        Ok(out)
    }
}

fn sample_workspace() -> crate::WorkspaceCatalog using alloc: Alloc<'_> {
    // Dependency DAG:
    //   blaze-anchor  (leaf, lib, blaze-2026.11)
    //     <- blaze-lir       (lib, blaze-2026.11)
    //     <- blaze-macros    (proc-macro, 2024)
    //          <- blaze-app  (bin+lib, 2024, depends ONLY on blaze-macros!)
    //     <- blaze-cli       (bin+lib, 2024, depends on blaze-lir + blaze-macros)
    //   blaze-solo (isolated lib, 2024)
    let mut crates = CompactVec::new();
    crates.push(
        crate::CrateRecord::new_in("blaze-anchor", "crates/blaze-anchor", "blaze-2026.11", false, false, true, &[]),
    );
    crates.push(
        crate::CrateRecord::new_in("blaze-lir", "crates/blaze-lir", "blaze-2026.11", false, false, true, &["blaze-anchor"]),
    );
    crates.push(
        crate::CrateRecord::new_in("blaze-macros", "crates/blaze-macros", "2024", true, false, true, &["blaze-anchor"]),
    );
    crates.push(
        crate::CrateRecord::new_in("blaze-app", "crates/blaze-app", "2024", false, true, true, &["blaze-macros"]),
    );
    crates.push(
        crate::CrateRecord::new_in("blaze-cli", "crates/blaze-cli", "2024", false, true, true, &["blaze-lir", "blaze-macros"]),
    );
    crates.push(
        crate::CrateRecord::new_in("blaze-solo", "crates/blaze-solo", "2024", false, false, true, &[]),
    );
    crate::WorkspaceCatalog::from_crates(crates)
}

#[test]
fn pipeline_rdeps_where_build_test_dispatches_single_parallel_batch() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        let code = r#"
            crates
              .rdeps("blaze-anchor")
              .where(|c| !c.is_proc_macro)
              .build(.{ emit: Precompiled, profile: Release })
              .test(.{ filter: "dst" })
        "#;
        assert!(crate::is_pipeline_snippet(code, &env));

        let outcome = crate::eval_pipeline(
            code,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "pipeline must succeed"));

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
        let pos_lir = some(build_names.iter().position(|&n| n == "blaze-lir"), "blaze-lir");
        let pos_cli = some(build_names.iter().position(|&n| n == "blaze-cli"), "blaze-cli");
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
        let report = ok(
            blaze_tab::read(rendered.as_bytes(), blaze_tab::Limits::SHIPPED, alloc),
            "batch report must be Tab",
        );
        for row in some(report.as_list(), "report rows") {
            assert_eq!(row.get("exit_code").and_then(|v| v.as_i64()), Some(0));
        }

        outcome.free();

        // Empty-set safety: matching 0 crates must dispatch 0 builds (never silently build workspace!).
        let empty_out = crate::eval_pipeline(
            r#"crates.named("no-such-crate-*").build(.{ emit: Precompiled })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "empty pipeline"));
        assert!(empty_out.ok);
        assert_eq!(host.build_calls, 1, "empty CrateSet must NOT trigger a build");
        assert_eq!(empty_out.actions_dispatched, 0);
        assert!(empty_out.rendered.as_str().contains("skipped"), "{}", empty_out.rendered.as_str());
        let skipped = ok(
            blaze_tab::read(empty_out.rendered.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, alloc),
            "skipped report must be Tab",
        );
        let skipped_row = some(skipped.at(0), "skipped row");
        assert!(some(skipped_row.get("exit_code"), "skipped exit code").is_null());
        empty_out.free();

        // Fail-fast chaining: if build fails, chained .test(...) must not run.
        host.fail_build = true;
        let fail_out = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Standalone { link: Full }, profile: Release }).test(.{ filter: "dst" })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "fail-fast pipeline"));
        assert!(!fail_out.ok);
        let failed = ok(
            blaze_tab::read(fail_out.rendered.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, alloc),
            "failure report must be Tab",
        );
        let failed_row = some(failed.at(0), "failure row");
        assert_eq!(some(failed_row.get("exit_code"), "failure exit code").as_i64(), Some(73));
        assert_eq!(host.build_calls, 2);
        assert_eq!(host.test_calls, 1, "test must be skipped when chained build failed");
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        fail_out.free();

        // Leading-dot shorthand: `.Standalone` defaults to `LtoMode::Thin`, while
        // `.Standalone(.{ link: .Full, lto: .Full })` and `LtoMode::Full` select whole-program LTO.
        host.fail_build = false;
        let thin_default = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: .Standalone, profile: .Release })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "standalone default thin lto"));
        assert!(thin_default.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Thin,
            })
        );
        thin_default.free();

        let full_explicit = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: .Standalone(.{ link: .Full, lto: .Full }), profile: .Release })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "standalone explicit full lto"));
        assert!(full_explicit.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Full,
                lto: blaze_api::LtoMode::Full,
            })
        );
        full_explicit.free();

        let qualified_lto = crate::eval_pipeline(
            r#"crates.package("blaze-anchor").build(.{ emit: Standalone { link: Incremental, lto: LtoMode::Full } })"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "qualified LtoMode::Full"));
        assert!(qualified_lto.ok);
        assert_eq!(
            host.last_build_emit,
            Some(blaze_api::EmitMode::Standalone {
                link: blaze_api::LinkMode::Incremental,
                lto: blaze_api::LtoMode::Full,
            })
        );
        qualified_lto.free();

        // Invalid lto string and invalid qualified LtoMode variant must be refused strictly.
        let bad_lto = require_err(
            crate::eval_pipeline(
                r#"crates.package("blaze-anchor").build(.{ emit: .Standalone(.{ lto: "turbo" }) })"#,
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "invalid lto string must be refused",
        );
        assert!(bad_lto.message.as_str().contains("invalid `lto` mode"), "{}", bad_lto.message.as_str());
        bad_lto.free();

        let bad_qual = require_err(
            crate::eval_pipeline(
                r#"crates.package("blaze-anchor").build(.{ emit: Standalone { lto: LtoMode::Incremental } })"#,
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "LtoMode::Incremental must be refused",
        );
        assert!(
            bad_qual.message.as_str().contains("LtoMode::Incremental"),
            "{}",
            bad_qual.message.as_str()
        );
        bad_qual.free();

        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn datalog_fixpoint_reachable_from_sccs_and_dual_tab_vs_tty_rendering() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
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
        )
        .unwrap_or_else(|err| unexpected(err.message, "fixpoint query"));
        let fp_text = fp.rendered.as_str();
        assert!(fp_text.contains("blaze-anchor"), "{fp_text}");
        assert!(fp_text.contains("blaze-lir"), "{fp_text}");
        assert!(fp_text.contains("blaze-cli"), "{fp_text}");
        assert!(!fp_text.contains("blaze-macros"), "proc-macro barrier must block traversal: {fp_text}");
        assert!(!fp_text.contains("blaze-app"), "crate behind proc-macro barrier must NOT be reached: {fp_text}");
        fp.free();

        // 2. Arbitrary edge predicate via `reachable_from`: follow deps ONLY into `blaze-2026.11` crates.
        let reach = crate::eval_pipeline(
            r#"reachable_from(crates.package("blaze-cli"), |a, b| a.depends_on(b) && b.edition == "blaze-2026.11").names()"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "reachable_from query"));
        let r_text = reach.rendered.as_str();
        assert!(r_text.contains("blaze-cli"), "{r_text}");
        assert!(r_text.contains("blaze-lir"), "{r_text}");
        assert!(r_text.contains("blaze-anchor"), "{r_text}");
        assert!(!r_text.contains("blaze-macros"), "{r_text}");
        reach.free();

        // 3. Dual rendering: Tab (non-TTY/MCP) vs aligned human Tty table over exact same rows.
        let tab_out = crate::eval_pipeline(
            r#"crates.named("blaze-*").inspect().sort_by("name").take(2)"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "tab inspect"));
        assert!(tab_out.rendered.as_str().starts_with("[["), "{}", tab_out.rendered.as_str());
        assert!(!tab_out.rendered.as_str().contains('\x1b'));
        tab_out.free();

        let tty_out = crate::eval_pipeline(
            r#"crates.named("blaze-*").inspect().sort_by("name").take(2)"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
        )
        .unwrap_or_else(|err| unexpected(err.message, "tty inspect"));
        assert!(tty_out.rendered.as_str().contains("────"), "expected aligned TTY header rule:\n{}", tty_out.rendered.as_str());
        assert!(tty_out.rendered.as_str().contains("blaze-anchor"), "{}", tty_out.rendered.as_str());
        tty_out.free();

        // 4. Iterative Tarjan SCC + cycle detection on a cyclic graph.
        let mut cyc_crates = CompactVec::new();
        cyc_crates.push(crate::CrateRecord::new_in("a", "crates/a", "2024", false, false, true, &["b"]));
        cyc_crates.push(crate::CrateRecord::new_in("b", "crates/b", "2024", false, false, true, &["a"]));
        cyc_crates.push(crate::CrateRecord::new_in("c", "crates/c", "2024", false, false, true, &["a"]));
        let cyc_cat = crate::WorkspaceCatalog::from_crates(cyc_crates);

        let cycles = crate::eval_pipeline(
            "crates.cycles()",
            &cyc_cat,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "cycles query"));
        let cyc_text = cycles.rendered.as_str();
        assert!(cyc_text.contains("true"), "expected is_cycle=true: {cyc_text}");
        assert!(cyc_text.contains("[a b]"), "expected cycle [a b]: {cyc_text}");
        assert!(!cyc_text.contains(" c"), "acyclic node c must not be in cycles: {cyc_text}");
        cycles.free();

        // Strict error refusal on unknown BuildSpec field.
        let bad = require_err(
            crate::eval_pipeline(
                r#"crates.package("blaze-anchor").build(.{ emit: Precompiled, bogus: true })"#,
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "unknown BuildSpec field must be refused",
        );
        assert!(bad.message.as_str().contains("bogus"), "{}", bad.message.as_str());
        bad.free();

        cyc_cat.free();
        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn blzrepl_orthogonal_persistence_round_trip_reloads_bindings_closures_and_skips_ephemeral() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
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
            )
            .unwrap_or_else(|err| unexpected(err.message, "bind core"));
            r1.free();

            let r2 = crate::eval_pipeline(
                r#"let spec = .{ emit: Precompiled, profile: Release }"#,
                &catalog,
                &mut env_a,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .unwrap_or_else(|err| unexpected(err.message, "bind spec"));
            r2.free();

            let r3 = crate::eval_pipeline(
                r#"let want_bins = |c| c.has_bin"#,
                &catalog,
                &mut env_a,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .unwrap_or_else(|err| unexpected(err.message, "bind closure"));
            r3.free();

            // Attach a relocatable compiled closure (CodeId + env_bytes + base_offset + using_caps).
            let mut comp_params = CompactVec::new();
            comp_params.push(CompactString::from_str("c"));
            let mut comp_using = CompactVec::new();
            comp_using.push(CompactString::from_str("fs:ro"));
            let compiled_ref = crate::CompiledClosureRef::new_in(
                [0xAB; 32],
                &[0x10, 0x20, 0x30, 0x40],
                0x80,
                &["fs:ro", "clock"],
            );
            env_a.set(
                "compiled_fn",
                crate::PipelineValue::Closure(crate::PersistedClosure {
                    params: comp_params,
                    body_src: CompactString::from_str("c.has_lib"),
                    captures: CompactVec::new(),
                    using_caps: comp_using,
                    compiled: Some(compiled_ref),
                }),
            );

            // Bind an explicitly non-persistent runtime handle (must be skipped cleanly!).
            env_a.set(
                "live_job",
                crate::PipelineValue::EphemeralHandle {
                    kind: CompactString::from_str("BuildJob"),
                    label: CompactString::from_str("pid-9999"),
                },
            );

            let (snap, stats) = crate::encode_session_snapshot_json(
                &env_a,
                &catalog,
                ReplEdition::Blaze2026_11,
                4,
            );
            assert_eq!(stats.persisted_bindings, 4);
            assert_eq!(stats.skipped_ephemeral, 1);
            // Drop Session A completely!
            env_a.free();
            snap
        };

        // Session B (cold restart!): reload `.blzrepl` snapshot and run follow-up pipeline!
        let mut restored =
            crate::decode_session_snapshot_json(snapshot_text.as_str(), &catalog)
                .unwrap_or_else(|err| unexpected(err.message, "decode snapshot into fresh session"));
        snapshot_text.free();

        assert_eq!(restored.edition, ReplEdition::Blaze2026_11);
        assert_eq!(restored.turn, 4);
        assert!(restored.fingerprint_matched);
        assert!(restored.env.get("live_job").is_none(), "ephemeral handle must not be persisted");

        // Verify relocatable compiled closure survived byte-for-byte with its `using_caps`.
        let Some(crate::PipelineValue::Closure(cl)) = restored.env.get("compiled_fn") else {
            panic!("expected restored compiled closure");
        };
        let comp = some(cl.compiled.as_ref(), "compiled closure ref preserved");
        assert_eq!(comp.code_id, [0xAB; 32]);
        assert_eq!(comp.env_bytes.as_slice(), &[0x10, 0x20, 0x30, 0x40]);
        assert_eq!(comp.base_offset, 0x80);
        assert_eq!(comp.using_caps.len(), 2);
        assert_eq!(comp.using_caps[0].as_str(), "fs:ro");
        assert_eq!(comp.using_caps[1].as_str(), "clock");

        // Evaluate follow-up expression using reloaded `core`, `want_bins`, and `spec`!
        let follow = crate::eval_pipeline(
            "core.where(want_bins).build(spec)",
            &catalog,
            &mut restored.env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "follow-up evaluation after reload"));
        assert!(follow.ok);
        assert_eq!(host.build_calls, 1);
        assert_eq!(host.last_build_emit, Some(blaze_api::EmitMode::Precompiled));
        assert_eq!(host.last_build_profile, Some(blaze_api::Profile::Release));
        assert_eq!(host.last_build_packages.len(), 2); // blaze-app + blaze-cli (both have bins!)
        follow.free();

        restored.free();
        host.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn session_wire_validates_names_paths_and_round_trips_frames() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        assert!(crate::validate_session_name("dev").is_ok());
        assert!(crate::validate_session_name("wave_3-ci").is_ok());
        assert!(crate::validate_session_name("").is_err());
        assert!(crate::validate_session_name("../escape").is_err());
        assert!(crate::validate_session_name("a/b").is_err());
        assert!(crate::validate_session_name("has space").is_err());

        let ws = crate::workspace_hash_hex("/Volumes/Projects/blaze");
        let snap_rel = ok(crate::session_snapshot_rel(&ws, "dev"), "valid snapshot rel");
        let sock_rel = ok(crate::session_socket_rel(&ws, "dev"), "valid socket rel");
        assert!(snap_rel.as_str().starts_with("repl/"));
        assert!(snap_rel.as_str().ends_with("-dev.blzrepl"));
        assert!(sock_rel.as_str().ends_with("-dev.sock"));
        snap_rel.free();
        sock_rel.free();
        require_err(
            crate::session_snapshot_rel(&ws, "../bad")
                .map(|path| path.free()),
            "invalid session path must be refused",
        );
        require_err(
            crate::session_socket_rel(b"NOTHEX123456", "dev")
                .map(|path| path.free()),
            "invalid session path must be refused",
        );

        let req = crate::SessionRequest::Eval {
            code: CompactString::from_str("crates.count()"),
            reset: false,
            edition: Some(ReplEdition::Blaze2026_11),
            format: crate::OutputFormat::Tab,
        };
        let encoded = crate::encode_session_request(&req)
            .unwrap_or_else(|err| unexpected(err, "encode req"));
        req.free();
        let decoded = crate::decode_session_request(encoded.as_bytes())
            .unwrap_or_else(|err| unexpected(err, "decode req"));
        encoded.free();
        match decoded {
            crate::SessionRequest::Eval { code, reset, edition, format } => {
                assert_eq!(code.as_str(), "crates.count()");
                assert!(!reset);
                assert_eq!(edition, Some(ReplEdition::Blaze2026_11));
                assert_eq!(format, crate::OutputFormat::Tab);
                code.free();
            }
            other @ (crate::SessionRequest::Reset | crate::SessionRequest::Close
                | crate::SessionRequest::Ping) => {
                other.free();
                panic!("expected Eval");
            }
        }

        // Unknown trailing field must reject cleanly with zero memory leaks!
        let bad_req = require_err(
            crate::decode_session_request(
                br#"{"op":"eval","code":"crates.count()","bogus":1}"#,
            )
            .map(|value| value.drop_with(alloc)),
            "unknown field in session request must be refused",
        );
        bad_req.free();

        let pong = crate::SessionReply::Pong { turn: 3, bindings: 2, items: 1, idle_secs: 42 };
        let enc_pong = crate::encode_session_reply(&pong)
            .unwrap_or_else(|err| unexpected(err, "encode pong"));
        pong.free();
        let dec_pong = crate::decode_session_reply(enc_pong.as_bytes())
            .unwrap_or_else(|err| unexpected(err, "decode pong"));
        enc_pong.free();
        assert!(matches!(
            dec_pong,
            crate::SessionReply::Pong { turn: 3, bindings: 2, items: 1, idle_secs: 42 }
        ));
        dec_pong.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_store_usage_options_filter_sort_and_dual_rendering() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        assert!(crate::is_pipeline_snippet("store.usage()", &env));
        assert!(crate::is_pipeline_snippet(
            "store.usage(.{ depth: 2, by: .Kind })",
            &env,
        ));
        assert!(crate::is_pipeline_snippet(
            "let u = store.usage(.{ depth: 2 }).where(|r| r.bytes > 0).sort_by_desc(\"bytes\")",
            &env,
        ));

        // 1. Non-TTY / MCP (`OutputFormat::Tab`) emits pure `blaze-tab` with zero ANSI/box chrome.
        let tab_out = crate::eval_pipeline(
            "store.usage(.{ depth: 2, by: .Kind, top: 16 })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "store.usage tab"));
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
        tab_out.free();

        // 2. Interactive TTY (`OutputFormat::Tty`) renders the `dust`-style bar tree view directly.
        let tty_out = crate::eval_pipeline(
            "store.usage()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
        )
        .unwrap_or_else(|err| unexpected(err.message, "store.usage tty"));
        assert!(tty_out.ok);
        assert_eq!(host.last_store_query, Some(crate::StoreUsageQuery::default()));
        assert!(tty_out.rendered.as_str().contains("└── ~/.blaze"), "{}", tty_out.rendered.as_str());
        assert!(tty_out.rendered.as_str().contains('█'), "{}", tty_out.rendered.as_str());
        tty_out.free();

        // 3. Filtering & sorting via `.where(|r| r.bytes > 0).sort_by_desc("bytes")` works as a
        //    first-class TableValue and drops the raw-tree tty_view so filtered rows render!
        let filtered = crate::eval_pipeline(
            "let u = store.usage(.{ depth: 2 }).where(|r| r.bytes > 0).sort_by_desc(\"bytes\")",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "filtered store.usage"));
        assert!(filtered.ok);
        assert_eq!(filtered.bound_name.as_ref().map(|s| s.as_str()), Some("u"));
        let fs = filtered.rendered.as_str();
        assert!(!fs.contains("repl"), "zero-byte row should be filtered out: {fs}");
        let pos_code = some(fs.find("CodeRecord"), "CodeRecord present");
        let pos_air = some(fs.find("AIR"), "AIR present");
        assert!(pos_code < pos_air, "expected bytes descending order: {fs}");
        filtered.free();

        // Bound `u` in TTY renders the filtered table, NOT the unfiltered dust tree.
        let bound_tty = crate::eval_pipeline(
            "u",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tty,
        )
        .unwrap_or_else(|err| unexpected(err.message, "bound u in tty"));
        assert!(!bound_tty.rendered.as_str().contains("└── ~/.blaze"));
        assert!(bound_tty.rendered.as_str().contains("CodeRecord"));
        bound_tty.free();

        // 4. Strict option validation refuses unknown keys and invalid `by` modes.
        let bad_key = require_err(
            crate::eval_pipeline(
                "store.usage(.{ bogus: 1 })",
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "unknown option key must fail",
        );
        assert!(bad_key.message.as_str().contains("bogus"));
        bad_key.free();

        let bad_by = require_err(
            crate::eval_pipeline(
                "store.usage(.{ by: .Invalid })",
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "invalid by mode must fail",
        );
        assert!(bad_by.message.as_str().contains("by"));
        bad_by.free();

        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_check_certify_and_cfg_matrix_options_default_zero_overhead() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        // 1. Default `.check()` leaves `certify == false` and `matrix == Default` (0 ms overhead).
        let def_out = crate::eval_pipeline(
            "crates.check()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "default check"));
        assert!(def_out.ok);
        assert_eq!(host.check_calls, 1);
        assert_eq!(host.last_check_certify, Some(false));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::Default));
        def_out.free();

        // 2. Opt-in certifying compilation: `crates.check(.{ certify: true })`.
        let cert_out = crate::eval_pipeline(
            "crates.check(.{ certify: true })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "certify check"));
        assert!(cert_out.ok);
        assert_eq!(host.last_check_certify, Some(true));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::Default));
        cert_out.free();

        // 3. Opt-in cfg matrix mode: `crates.check(.{ matrix: .AllCfgs })`.
        let matrix_out = crate::eval_pipeline(
            "crates.check(.{ matrix: .AllCfgs })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "all_cfgs matrix check"));
        assert!(matrix_out.ok);
        assert_eq!(host.last_check_certify, Some(false));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::AllCfgs));
        matrix_out.free();

        // 4. Combined with path-qualified enum: `crates.check(.{ certify: true, matrix: CfgMatrixMode::AllCfgs })`.
        let both_out = crate::eval_pipeline(
            "crates.check(.{ certify: true, matrix: CfgMatrixMode::AllCfgs })",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "combined certify + matrix check"));
        assert!(both_out.ok);
        assert_eq!(host.last_check_certify, Some(true));
        assert_eq!(host.last_check_matrix, Some(blaze_api::CfgMatrixMode::AllCfgs));
        both_out.free();

        // 5. Invalid `matrix` variant and non-boolean `certify` are strictly refused.
        let bad_matrix = require_err(
            crate::eval_pipeline(
                "crates.check(.{ matrix: .Bogus })",
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "invalid matrix variant must fail",
        );
        assert!(bad_matrix.message.as_str().contains("matrix"));
        bad_matrix.free();

        let bad_certify = require_err(
            crate::eval_pipeline(
                "crates.check(.{ certify: \"yes\" })",
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "non-bool certify must fail",
        );
        assert!(bad_certify.message.as_str().contains("certify"));
        bad_certify.free();

        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_runs_last_bottlenecks_filter_sort_and_explain() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();
        let profile = CompactString::from_str(
            "phases       process start to runtime start 1000000 · runtime start to main 2000000 · open_store 15000000 · in main 950000000 (ns)\n\
             phase used   front: user 180ms sys 20ms\n\
             phase used   lto: user 720ms sys 30ms\n\
             build phases mode=aot front=120ms walk=90ms (verify=35ms) lto=600ms assemble=45ms link=80ms io=25ms (compiled=120 cached=40 edge_hits=30 unkeyed=0 stubs=0)\n\
             lto phases   bfs=15ms pgo=5ms inline=180ms prep=20ms emit=380ms (lir_hit=90/100 emit_hit=80/100 lto_thin_cache_hits=80 lto_thin_recompiled=20 hot_opt=0 mid_opt=10 cold_fast=240 direct_isel=50/100 lir_dedup=12)\n\
             link phases  assemble=45ms eh_room=2ms order=5ms fold=8ms reloc=15ms fixups=3ms eh=2ms write=25ms uuid=1ms sign=14ms io=5ms\n",
        );
        replace_linear(&mut host.profile_txt, Some(profile)).drop_with(alloc);

        assert!(crate::is_pipeline_snippet("runs.last().bottlenecks()", &env));
        assert!(crate::is_pipeline_snippet(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\")",
            &env,
        ));

        // 1. `runs.last().bottlenecks()` ranks Lever #1 (`lto`) at row 0 and flags `cold_fast_leak`.
        let bn = crate::eval_pipeline(
            "runs.last().bottlenecks()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "runs.last().bottlenecks()"));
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
        let pos_lto = some(s.find("lto"), "lto present");
        let pos_front = some(s.find("front"), "front present");
        let pos_link = some(s.find("link"), "link present");
        assert!(pos_lto < pos_front && pos_lto < pos_link, "expected lto as Lever #1: {s}");
        assert!(s.contains("true"), "expected cold_fast_leak=true when hot_opt=0 & cold_fast=240: {s}");
        bn.free();

        // 2. Direct query-planned filter + sort on `runs.last()`.
        let filtered = crate::eval_pipeline(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\")",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "filtered runs.last()"));
        assert!(filtered.ok);
        let fs = filtered.rendered.as_str();
        assert!(fs.contains("lto"), "lto has floor_ratio > 10: {fs}");
        assert!(fs.contains("io"), "io has floor_ratio = 25/0.5 = 50 > 10: {fs}");
        filtered.free();

        // 3. `.explain()` renders Logical vs Optimized plan for the pipeline.
        let exp = crate::eval_pipeline(
            "runs.last().where(|r| r.floor_ratio > 10).sort_by_desc(\"max_recoverable_ms\").project([\"phase\", \"max_recoverable_ms\"]).take(2).explain()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "runs.last() explain"));
        assert!(exp.ok);
        let es = exp.rendered.as_str();
        assert!(es.contains("== Logical Plan =="), "{es}");
        assert!(es.contains("== Optimized Plan (bstd::frame) =="), "{es}");
        assert!(es.contains("projected_cols=2"), "{es}");
        assert!(es.contains("[pushed down]"), "{es}");
        exp.free();

        // 4. `runs.spans()` exposes granular sub-phases (`lto.emit`, `link.write`).
        let spans = crate::eval_pipeline(
            "runs.spans()",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "runs.spans()"));
        assert!(spans.ok);
        assert!(spans.rendered.as_str().contains("lto.emit"), "{}", spans.rendered.as_str());
        assert!(spans.rendered.as_str().contains("link.write"), "{}", spans.rendered.as_str());
        spans.free();

        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_runs_kpis_bocpd_changepoints_and_ab_bayes_factor() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();

        // 6 stable baseline observations (~2000ms) followed by a sharp +65% regression (~3300ms)
        // in the exact same confounder stratum (`cold:c16:idle`).
        let kpis = CompactString::from_str(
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
        );
        replace_linear(&mut host.kpis_tab, Some(kpis)).drop_with(alloc);

        // 1. `runs.kpis("blaze-cli").changepoints()` normalizes `-` to `_`, filters out hello_world,
        //    and detects the BOCPD changepoint at r07 with non-confounded Pearl stratification!
        let cp = crate::eval_pipeline(
            "runs.kpis(\"blaze-cli\").changepoints().where(|r| r.alert == true)",
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "runs.kpis changepoints"));
        assert!(cp.ok);
        assert_eq!(host.kpi_calls, 1);
        let cps = cp.rendered.as_str();
        assert!(cps.contains("r07"), "expected BOCPD changepoint alert at r07: {cps}");
        assert!(!cps.contains("hello_world"), "crate filter must exclude hello_world: {cps}");
        assert!(cps.contains("cold:c16:idle"), "expected Pearl back-door stratum: {cps}");
        assert!(cps.contains("false"), "expected unconfounded shift (confounded=false): {cps}");
        cp.free();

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
        )
        .unwrap_or_else(|err| unexpected(err.message, "runs.ab"));
        assert!(ab.ok);
        assert_eq!(host.ab_calls, 1);
        let abs = ab.rendered.as_str();
        assert!(abs.contains("CausalSpeedup"), "expected CausalSpeedup with large BF10: {abs}");
        assert!(abs.contains("bayes_factor_10"), "{abs}");
        assert!(abs.contains("hodges_lehmann_ms"), "{abs}");
        ab.free();

        // 3. Unknown option key on `runs.ab(...)` is strictly refused.
        let bad_ab = require_err(
            crate::eval_pipeline(
                "runs.ab(.{ a: \"main\", b: \"HEAD\", cmd: \"true\", bogus: 1 })",
                &catalog,
                &mut env,
                &mut host,
                crate::OutputFormat::Tab,
            )
            .map(|value| value.drop_with(alloc)),
            "unknown ab option must fail",
        );
        assert!(bad_ab.message.as_str().contains("bogus"));
        bad_ab.free();

        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_rejects_reinterpreted_cli_arguments_before_dispatch() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut host = RecordingHost::new();
        let mut env = crate::PipelineEnv::new();
        for (source, reason) in [
            (r#"crates.test(.{ filter: "--list" })"#, "test filter"),
            (r#"crates.check(.{ targets: ["x,y"] })"#, "target triple"),
            (r#"crates.build(.{ targets: [""] })"#, "target triple"),
        ] {
            let err = require_err(
                crate::eval_pipeline(
                    source, &catalog, &mut env, &mut host, crate::OutputFormat::Tab,
                )
                .map(|out| out.free()),
                "invalid arguments reached the host",
            );
            assert!(err.message.as_str().contains(reason), "{err}");
            err.free();
        }
        assert_eq!((host.check_calls, host.build_calls, host.test_calls), (0, 0, 0));
        env.free();
        host.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_tab_preserves_scalar_types_and_empty_table_keys() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut items = CompactVec::new();
        for text in ["null", "two words", "a] [b", "λ\n\x1b"] {
            items.push(crate::PipelineValue::Text(CompactString::from_str(text)));
        }
        items.push(crate::PipelineValue::Float(1.0));
        let mut fields = CompactVec::new();
        fields.push(crate::RecordField {
            key: CompactString::from_str("true"),
            value: crate::PipelineValue::List(items),
        });
        let record = crate::PipelineValue::Record { type_tag: None, fields };
        let text = crate::render_pipeline_value(&record, &catalog, crate::OutputFormat::Tab);
        let parsed = ok(
            blaze_tab::read(text.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, alloc),
            "record must be valid Tab",
        );
        let field = some(parsed.get("true"), "true field");
        let list = some(field.as_list(), "list");
        assert_eq!(list.len(), 5);
        assert_eq!(list[0].as_str(), Some("null"));
        assert_eq!(list[1].as_str(), Some("two words"));
        assert_eq!(list[2].as_str(), Some("a] [b"));
        assert_eq!(list[3].as_str(), Some("λ\n\x1b"));
        assert!(matches!(&list[4], blaze_data::Value::Float(f) if *f == 1.0));
        text.free();
        record.free();
        catalog.free();

        for keys in [&[][..], &["true", "_", "9id", "-x", "a:b", "λ\0\x1b"][..]] {
            let mut columns = CompactVec::new();
            for &key in keys {
                columns.push(CompactString::from_str(key));
            }
            let table = crate::TableValue::new(columns, CompactVec::new());
            let text = table.render_tab_in();
            let rows = ok(
                blaze_tab::read(text.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, alloc),
                "empty table must be valid Tab",
            );
            assert!(some(rows.as_list(), "empty table rows").is_empty());
            assert_eq!(text.as_str().starts_with("[["), !keys.is_empty());
            text.free();
            table.free();
        }
    }
    counting.assert_empty();
}

#[test]
fn failed_action_keeps_previous_pipeline_binding() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut host = RecordingHost::new();
        let mut env = crate::PipelineEnv::new();
        env.set("saved", crate::PipelineValue::Int(7));
        host.fail_build = true;
        let out = crate::eval_pipeline(
            r#"let saved = crates.package("blaze-anchor").build()"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "failed build report"));
        assert!(!out.ok);
        assert!(out.bound_name.is_none());
        assert!(matches!(env.get("saved"), Some(crate::PipelineValue::Int(7))));
        out.free();
        env.free();
        host.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn snapshot_never_substitutes_zero_for_nonfinite_values() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut env = crate::PipelineEnv::new();
        env.set("scalar", crate::PipelineValue::Float(f64::NAN));
        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str("x"));
        let mut row = CompactVec::new();
        row.push(crate::CellValue::Float(f64::INFINITY));
        let mut rows = CompactVec::new();
        rows.push(row);
        env.set("table", crate::PipelineValue::Table(crate::TableValue::new(columns, rows)));
        let (json, stats) =
            crate::encode_session_snapshot_json(&env, &catalog, ReplEdition::Rust2024, 1);
        assert_eq!(stats.persisted_bindings, 0);
        assert_eq!(stats.skipped_ephemeral, 2);
        json.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn snapshot_reports_duplicate_json_key_at_its_byte_offset() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = crate::WorkspaceCatalog::empty();
        let err = require_err(
            crate::decode_session_snapshot_json(r#"{"λ":1,"λ":2}"#, &catalog)
                .map(|snapshot| snapshot.free()),
            "duplicate key",
        );
        assert_eq!(
            err.message.as_str(),
            "corrupt `.blzrepl` snapshot: a key the object already has at byte 8",
        );
        err.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn snapshot_refuses_ambiguous_tables_and_partial_crate_sets() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        for (value, cause) in [
            (r#"{"kind":"closure","params":["x\u0000"],"body_src":"x"}"#, "invalid binding name"),
            (r#"{"kind":"closure","params":["x","x"],"body_src":"x"}"#, "invalid binding name"),
            (r#"{"kind":"closure","params":["x"],"body_src":"x /*"}"#, "unterminated"),
            (r#"{"kind":"closure","params":["x"],"body_src":"x","captures":[{"name":"x","value":{"kind":"null"}}]}"#, "invalid binding name"),
            (r#"{"kind":"table","columns":["x","x"],"rows":[]}"#, "duplicate column"),
            (r#"{"kind":"crate_set","packages":["blaze-anchor","missing"]}"#, "unknown or duplicate"),
            (r#"{"kind":"crate_set","packages":["blaze-anchor","blaze-anchor"]}"#, "unknown or duplicate"),
        ] {
            let mut json = CompactString::from_str(
                r#"{"magic":"BLZREPL1","version":1,"edition":"2024","turn":0,"workspace_fingerprint":"0000000000000000000000000000000000000000000000000000000000000000","bindings":[{"name":"x","value":"#,
            );
            json.push_str(value);
            json.push_str("}]}");
            let err = require_err(
                crate::decode_session_snapshot_json(json.as_str(), &catalog)
                    .map(|snapshot| snapshot.free()),
                "ambiguous snapshot",
            );
            assert!(err.message.as_str().contains(cause), "{}", err.message.as_str());
            err.free();
            json.free();
        }
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn session_json_entry_points_refuse_oversized_valid_input() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let env = crate::PipelineEnv::new();
        let (mut json, _) =
            crate::encode_session_snapshot_json(&env, &catalog, ReplEdition::Rust2024, 1);
        let padding = [b' '; 1024];
        let spaces = ok(core::str::from_utf8(&padding), "UTF-8 padding");
        while json.len() <= crate::MAX_SESSION_FRAME_BYTES {
            json.push_str(spaces);
        }
        require_err(
            crate::decode_session_snapshot_json(json.as_str(), &catalog)
                .map(|snapshot| snapshot.free()),
            "oversized snapshot",
        ).free();
        json.truncate(0);
        json.push_str(r#"{"ok":true,"turn":1,"stdout":"","stderr":"","wall_ms":0}"#);
        while json.len() <= crate::MAX_SESSION_FRAME_BYTES {
            json.push_str(spaces);
        }
        require_err(
            decode_eval_response_json(json.as_str())
                .map(|response| response.drop_with(alloc)),
            "oversized response",
        );
        let req = crate::SessionRequest::Eval {
            code: json,
            reset: false,
            edition: None,
            format: crate::OutputFormat::Tab,
        };
        require_err(
            crate::encode_session_request(&req)
                .map(|s| s.free()),
            "oversized code",
        ).free();
        req.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_detection_walks_nested_let_prefixes_iteratively() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let env = crate::PipelineEnv::new();
        for src in ["crates |> f", "store.match { _ => 0 }", "let x = runs |> g(_, 2);"] {
            assert!(!crate::is_pipeline_snippet(src, &env), "{src}");
        }
        assert!(crate::is_pipeline_snippet(r#"crates.package("|>") /* .match */"#, &env));
        let mut src = CompactString::new();
        for _ in 0..8192 {
            src.push_str("let x = ");
        }
        src.push_str("crates");
        assert!(crate::is_pipeline_snippet(src.as_str(), &env));
        src.free();
        env.free();
    }
    counting.assert_empty();
}

#[test]
fn stale_crate_set_never_dispatches_an_empty_package_list() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let empty = crate::WorkspaceCatalog::from_crates(CompactVec::new());
        let mut env = crate::PipelineEnv::new();
        let mut host = RecordingHost::new();
        env.set("old", crate::PipelineValue::CrateSet(crate::CrateSet::all(&catalog)));
        for src in ["old.check()", "old.build()", "old.test()"] {
            require_err(
                crate::eval_pipeline(src, &empty, &mut env, &mut host, crate::OutputFormat::Tab)
                    .map(|out| out.free()),
                "missing package must stop dispatch",
            ).free();
        }
        assert_eq!((host.check_calls, host.build_calls, host.test_calls), (0, 0, 0));
        env.set("keep", crate::PipelineValue::Int(7));
        let (json, stats) =
            crate::encode_session_snapshot_json(&env, &empty, ReplEdition::Rust2024, 1);
        assert_eq!(stats.skipped_ephemeral, 1);
        assert_eq!(stats.persisted_bindings, 1);
        let restored = crate::decode_session_snapshot_json(json.as_str(), &empty)
            .unwrap_or_else(|err| unexpected(err.message, "snapshot after catalog change"));
        assert!(restored.env.get("old").is_none());
        assert!(matches!(restored.env.get("keep"), Some(crate::PipelineValue::Int(7))));
        restored.free();
        json.free();
        host.free();
        env.free();
        empty.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn runs_ab_skips_dead_branches_and_refuses_invalid_observations() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut host = RecordingHost::new();
        let mut env = crate::PipelineEnv::new();
        let skipped = crate::eval_pipeline(
            r#"false && runs.ab(.{ a: "a", b: "b", cmd: "true", pairs: 1 }).count() > 0"#,
            &catalog,
            &mut env,
            &mut host,
            crate::OutputFormat::Tab,
        )
        .unwrap_or_else(|err| unexpected(err.message, "short circuit"));
        skipped.free();
        assert_eq!(host.ab_calls, 0);
        for pair_index in [1, 0] {
            host.ab_obs.push(crate::AbPairObs {
                pair_index,
                order_ab: true,
                a_wall_ms: if pair_index == 0 { f64::NAN } else { 1.0 },
                b_wall_ms: 2.0,
            });
            require_err(
                crate::eval_pipeline(
                    r#"runs.ab(.{ a: "a", b: "b", cmd: "true", pairs: 1 })"#,
                    &catalog,
                    &mut env,
                    &mut host,
                    crate::OutputFormat::Tab,
                )
                .map(|out| out.free()),
                "invalid observation",
            ).free();
            let _ = host.ab_obs.pop();
        }
        assert_eq!(host.ab_calls, 2);
        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn invalid_metrics_never_become_zero_or_rounded_samples() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        for text in [
            "[1]",
            "[[crate cores]; [app 1.5]]",
            "[[crate cold_ms]; [app invalid]]",
            "[[crate cold_ms]; [app 9007199254740993]]",
        ] {
            let ledger = crate::KpiLedger { repo_tab: Some(CompactString::from_str(text)), local_tab: None };
            require_err(
                crate::parse_kpis_table(&ledger, None)
                    .map(|table| table.free()),
                "invalid KPI ledger",
            ).free();
            ledger.free();
        }
        let ledger = crate::KpiLedger {
            repo_tab: Some(CompactString::from_str(
                "[[crate cold_ms warm_ms inc_ms rss_mb]; [app 0.125 0.0625 0.03125 1.75]]",
            )),
            local_tab: None,
        };
        let samples = crate::parse_kpis_table(&ledger, None)
            .unwrap_or_else(|err| unexpected(err, "fractional KPI samples"));
        for (name, expected) in [
            ("cold_ms", 0.125),
            ("warm_ms", 0.0625),
            ("inc_ms", 0.03125),
            ("rss_mb", 1.75),
        ] {
            let col = some(samples.col_index(name), name);
            assert!(matches!(&samples.rows[0][col], crate::CellValue::Float(n) if *n == expected));
        }
        samples.free();
        ledger.free();
        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str("phase"));
        columns.push(CompactString::from_str("wall_ms"));
        let mut row = CompactVec::new();
        row.push(crate::CellValue::Text(CompactString::from_str("link")));
        row.push(crate::CellValue::Int(i64::MAX));
        let mut rows = CompactVec::new();
        rows.push(row);
        let table = crate::TableValue::new(columns, rows);
        require_err(
            crate::rank_bottlenecks_table(&table)
                .map(|out| out.free()),
            "lossy bottleneck metric",
        ).free();
        require_err(
            crate::detect_changepoints_table(&table, Some("wall_ms"))
                .map(|out| out.free()),
            "lossy change point metric",
        ).free();
        table.free();
    }
    counting.assert_empty();
}

#[test]
fn rejected_stage_preserves_bindings_and_reset_drops_newest_first() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut session = ReplSession::new(ReplEdition::Rust2024);
        for src in ["let a = 1;", "let b = 2;", "let a = 3;"] {
            let staged = stage_ok(&session, src);
            let runtime = some(staged.rendered.as_ref(), "rendered cell").state_rt_rs.as_str();
            assert!(runtime.contains("if ty != ::core::any::TypeId::of::<T>() || slot.layout_hash != layout_hash"));
            assert_eq!(runtime.matches("check_slot::<T>(").count(), 3);
            session.commit(staged).free();
        }
        let mut oversized = CompactString::new();
        let block = [b' '; 1024];
        let text = ok(core::str::from_utf8(&block), "UTF-8 padding");
        for _ in 0..64 {
            oversized.push_str(text);
        }
        stage_ok(&session, oversized.as_str()).free();
        oversized.push('x');
        stage_err(&session, oversized.as_str()).free();
        oversized.free();
        assert_eq!(session.turn(), 3);
        let slots = session.reset();
        assert_eq!(slots.len(), 2);
        assert_eq!(slots[0].name.as_str(), "a");
        assert_eq!(slots[1].name.as_str(), "b");
        slots.drop_with_alloc_elems(alloc);
        assert!(session.vars().is_empty());
        let mut staged = stage_ok(&session, "let a = 1;");
        staged.next_turn = 4096;
        session.commit(staged).free();
        stage_err(&session, "let b = 2;").free();
        let mut staged = stage_ok(&session, "1 + 1");
        staged.next_turn = u64::MAX;
        session.commit(staged).free();
        stage_err(&session, "1 + 1").free();
        let reset = stage_ok(&session, ":reset");
        session.commit(reset).free();
        assert_eq!(session.turn(), 0);
        session.free();
    }
    counting.assert_empty();
}

#[test]
fn malformed_pipeline_input_cannot_dispatch_or_replace_a_binding() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut host = RecordingHost::new();
        let mut env = crate::PipelineEnv::new();
        env.set("x", crate::PipelineValue::Int(7));
        for src in [
            "let x = 0 /* nested /* */", "crates.check() /*", "crates.check() \"",
            "crates.check() '", "let x = |a, a| a",
        ] {
            require_err(
                crate::eval_pipeline(src, &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
                    .map(|out| out.free()),
                "malformed input",
            ).free();
            assert!(matches!(env.get("x"), Some(crate::PipelineValue::Int(7))));
        }
        assert_eq!(host.check_calls, 0);
        crate::eval_pipeline("let x = 0 /* done */", &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
            .unwrap_or_else(|err| unexpected(err.message, "complete input"))
            .free();
        assert!(matches!(env.get("x"), Some(crate::PipelineValue::Int(0))));
        env.free();
        host.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn pipeline_limits_refuse_nested_expressions_and_rebinding_growth() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let catalog = sample_workspace();
        let mut host = RecordingHost::new();
        let mut env = crate::PipelineEnv::new();
        let mut src = CompactString::new();
        for _ in 0..256 {
            src.push('(');
        }
        src.push_str("true");
        for _ in 0..256 {
            src.push(')');
        }
        require_err(
            crate::eval_pipeline(src.as_str(), &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
                .map(|out| out.free()),
            "expression depth",
        ).free();
        src.free();
        env.set("x", crate::PipelineValue::Int(1));
        let mut refused = false;
        for _ in 0..64 {
            match crate::eval_pipeline("let x = [x]", &catalog, &mut env, &mut host, crate::OutputFormat::Tab) {
                Ok(out) => out.free(),
                Err(err) => {
                    err.free();
                    refused = true;
                    break;
                }
            }
        }
        assert!(refused);
        assert_eq!(env.len(), 1);
        env.clear();
        // One MiB in memory, six MiB once JSON escapes each NUL.
        let block = [0u8; 1024];
        let mut text = CompactString::new();
        for _ in 0..1024 {
            text.push_str(ok(core::str::from_utf8(&block), "UTF-8 padding"));
        }
        env.set("source", crate::PipelineValue::Text(text));
        require_err(
            crate::eval_pipeline("let copy = source", &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
                .map(|out| out.free()),
            "oversized persistent JSON",
        ).free();
        assert!(env.get("copy").is_none());
        env.clear();
        env.set("min_integer", crate::PipelineValue::Int(i64::MIN));
        let mut huge = CompactString::new();
        for _ in 0..400 {
            huge.push('9');
        }
        huge.push_str(".0");
        for input in ["-min_integer", huge.as_str()] {
            require_err(
                crate::eval_pipeline(input, &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
                    .map(|out| out.free()),
                "numeric overflow",
            ).free();
        }
        huge.free();
        let mut unary = CompactString::new();
        for _ in 0..8192 {
            unary.push('!');
        }
        unary.push_str("true");
        let out = crate::eval_pipeline(unary.as_str(), &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
            .unwrap_or_else(|err| unexpected(err.message, "iterative unary chain"));
        assert_eq!(out.rendered.as_str(), "true");
        out.free();
        for _ in 0..8192 {
            unary.push_str("!!!!!!!!");
        }
        let err = require_err(
            crate::eval_pipeline(unary.as_str(), &catalog, &mut env, &mut host, crate::OutputFormat::Tab)
                .map(|out| out.free()),
            "token budget",
        );
        assert!(err.message.as_str().contains("token limit"));
        err.free();
        unary.free();
        host.free();
        env.free();
        catalog.free();
    }
    counting.assert_empty();
}

#[test]
fn session_frames_reject_prefixes_and_excess_diagnostics() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let ping = br#"{"op":"ping"}"#;
        let mut line = CompactVec::from_elem(b' ', crate::MAX_SESSION_FRAME_BYTES - ping.len());
        line.extend_from_slice(ping);
        line.push(b'\r');
        require_err(
            crate::decode_session_request(line.as_slice())
                .map(|req| req.free()),
            "a lone CR cannot extend the frame budget",
        ).free();
        line.push(b'\n');
        crate::decode_session_request(line.as_slice())
            .unwrap_or_else(|err| unexpected(err, "exact cap plus CRLF"))
            .free();
        line.free();
        for bad in [
            br#"{"op":"eval","code":"x\u0000","reset":true}"#.as_slice(),
            br#"{"op":"ping","o\u0070":"reset"}"#,
            br#"{"op":"ping"}{"op":"reset"}"#,
            b"{\"op\":\"eval\",\"code\":\"\xff\"}",
            b"{\"op\":\n\"reset\"}",
            b"{\"op\":\"close\"}\n\n",
        ] {
            require_err(
                crate::decode_session_request(bad)
                    .map(|req| req.free()),
                "malformed request must not reach dispatch",
            ).free();
        }
        crate::decode_session_request(br#"{"op":"eval","code":"x\r\n\ty"}"#)
            .unwrap_or_else(|err| unexpected(err, "escaped source whitespace"))
            .free();
        let frame = br#"{"op":"eval","code":"x"}"#;
        crate::decode_session_request(frame)
            .unwrap_or_else(|err| unexpected(err, "complete frame"))
            .free();
        for end in 0..frame.len() {
            require_err(
                crate::decode_session_request(&frame[..end])
                    .map(|req| req.free()),
                "incomplete frame",
            ).free();
        }
        let mut reply = CompactString::from_str(r#"{"kind":"eval","response":"#);
        let start = reply.len();
        reply.push_str(r#"{"ok":false,"turn":1,"stdout":"","stderr":"","wall_ms":1,"diagnostics":["#);
        for i in 0..=crate::session_wire::MAX_SESSION_DIAGNOSTICS {
            if i != 0 {
                reply.push(',');
            }
            reply.push_str(r#"{"severity":"error","message":"x"}"#);
        }
        reply.push_str("]}");
        let bare_err = require_err(
            decode_eval_response_json(&reply.as_str()[start..])
                .map(|response| response.drop_with(alloc)),
            "too many bare diagnostics",
        );
        let reason = blaze_own::text::format(alloc, core::format_args!("{bare_err}"));
        assert!(reason.as_str().contains("too many session diagnostics"));
        reply.push('}');
        let err = require_err(
            crate::decode_session_reply(reply.as_bytes())
                .map(|r| r.free()),
            "too many diagnostics",
        );
        assert!(err.as_str().contains("too many session diagnostics"));
        err.free();
        reply.free();
    }
    counting.assert_empty();
}

#[test]
fn join_refuses_products_that_amplify_duplicated_text() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str("id"));
        columns.push(CompactString::from_str("text"));
        let block = [b'a'; 1024];
        let text = ok(core::str::from_utf8(&block), "UTF-8 padding");
        let mut rows = CompactVec::new();
        for _ in 0..256 {
            let mut row = CompactVec::new();
            row.push(crate::CellValue::Int(1));
            row.push(crate::CellValue::Text(CompactString::from_str(text)));
            rows.push(row);
        }
        let table = crate::TableValue::new(columns, rows);
        assert!(table.equi_join(&table, "id", "id").map(|t| t.free()).is_none());
        table.free();

        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str(text));
        columns.push(CompactString::from_str("id"));
        let mut rows = CompactVec::new();
        for i in (0..16).rev() {
            let mut row = CompactVec::new();
            row.push(crate::CellValue::Int(i));
            row.push(crate::CellValue::Int(1));
            rows.push(row);
        }
        let mut wide = crate::TableValue::new(columns, rows);
        assert!(wide.sort_by_col("id", true));
        assert!(matches!(wide.rows[0][0], crate::CellValue::Int(0)));
        let tty = wide.render_tty_table_in();
        assert!(tty.as_str().contains(text));
        assert!(tty.len() < 5000);
        tty.free();
        wide.free();

        let mut plan = crate::TableValue::new(CompactVec::new(), CompactVec::new());
        for _ in 0..512 {
            plan.push_plan_step("Limit(1)");
        }
        let explanation = plan.explain_in();
        assert_eq!(explanation.as_str().matches("Limit(1)").count(), 1024);
        assert!(explanation.len() < 80 * 1024);
        explanation.free();
        plan.free();

        let mut columns = CompactVec::new();
        columns.push(CompactString::from_str("id"));
        let mut rows = CompactVec::new();
        rows.push(CompactVec::new());
        let ragged = crate::TableValue::new(columns, rows);
        assert!(ragged.equi_join(&ragged, "id", "id").map(|t| t.free()).is_none());
        ragged.free();
    }
    counting.assert_empty();
}

#[test]
fn table_numbers_keep_small_fractions_and_nonfinite_values() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let small = crate::CellValue::Float(0.00125);
        let mut text = CompactString::new();
        small.format_plain_in(&mut text);
        assert_eq!(text.as_str(), "0.00125");
        text.free();
        small.free();
        let infinite = crate::CellValue::Float(f64::INFINITY);
        assert!(matches!(infinite.to_data_value(alloc), blaze_data::Value::Float(n) if n == f64::INFINITY));
        infinite.free();
    }
    counting.assert_empty();
}
