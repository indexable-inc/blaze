//! Included by make_one's library tests so the old lowering strategy stays test-only.

use crate::body_ids::EntryBuffer;
use core::fmt::Write;
use std::collections::HashSet;

use blaze_build::{OverflowChecks, Panic, UbChecks};
use blaze_emit::{Isa, Os};
use blaze_mem::{Frame, tag::Tag};
use blaze_own::Alloc;
use blaze_scope::resolve::Names;
use blaze_typeck::{ItemKey, LangItem, List, PNode, PTy, PTys, PortableTys, Stmt, UintTy};

use crate::code_records::EntryView;
use crate::crates::{Inputs, Toolchain};
use crate::front2::keys::checker_of;
use crate::front2::program::{lazy::LazyProgram, run_entry::root_main};
use crate::program_texts::ProgramTexts;
use crate::refusal::SourceFile;
use crate::run::NewFront;
use crate::run::make_one::{CheckCount, LoweringCounts, MakerState, SecondCheck, make_instance};
use crate::seam::FrontEnd;
use crate::symbols::{decode_instance, encode_instance_into};

#[path = "../support/assertions.rs"]
mod assertions;
use self::assertions::{must_ok, must_some};

#[derive(Clone, Copy, Debug)]
enum Shape {
    Chain,
    Fan,
}

fn source(shape: Shape, n: usize) -> String {
    let mut text = String::from(r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "pointee_sized"] trait PointeeSized {}
#[lang = "meta_sized"] trait MetaSized: PointeeSized {}
#[lang = "sized"] trait Sized: MetaSized {}
#[lang = "copy"] trait Copy {}
impl Copy for u8 {}
impl Copy for u16 {}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> u32 {
    let pair: (u8, u16) = (1u8, 2u16);
"#);
    let calls = match shape { Shape::Chain => 1, Shape::Fan => n };
    for i in 0..calls {
        must_ok(writeln!(text, "    f{i}();"), "write call");
    }
    text.push_str("    pair.1 as u32\n}\n");
    for i in 0..n {
        // Different return types grow the head table after main's overlay was made.
        let ty = ["u32", "u64", "i16", "i64"][i % 4];
        must_ok(write!(text, "fn f{i}() -> {ty} {{ "), "write signature");
        if matches!(shape, Shape::Chain) && i + 1 < n {
            must_ok(write!(text, "f{}(); ", i + 1), "write chain call");
        }
        must_ok(writeln!(text, "1{ty} }}"), "write return value");
    }
    text
}

struct Side<'n> {
    program: LazyProgram<'n>,
    state: MakerState,
    checks: CheckCount,
}

impl<'n> Side<'n> {
    fn new(program: LazyProgram<'n>, entry: ItemKey, alloc: Alloc<'static>) -> Self {
        let state = must_ok(MakerState::new(&program, entry, Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs }, OverflowChecks::Off, UbChecks::Off, Panic::Abort, alloc), "maker state");
        Self { program, state, checks: CheckCount::default() }
    }

    fn make(&mut self, item: ItemKey, name: &[u8], alloc: Alloc<'static>) -> EntryBuffer<'static> {
        let mut bytes = EntryBuffer::new(blaze_own::cap::Vec::new(), alloc);
        make_instance(&mut self.program, &mut SecondCheck, &mut self.state, &mut self.checks, item, name, &mut bytes)
            .unwrap_or_else(|e| panic!("make instance {item:?}: {e}"));
        bytes
    }
}

fn with_programs(files: &[SourceFile<'_>], compare: impl for<'n> FnOnce(&'n Names<'n>, ItemKey, Side<'n>, Side<'n>, Alloc<'static>)) {
    let alloc = blaze_own::testing::heap().alloc();
    let tc = Toolchain::none(alloc);
    let opts = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
    let texts = must_ok(ProgramTexts::new(files, "src/main.rs", opts, &tc, Panic::Abort), "fixture texts");
    let user = texts.user();
    let frame = must_ok(Frame::new(Tag::Infer), "lazy frame");
    let erased = blaze_own::Erased::new(&frame);
    let inputs = must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
    let entry = checker_of(must_ok(root_main(&names), "fixture entry"));
    let old_frame = must_ok(Frame::new(Tag::Infer), "oracle frame");
    let program = must_ok(LazyProgram::new(&names, &frame, files, Some(entry), alloc), "lazy program");
    let new = Side::new(program, entry, alloc);
    let mut old_program = must_ok(LazyProgram::new(&names, &old_frame, files, Some(entry), alloc), "oracle program");
    old_program.use_refork_oracle();
    compare(&names, entry, new, Side::new(old_program, entry, alloc), alloc);
}

fn walk_equal(new: &mut Side<'_>, old: &mut Side<'_>, entry: ItemKey, limit: usize, alloc: Alloc<'static>) -> HashSet<(ItemKey, Vec<u8>)> {
    let mut main_name = EntryBuffer::new(blaze_own::cap::Vec::new(), alloc);
    with alloc = alloc {
        must_ok(encode_instance_into(entry, List::EMPTY, PTys::EMPTY, &mut main_name), "encode entry");
    }
    let mut todo = vec![(entry, main_name.to_vec())];
    let mut seen = HashSet::new();
    while let Some((item, name)) = todo.pop() {
        if !seen.insert((item, name.clone())) {
            continue;
        }
        assert!(seen.len() <= limit, "unexpected declared instance {item:?}");
        let bytes = new.make(item, &name, alloc);
        let expected = old.make(item, &name, alloc);
        assert_eq!(bytes.as_slice(), expected.as_slice(), "instance {item:?} at {name:?}");
        let view = must_ok(EntryView::read(&bytes), "read instance");
        must_ok(view.each_declared(|d| {
            todo.push((d.tabled, d.name.to_vec()));
            Ok(())
        }, |e| e), "walk declared instances");
    }
    seen
}

fn compare(shape: Shape, n: usize) {
    let text = source(shape, n);
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    with_programs(&files, |_, entry, mut new, mut old, alloc| {
        compare_call_graph(shape, n, entry, &mut new, &mut old, alloc);
    });
}

fn compare_call_graph(shape: Shape, n: usize, entry: ItemKey, new: &mut Side<'_>, old: &mut Side<'_>, alloc: Alloc<'static>) {
    let seen = walk_equal(new, old, entry, n + 1, alloc);
    assert_eq!(seen.len(), n + 1, "main and every helper must have a code record");
    // Rebuild the oldest body after every later head was made. Its written tuple still
    // has the same two elements, including their order in its original type list.
    let i = must_some(new.program.entry(), "program entry");
    let (body, _) = must_some(must_some(new.program.function(i), "indexed function row").body, "fixture body");
    let tys = new.program.body_types(i);
    let pair = must_some(body.stmts.iter().find_map(|s| match s { Stmt::Let { ty, .. } => *ty, Stmt::Expr { .. } | Stmt::Item => None }), "annotated local");
    let PNode::Tuple(fields) = must_ok(tys.node(pair), "tuple type") else { panic!("main's annotated local is a tuple") };
    let [a, b] = must_ok(tys.list(fields), "tuple fields") else { panic!("the tuple has two fields") };
    assert_eq!(must_ok(tys.node(*a), "first field"), PNode::Uint(UintTy::U8));
    assert_eq!(must_ok(tys.node(*b), "second field"), PNode::Uint(UintTy::U16));
    let (_, main_name) = must_some(seen.iter().find(|(item, _)| *item == entry), "entry record");
    assert_eq!(new.make(entry, main_name, alloc).as_slice(), old.make(entry, main_name, alloc).as_slice());

    let bodies = must_ok(u64::try_from(n + 1), "body count fits u64");
    let counts = new.program.lowering_counts();
    let planted = old.program.lowering_counts();
    let bound = |c: LoweringCounts| c.bodies_lowered + c.lower_again <= bodies;
    assert!(bound(counts), "{shape:?}({n}): {counts}");
    assert_eq!(counts, LoweringCounts { bodies_lowered: bodies, lower_again: 0, forks: 0, typing: None });
    assert_eq!(u64::from(new.program.counts().live), bodies);
    assert_eq!(planted, LoweringCounts { bodies_lowered: bodies, lower_again: bodies * (bodies + 1) / 2, forks: bodies, typing: None });
    assert!(!bound(planted), "the same bound must catch the actual re-lower-all loop");
    println!("{shape:?} N={n}: {bodies} equal records, {counts}, control caught {} re-lowerings", planted.lower_again);
}

#[test]
fn chain_lowerings_are_linear() {
    for n in [8, 64, 256] {
        compare(Shape::Chain, n);
    }
}

#[test]
fn fan_lowerings_are_linear() {
    for n in [8, 64, 256] {
        compare(Shape::Fan, n);
    }
}

/// The annotation of a two-field tuple, interpreted in the supplied table.
fn pair_fields(types: PTys<'_>, ty: PTy) -> Option<[PNode; 2]> {
    let PNode::Tuple(list) = types.node(ty).ok()? else { return None };
    let [a, b] = types.list(list).ok()? else { return None };
    Some([types.node(*a).ok()?, types.node(*b).ok()?])
}

#[test]
fn ground_instances_read_their_owners_after_head_growth() {
    // The same stack size as the front_equal record walk through the async rung.
    let thread = must_ok(std::thread::Builder::new().stack_size(256 << 20).spawn(compare_ground_instances), "spawn comparison");
    if let Err(panic) = thread.join() {
        std::panic::resume_unwind(panic);
    }
}

fn compare_ground_instances() {
    let mut text = String::from(r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs, unboxed_closures, arbitrary_self_types)]
#![no_core]
#![no_main]
mod prelude;
mod future;
use prelude::*;
use future::*;

fn project<T>(x: T) -> T {
    let pair: (T, u8) = (x, 1u8);
    pair.0
}
fn invoke<F: FnOnce() -> u32>(f: F) -> u32 { f() }
fn closed(v: u32) -> u32 {
    invoke(move || {
        let pair: (u32, bool) = (v, true);
        pair.0
    })
}
async fn ready(v: u32) -> u32 {
    let pair: (u32, u16) = (v, 2u16);
    pair.0
}
fn drive<F: Future<Output = u32>>(mut fut: F) -> u32 {
    let mut wakes = 0u32;
    let mut cx = Context { wakes: &mut wakes };
    let pinned = Pin { pointer: &mut fut };
    match <F as Future>::poll(pinned, &mut cx) {
        Poll::Ready(v) => v,
        Poll::Pending => 0,
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> u32 {
    drive(ready(closed(project(3u8) as u32 + project(4u64) as u32)))
}
"#);
    // Checking grow reads these signatures. Each adds a distinct tuple to the head table,
    // including list entries. None of these helpers is needed by main.
    for width in 1..=32 {
        must_ok(writeln!(text, "fn later{width}() -> ({}) {{ ({}) }}", "bool,".repeat(width), "false,".repeat(width)), "write tuple helper");
    }
    text.push_str("fn grow() {");
    for width in 1..=32 {
        must_ok(write!(text, "later{width}();"), "write helper call");
    }
    text.push('}');
    let files = [
        SourceFile { path: "src/main.rs", text: &text },
        SourceFile { path: "src/prelude.rs", text: include_str!("../../../blaze-cli/tests/ladder/front2/x0-async-01/src/prelude.rs") },
        SourceFile { path: "src/future.rs", text: include_str!("../../../blaze-cli/tests/ladder/front2/x0-async-01/src/future.rs") },
    ];
    with_programs(&files, |names, entry, mut new, mut old, alloc| {
        let key = |name: &str| {
            let (lib, _, _) = must_some(names.items(0).find(|(lib, _, _)| names.item_text(*lib).is_some_and(|t| t.name == Some(name))), "named fixture item");
            checker_of(lib)
        };
        let [project, closed, ready, grow] = ["project", "closed", "ready", "grow"].map(key);
        for owner in [project, closed, ready, grow] {
            for side in [&mut new, &mut old] {
                let body = must_ok(side.state.ensure(&mut side.program, &mut SecondCheck, owner, &mut side.checks), "ensure fixture owner");
                must_some(body, "a fixture body");
            }
        }
        let u32_ty = PNode::Uint(UintTy::U32);
        for (owner, fields) in [
            (project, [PNode::Param(0), PNode::Uint(UintTy::U8)]),
            (closed, [u32_ty, PNode::Bool]),
            (ready, [u32_ty, PNode::Uint(UintTy::U16)]),
        ] {
            let i = must_some(new.program.fn_index(owner), "owner index");
            let types = new.program.body_types(i);
            let (body, _) = must_some(must_some(new.program.function(i), "indexed function row").body, "fixture body");
            let ty = must_some(body.stmts.iter().find_map(|stmt| match *stmt {
                Stmt::Let { ty: Some(t), .. } if pair_fields(types, t) == Some(fields) => Some(t),
                Stmt::Let { .. } | Stmt::Expr { .. } | Stmt::Item => None,
            }), "the written pair in its owner's table");
            let heads = new.program.types();
            let index = must_ok(usize::try_from(ty.0), "tuple index");
            assert!((types.base_len()..heads.len()).contains(&index), "a later head must occupy {owner:?}'s tuple index");
            assert_ne!(pair_fields(heads, ty), Some(fields), "the reused head index must denote a different type");
        }

        let seen = walk_equal(&mut new, &mut old, entry, 128, alloc);
        let call_once = must_some(new.program.lang_trait_fn(LangItem::FnOnce, "call_once"), "FnOnce::call_once");
        let poll = must_some(must_ok(new.program.lang_item(LangItem::FuturePoll), "resolve poll"), "future poll");
        let mut ground = PortableTys::new_in(alloc);
        let mut args_seen = Vec::new();
        let mut functions = HashSet::new();
        for (owner, name) in seen {
            let (item, args) = must_ok(decode_instance(&name, &mut ground, alloc), "decode instance");
            functions.insert((owner, item));
            if owner == project && item == project {
                let view = ground.view();
                let [arg] = must_ok(view.list(args), "type arguments") else { panic!("project takes one type argument") };
                let PNode::Uint(width) = must_ok(view.node(*arg), "project argument") else { panic!("main passes unsigned integers to project") };
                args_seen.push(width);
            }
        }
        args_seen.sort();
        assert_eq!(args_seen, [UintTy::U8, UintTy::U64]);
        for record in [(closed, closed), (closed, call_once), (ready, ready), (ready, poll)] {
            assert!(functions.contains(&record), "missing record for (owner, function) {record:?}");
        }
        println!("after head index reuse: equal records for project<u8>, project<u64>, closure owner and call_once, async fn and poll");
    });
}
