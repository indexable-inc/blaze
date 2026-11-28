// Test code (lib.rs declares it under `cfg(test)`), said here so the file alone reads as such.
#![cfg(test)]
//! Macro calls in bodies, expanded through [`crate::by_name::ByName`] and lowered in place:
//! each position's fragment, the hygiene of locals, nested calls, eager builtins, and the
//! refusals by name.

use std::boxed::Box;
use std::string::String;
use std::vec::Vec as StdVec;
use std::{format, vec};

use blaze_expand::{
    DefAt, DefSite, Export, ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, LocalInner,
    MacroDefinition, Place, PlaceOf, Prepared, ProcCall, Produced, TokenStream, lex, prepare,
};
use blaze_id::CrateItemKey;
use blaze_ids::ContentId;
use blaze_own::Alloc;

use crate::by_name::ByName;
use crate::columns::View;
use crate::driver::{Refused, Unresolved};
use crate::form::*;
use crate::{Cfg, CfgAnswer, Edition, Lowered, lower_body_expanding};

pub(crate) struct Unix;

impl Cfg for Unix {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        match (name, value) {
            ("unix", None) => CfgAnswer::Yes,
            _ => CfgAnswer::No,
        }
    }
}

/// The host of the tests' expansions: no environment, no files, line 1.
pub(crate) struct Host;

impl ExpandCx for Host {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Ok(false)
    }
    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Ok(Included::Missing)
    }
    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Ok(Place::Number(1))
    }
    fn run_proc_macro<'a>(
        &self,
        _: &MacroDefinition<'_>,
        _: ProcCall<'_>,
        _: Alloc<'a>,
    ) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Failed })
    }
}

pub(crate) fn at() -> DefAt {
    DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
        edition: Edition::E2024,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    }
}

pub(crate) fn external_at() -> DefAt {
    DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([2; 32])), module: None },
        edition: Edition::E2024,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    }
}

fn expanding_with<'t>(defs: &[(&'static str, &str)], external: bool, text: &'t str) -> Lowered<'static, 't> {
    let defs: StdVec<Def> = defs.iter().map(|&(name, body)| Def { name, body, macro2: false, external }).collect();
    expanding_defs(&defs, text)
}

/// `text`'s body lowered with `defs` (`(name, rules)`, the rules without their braces):
/// the lowering, which reads its expansions' text through its view.
fn expanding<'t>(defs: &[(&'static str, &str)], text: &'t str) -> Lowered<'static, 't> {
    expanding_with(defs, false, text)
}

/// Like [`expanding`], with `defs` defined in an external crate (`external_at().site.krate` != `at().site.krate`).
fn expanding_external<'t>(defs: &[(&'static str, &str)], text: &'t str) -> Lowered<'static, 't> {
    expanding_with(defs, true, text)
}

/// A definition of a test: `macro_rules! name { body }`, or `macro name { body }`.
#[derive(Clone, Copy)]
struct Def<'b> {
    name: &'static str,
    body: &'b str,
    macro2: bool,
    external: bool,
}

fn expanding_defs<'t>(defs: &[Def<'_>], text: &'t str) -> Lowered<'static, 't> {
    let mut expander = by_name(defs);
    let l = match lower_body_expanding(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    };
    l
}

/// The expander of `defs`: each prepared once, found by its last name.
fn by_name(defs: &[Def<'_>]) -> ByName<'static, 'static, Host> {
    by_name_with(defs, Host)
}

/// [`by_name`] over the host `host`.
fn by_name_with<C: ExpandCx>(defs: &[Def<'_>], host: C) -> ByName<'static, 'static, C> {
    let mut rules: StdVec<(&'static str, Prepared<'static>)> = StdVec::new();
    for d in defs {
        let stream = lex(d.body, Edition::E2024, blaze_own::testing::heap().alloc()).expect("the rules lex");
        let def_at = if d.external { external_at() } else { at() };
        let def = match d.macro2 {
            false => MacroDefinition::rules(stream, def_at),
            true => MacroDefinition::macro2(None, stream, def_at),
        };
        let def: &'static MacroDefinition<'static> = Box::leak(Box::new(def));
        rules.push((d.name, prepare(def).expect("the rules compile")));
    }
    let rules: &'static [(&'static str, Prepared<'static>)] = Box::leak(rules.into_boxed_slice());
    ByName::new(rules, at(), host, blaze_own::testing::heap().alloc())
}

/// A body's host as the ladder's is (front2 body_host.rs): `file!()` is `src/lib.rs`, and
/// `line!()`/`column!()` are answered only when told the written call (`place_of_call`), each
/// as `1000 + call` / `call` so the test reads which byte it was told.
struct Placing;

impl ExpandCx for Placing {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Ok(false)
    }
    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Ok(Included::Missing)
    }
    fn place(&self, what: PlaceOf) -> Result<Place<'_>, HostError> {
        match what {
            PlaceOf::File => Ok(Place::Text("src/lib.rs")),
            _ => Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused }),
        }
    }
    fn place_of_call(&self, what: PlaceOf, call: u32) -> Result<Place<'_>, HostError> {
        match what {
            PlaceOf::Line => Ok(Place::Number(1000 + call)),
            PlaceOf::Column => Ok(Place::Number(call)),
            _ => self.place(what),
        }
    }
    fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Failed })
    }
}

/// The dump of `text`'s body lowered with `defs` over [`Placing`], every form handled.
fn placed_dump(defs: &[(&'static str, &str)], text: &str) -> String {
    let defs: StdVec<Def> = defs.iter().map(|&(name, body)| Def { name, body, macro2: false, external: false }).collect();
    let mut expander = by_name_with(&defs, Placing);
    let l = match lower_body_expanding(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    };
    let dump = dump_of(&l);
    let unhandled: StdVec<_> = l.view().unhandled().collect();
    assert!(unhandled.is_empty(), "{text}: unhandled {unhandled:?}\n{dump}");
    dump
}

/// tempo t1855d: tracing's `event!` writes `concat!(file!(), ":", line!())`, so `line!()` is
/// in eager input in a MACRO'S expansion in a body. Its line is the outermost WRITTEN call's
/// (core `line!`: "the first macro invocation leading up to the expansion"): `m!()` at the
/// body's byte 25, which the host is told through the nested eager call (by_name.rs
/// `BodyCx::written`). Twin: the `concat!` written in the body itself, at the same byte, gives
/// the same answer; and `column!()` the same byte. Control: over a host made for one call
/// ([`Host`], the default `place_of_call` is its `place`) the answer is that host's, 1.
/// Prints nothing; passes.
#[test]
fn line_in_eager_input_is_placed_at_the_written_call() {
    let m = ("m", "() => { concat!(file!(), \":\", line!()) }");
    let through = placed_dump(&[m], "fn f() -> &'static str { m!() }");
    assert!(through.contains("(lit \"src/lib.rs:1025\")"), "{through}");
    let written = placed_dump(&[], "fn f() -> &'static str { concat!(file!(), \":\", line!()) }");
    assert!(written.contains("(lit \"src/lib.rs:1025\")"), "twin: {written}");
    let column = placed_dump(&[], "fn f() -> &'static str { concat!(column!()) }");
    assert!(column.contains("(lit \"25\")"), "twin: {column}");
    assert_expands(&[], "fn f() -> &'static str { concat!(\"a\", line!()) }", &["(lit \"a1\")"]);
}

pub(crate) fn dump_of(l: &Lowered<'_, '_>) -> String {
    let mut out = String::new();
    crate::dump::dump(&l.view(), blaze_own::testing::heap().alloc(), &mut out).expect("a String takes every write");
    out
}

/// Lowers with `defs`, asserts every form handled and `fragments` in the dump in order, and
/// gives the number of expansions read.
#[track_caller]
fn assert_expands(defs: &[(&'static str, &str)], text: &str, fragments: &[&str]) -> usize {
    let l = expanding(defs, text);
    let dump = dump_of(&l);
    let v = l.view();
    let unhandled: StdVec<_> = v.unhandled().collect();
    assert!(unhandled.is_empty(), "{text}: unhandled {unhandled:?}\n{dump}");
    assert!(v.diags.is_empty(), "{text}: diagnostics\n{dump}");
    let mut at = 0;
    for f in fragments {
        match dump[at..].find(f) {
            Some(i) => at += i + f.len(),
            None => panic!("{text}: `{f}` not found after byte {at} of\n{dump}"),
        }
    }
    assert_eq!(v.expansion_calls().count(), v.expansion_keys.len());
    v.expansion_keys.len()
}

fn whys(defs: &[(&'static str, &str)], text: &str) -> StdVec<Why> {
    let l = expanding(defs, text);
    l.view().unhandled().map(|u| u.why).collect()
}

fn binds(v: &View<'_>, name: &str) -> StdVec<PatId> {
    (0..v.pats.len() as u32)
        .map(PatId)
        .filter(|p| matches!(v.pat(*p), Ok(Pat::Bind { name: n, .. }) if v.name_text(n) == Ok(name)))
        .collect()
}

fn locals(v: &View<'_>) -> StdVec<PatId> {
    (0..v.exprs.len() as u32)
        .filter_map(|e| match v.expr(ExprId(e)) {
            Ok(Expr::Local { pat, .. }) => Some(pat),
            _ => None,
        })
        .collect()
}

const DOUBLE: (&str, &str) = ("double", "($e:expr) => { $e * 2 }");

#[test]
fn each_position_takes_its_fragment() {
    // An expression.
    let n = assert_expands(&[DOUBLE], "fn f(x: u8) -> u8 { double!(x) }", &["(tail (bin", "x@p0", "(lit 2)"]);
    assert_eq!(n, 1);
    // An `$e:expr` stays one operand: `(x + 1) * 2`, not `x + 1 * 2`.
    let l = expanding(&[DOUBLE], "fn f(x: u8) -> u8 { double!(x + 1) }");
    let dump = dump_of(&l);
    assert!(dump.contains("(bin Mul (paren (bin Add x@p0 (lit 1))) (lit 2))"), "{dump}");
    // Joint punctuation stays glued in the text: a path through `::`.
    assert_expands(&[("p", "() => { core::mem::drop }")], "fn f() { p!(); }", &["(path core mem drop)"]);
    // Statements: a call that is a statement of a block, its `let` binding in the block.
    let two = ("two", "($a:ident) => { let $a = 1; let b = $a; }");
    assert_expands(&[two], "fn f() -> u8 { two!(z); z }", &["(let z@p0 (lit 1))", "(tail z@p0)"]);
    // A pattern and a type.
    let some = ("some", "() => { Some(_) }");
    assert_expands(&[some], "fn f(o: Option<u8>) { if let some!() = o {} }", &["(path Some)"]);
    let byte = ("byte", "() => { u8 }");
    assert_expands(&[byte], "fn f() { let x: byte!() = 1; }", &["(path u8)"]);
}

#[test]
fn a_macros_locals_do_not_capture_the_callers() {
    // The macro's `x` is its own; the `x` passed in is the parameter, on both sides.
    let m = ("m", "($e:expr) => {{ let x = 1; x + $e }}");
    let text = "fn f(x: u8) -> u8 { m!(x) }";
    let l = expanding(&[m], text);
    let v = l.view();
    let xs = binds(&v, "x");
    assert_eq!(xs.len(), 2, "the parameter and the macro's own");
    assert_eq!(locals(&v), vec![xs[1], xs[0]], "the macro's `x` sees its let, `$e` the parameter\n{}", dump_of(&l));
    // A name the caller passes binds where the caller reads it: `two!(z); z`.
    let two = ("two", "($a:ident) => { let $a = 1; }");
    let l = expanding(&[two], "fn f() -> u8 { two!(z); z }");
    let v = l.view();
    assert_eq!(locals(&v), binds(&v, "z"));
    // A name the macro makes is not the caller's: `y` here is no local.
    let mk = ("mk", "() => { let y = 1; }");
    let l = expanding(&[mk], "fn f() { mk!(); y; }");
    assert!(locals(&l.view()).is_empty());
}

#[test]
fn nested_calls_expand_from_the_expansion() {
    let outer = ("outer", "($e:expr) => { double!($e) + 1 }");
    let n = assert_expands(&[DOUBLE, outer], "fn f(x: u8) -> u8 { outer!(x) }", &["(bin", "x@p0", "(lit 2)", "(lit 1)"]);
    assert_eq!(n, 2, "the outer call's expansion and the nested one's are both read");
}

#[test]
fn eager_builtins_take_their_inputs_expanded() {
    assert_expands(&[], "fn f() -> &'static str { concat!(\"a\", stringify!(b c), 1) }", &["(lit \"ab c1\")"]);
}

#[test]
fn refusals_are_named() {
    assert_eq!(whys(&[], "fn f() { nowhere!(); }"), vec![Why::NotExpanded]);
    assert_eq!(whys(&[], "fn f() { core::arch::global_asm!(\"nop\"); }"), vec![Why::Asm]);
    let forever = ("forever", "() => { forever!() }");
    assert_eq!(whys(&[forever], "fn f() { forever!(); }"), vec![Why::TooDeep]);
}

/// A body call whose expansion calls it twice stays under the depth bound for 2^128 calls:
/// the budget refuses the rest, each refused call kept as a row naming its path.
#[test]
fn a_body_that_fans_out_is_refused_at_the_budget() {
    // Two calls an expansion reach only 8,256 (128 * 129 / 2) before every chain is too deep;
    // sixteen pass the budget.
    let many = ("many", "() => { many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!(); many!() }");
    let l = expanding(&[many], "fn f() { many!(); }");
    let v = l.view();
    let read = v.expansion_calls().count();
    assert_eq!(read, crate::EXPANSION_BUDGET as usize, "exactly the budget's expansions are read ({} keys)", v.expansion_keys.len());
    assert!(v.unhandled().any(|u| u.why == Why::TooMany), "the calls past the budget are refused as such");
}

fn lower_items(defs: &[(&'static str, &str)], text: &str) -> (crate::FileStats, Records) {
    let mut rules: StdVec<(&'static str, Prepared<'static>)> = StdVec::new();
    for (name, body) in defs {
        let stream = lex(body, Edition::E2024, blaze_own::testing::heap().alloc()).expect("the rules lex");
        let def: &'static MacroDefinition<'static> = Box::leak(Box::new(MacroDefinition::rules(stream, at())));
        rules.push((name, prepare(def).expect("the rules compile")));
    }
    let rules: &'static [(&'static str, Prepared<'static>)] = Box::leak(rules.into_boxed_slice());
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    (stats, records)
}

/// An item macro that calls itself is refused at the depth bound, by a typed refusal naming
/// it, after exactly [`crate::EXPANSION_DEPTH`] expansions.
#[test]
fn an_item_macro_chain_is_refused_at_the_depth_bound() {
    let (stats, records) = lower_items(&[("once", "() => { once!{} }")], "once!{}");
    assert_eq!(stats.macro_calls_expanded, u64::from(crate::EXPANSION_DEPTH));
    assert_eq!(records.1, [(String::from("once"), Refused::Bound(crate::Bound::Depth))]);
}

/// An item macro whose output calls it twice is refused at the item's budget: the depth bound
/// alone would allow 2^128 expansions.
#[test]
fn an_item_macro_that_fans_out_is_refused_at_the_budget() {
    let (stats, records) = lower_items(&[("twice", "() => { twice!{} twice!{} }")], "twice!{}");
    assert_eq!(stats.macro_calls_expanded, u64::from(crate::EXPANSION_BUDGET));
    assert!(stats.macro_calls_over_budget > 0);
    assert!(records.1.iter().all(|(path, _)| path == "twice"), "each refusal names the macro");
    assert!(records.1.contains(&(String::from("twice"), Refused::Bound(crate::Bound::Budget))));
}

/// Every range of a body whose expansions are longer than its item reads its own bytes through
/// the view, a node an expansion made sits at the call it came from, and a range of another
/// record or a record opened with another text is refused (rule 76: no reader slices a text).
/// `format_args!` whose template is a `concat!` or `stringify!` call: the expander expands the
/// template first and gives `builtin # format_args("..", ..)`, lowered as the same node.
#[test]
fn a_format_template_made_by_a_macro_is_one_node() {
    let l = expanding(&[], "fn f(x: u32) { format_args!(concat!(\"a\", \"{}\"), x); }");
    let dump = dump_of(&l);
    assert!(dump.contains("(format-args \"a{}\""), "{dump}");
    assert!(dump.contains("(arg x@p0)") || dump.contains("x@p0"), "{dump}");
    assert_eq!(l.view().unhandled().count(), 0, "{dump}");
    let l = expanding(&[], "fn f() { format_args!(stringify!(a b)); }");
    let dump = dump_of(&l);
    assert!(dump.contains("(format-args \"a b\""), "{dump}");
}

/// `format_args!` whose template invokes a user `macro_rules!` (`csi!`) that itself expands to
/// `concat!(..)`, plus a multi-level chain (`concat!(row_select!(), " tail")` ->
/// `row_select!()` -> `concat!("SELECT ", vouched_through!(), " AS v")` -> `"CASE"`).
#[test]
fn a_format_template_nested_macro_rules_chain_expands_eagerly() {
    const CSI: (&str, &str) = ("csi", "($($l:expr),*) => { concat!(\"\\x1B[\", $($l),*) }");
    const ROW_SELECT: (&str, &str) = ("row_select", "() => { concat!(\"SELECT \", vouched_through!(), \" AS v\") }");
    const VOUCHED: (&str, &str) = ("vouched_through", "() => { \"CASE\" }");
    const LOOP_M: (&str, &str) = ("loop_m", "() => { loop_m!() }");

    let l = expanding(&[CSI], "fn f(a: u32, b: u32) { format_args!(csi!(\"{};{}H\"), a, b); }");
    let dump = dump_of(&l);
    assert!(dump.contains(r#"(format-args "\\u{1b}[{};{}H""#), "{dump}");
    assert_eq!(l.view().unhandled().count(), 0, "{dump}");

    let l = expanding(
        &[ROW_SELECT, VOUCHED],
        "fn f() { format_args!(concat!(row_select!(), \" tail\"), X = 1u32); }",
    );
    let dump = dump_of(&l);
    assert!(dump.contains("(format-args \"SELECT CASE AS v tail\""), "{dump}");
    assert_eq!(l.view().unhandled().count(), 0, "{dump}");

    // Negative control: an infinite macro_rules! loop inside an eager builtin hits `EAGER_DEPTH`
    // cleanly without looping forever or panicking.
    let alloc = blaze_own::testing::heap().alloc();
    let mut expander = by_name(&[Def { name: LOOP_M.0, body: LOOP_M.1, macro2: false, external: false }]);
    let l = lower_body_expanding(
        "fn f() -> &'static str { concat!(loop_m!()) }",
        Edition::E2021,
        &mut Unix,
        &mut crate::NoModule,
        &mut expander,
        alloc,
    )
    .unwrap_or_else(|need| panic!("needs {:?}", need.atoms));
    assert_eq!(l.view().unhandled().count(), 1);
    assert_eq!(expander.findings().len(), 1, "{:?}", expander.findings());
    assert!(
        matches!(
            expander.findings()[0].why,
            crate::by_name::NotExpanded::Failed(crate::by_name::Failure::EagerAgain { depth }) if depth == crate::by_name::EAGER_DEPTH
        ),
        "expected EagerAgain at EAGER_DEPTH, got: {:?}",
        expander.findings()[0]
    );
}

/// `unreachable!("m")` in edition 2021: a placeholder whose argument is another
/// `format_args!`, as core's `unreachable_2021` writes it.
#[test]
fn a_format_argument_may_be_a_format_call() {
    const UNREACHABLE: (&str, &str) = (
        "unreachable_2021",
        "($($t:tt)+) => { panic_2021!(\"internal error: entered unreachable code: {}\", $crate::format_args!($($t)+)) }",
    );
    const PANIC: (&str, &str) = ("panic_2021", "($($t:tt)+) => {{ $crate::const_format_args!($($t)+) }}");
    let l = expanding(&[UNREACHABLE, PANIC], "fn f() { unreachable_2021!(\"m\"); }");
    let dump = dump_of(&l);
    struct Infer;
    impl crate::typeck::Types for Infer {
        fn ty(
            &mut self,
            _: &View<'_>,
            _: TypeId,
            tys: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            tys.intern(blaze_typeck::PNode::Infer).map_err(crate::typeck::Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, crate::typeck::Refused> {
            Ok(0)
        }
    }
    let mut tys = blaze_typeck::PortableTys::new_in(blaze_own::testing::heap().alloc());
    let converted = crate::typeck::to_typeck(&l.view(), blaze_typeck::ItemKey(0), &mut tys, &mut Infer, blaze_own::testing::heap().alloc());
    assert!(converted.is_ok(), "{:?}\n{dump}", converted.err());
}

/// The body converted to the checker's form, every type left to inference: `Ok`, or the
/// refusal and the dump.
fn converts(l: &Lowered<'_, '_>) -> Result<(), String> {
    struct Infer;
    impl crate::typeck::Types for Infer {
        fn ty(
            &mut self,
            _: &View<'_>,
            _: TypeId,
            tys: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            tys.intern(blaze_typeck::PNode::Infer).map_err(crate::typeck::Refused::Check)
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, crate::typeck::Refused> {
            Ok(0)
        }
    }
    let v = l.view();
    let unhandled: StdVec<_> = v.unhandled().collect();
    if !unhandled.is_empty() || !v.diags.is_empty() {
        return Err(format!("unhandled {unhandled:?}, diagnostics {:?}\n{}", v.diags, dump_of(l)));
    }
    let mut tys = blaze_typeck::PortableTys::new_in(blaze_own::testing::heap().alloc());
    match crate::typeck::to_typeck(&v, blaze_typeck::ItemKey(0), &mut tys, &mut Infer, blaze_own::testing::heap().alloc()) {
        Ok(_) => Ok(()),
        Err(e) => Err(format!("{e:?}\n{}", dump_of(l))),
    }
}

// core's macros the hosted hello's bodies call, as the pinned nightly's `core` writes them.
const CORE_DEBUG_ASSERT: Def<'static> = Def {
    name: "debug_assert",
    body: "($($arg:tt)*) => { if $crate::cfg!(debug_assertions) { $crate::assert!($($arg)*); } };",
    macro2: false,
    external: false,
};
const CORE_WRITE: Def<'static> = Def {
    name: "write",
    body: "($dst:expr, $($arg:tt)*) => { $dst.write_fmt($crate::format_args!($($arg)*)) };
           ($($arg:tt)*) => { compile_error!(\"requires a destination and format arguments\") };",
    macro2: false,
    external: false,
};
const CORE_CONST_EVAL_SELECT: Def<'static> = Def {
    name: "const_eval_select",
    body: "(
        @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty = $val:expr),* $(,)? } $( -> $ret:ty )? :
        if const
            $(#[$compiletime_attr:meta])* $compiletime:block
        else
            $(#[$runtime_attr:meta])* $runtime:block
    ) => {{
        #[inline]
        $(#[$runtime_attr])*
        fn runtime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
            $runtime
        }

        #[inline]
        $(#[$compiletime_attr])*
        const fn compiletime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
            $(let _ = $arg;)*

            $compiletime
        }

        const_eval_select(($($val,)*), compiletime, runtime)
    }},
    (
        @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty),* $(,)? } $( -> $ret:ty )? :
        if const
            $(#[$compiletime_attr:meta])* $compiletime:block
        else
            $(#[$runtime_attr:meta])* $runtime:block
    ) => {
        $crate::intrinsics::const_eval_select!(
            @capture$([$($binders)*])? { $($arg : $ty = $arg),* } $(-> $ret)? :
            if const
                $(#[$compiletime_attr])* $compiletime
            else
                $(#[$runtime_attr])* $runtime
        )
    },",
    macro2: true,
    external: false,
};
const CORE_PANIC_2021: Def<'static> =
    Def { name: "panic_2021", body: "($($t:tt)+) => {{ $crate::const_format_args!($($t)+) }}", macro2: false, external: false };

/// The hosted hello's census: `<*const T>::is_null` (core const_ptr.rs:26) calls core's
/// `macro const_eval_select`, a `macro` (2.0) whose second arm calls the first through
/// `$crate::intrinsics::`; it expands to a block of two local `fn`s (`runtime`, `compiletime`)
/// and a call of the `const_eval_select` intrinsic, which the evaluator answers with the const
/// arm and built code with the runtime arm: nothing of it is special to expansion.
#[test]
fn core_is_null_expands_its_const_eval_select() {
    let text = "pub const fn is_null(self) -> bool {
        let ptr = self as *const u8;
        const_eval_select!(
            @capture { ptr: *const u8 } -> bool:
            if const #[rustc_allow_const_fn_unstable(const_raw_ptr_comparison)] {
                match (ptr).guaranteed_eq(null_mut()) {
                    Some(res) => res,
                    None => panic!(\"null-ness of this pointer cannot be determined in const context\"),
                }
            } else {
                ptr.addr() == 0
            }
        )
    }";
    let l = expanding_defs(&[CORE_CONST_EVAL_SELECT, CORE_PANIC_2021], text);
    let dump = dump_of(&l);
    assert!(dump.contains("(call (path const_eval_select) (tuple ptr@p"), "{dump}");
    converts(&l).unwrap();
}

/// `Io::hosted` (bstd io.rs:678) calls `debug_assert!`: `if cfg!(debug_assertions) {
/// assert!(..); }`, `cfg!` answered by the host's cfg set.
#[test]
fn bstd_io_hosted_expands_its_debug_assert() {
    let text = "pub(crate) fn hosted(offers: Offers, limits: Limits) -> Io {
        debug_assert!(!offers.host, \"a hosted world has no host facts to offer\");
        Io { reach: Reach::Hosted, offers, limits, plant: Plant::None }
    }";
    let l = expanding_defs(&[CORE_DEBUG_ASSERT, CORE_PANIC_2021], text);
    let dump = dump_of(&l);
    assert!(dump.contains("(if (lit false)"), "{dump}");
    converts(&l).unwrap();
}

/// `<Result<T, E> as Outcome>::status` (bstd entry.rs:87) calls `write!(said, "{error}")`:
/// `said.write_fmt(format_args!("{error}"))`, its argument captured.
#[test]
fn bstd_outcome_status_expands_its_write() {
    let text = "fn status<W: fmt::Write + ?Sized>(self, said: &mut W) -> Status {
        match self {
            Ok(value) => value.status(said),
            Err(error) => {
                let _ = write!(said, \"{error}\");
                Status::FAILED
            }
        }
    }";
    let l = expanding_defs(&[CORE_WRITE], text);
    let dump = dump_of(&l);
    assert!(dump.contains("(method said@p1 write_fmt (format-args \"{error}\" {0:} (captured error error@p4))"), "{dump}");
    converts(&l).unwrap();
}

/// What [`crate::lower_file`] gave for each item: its text, which record, and that record's
/// dump with its unhandled rows, diagnostics and conversion.
#[derive(Default)]
struct Records(StdVec<(String, crate::What, String)>, StdVec<(String, Refused)>);

impl crate::Sink for Records {
    fn record(&mut self, item: &crate::ItemRef<'_>, what: crate::What, _: ContentId, outcome: crate::Outcome<'_, '_>) {
        let crate::Outcome::Record { view, .. } = outcome else { panic!("{}: needs cfg", item.item_text()) };
        let mut out = String::new();
        crate::dump::dump(&view, blaze_own::testing::heap().alloc(), &mut out).expect("a String takes every write");
        let unhandled: StdVec<_> = view.unhandled().collect();
        if !(unhandled.is_empty() && view.diags.is_empty()) {
            out = format!("UNCLEAN {unhandled:?} {:?}\n{out}", view.diags);
        }
        // A body word keeps `$crate` as written, its crate in its mark (token-mark-1,
        // blaze-expand's `body_words`): the text and the dump are compared as they are.
        self.0.push((String::from(item.item_text()), what, out));
    }

    fn refused(&mut self, _: &crate::ItemRef<'_>, refusal: crate::Refusal<'_>) {
        self.1.push((String::from(refusal.path), refusal.why));
    }
}

/// bstd's `Placement` (cx.rs) and `Reach` (io.rs), each `#[derive(Clone)]`: the driver reads
/// the derive list, blaze-expand writes the impl the Reference specifies (a `match` of `self`,
/// each variant's fields cloned through `Clone::clone`, a unit variant made again), and the
/// impl is lowered as an item of its own, its `clone` a body.
#[test]
fn a_derive_clone_is_an_impl_lowered_with_its_item() {
    let text = "/// Where a context's task placement is held.
#[derive(Clone)]
enum Placement {
    /// Shared by the task's contexts.
    Task(Rc<Placed>),
    HostedRoot,
}

#[derive(Clone)]
enum Reach {
    Shared { world: Arc<Lock<World>>, env: Vars, args: ArgList },
    Hosted,
}
";
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_unsupported, stats.macro_calls_failed), (2, 0, 0));
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    let impl_of = |ty: &str| {
        records
            .0
            .iter()
            .find(|(t, w, d)| {
                *w == crate::What::Signature
                    && d.starts_with("(sig IMPL (attrs #[automatically_derived])")
                    && d.contains(&format!("(trait (path $crate clone Clone)) (self (path {ty})))"))
                    && t.contains("impl $crate :: clone :: Clone for")
            })
            .unwrap_or_else(|| panic!("no `impl Clone for {ty}` among {:#?}", records.0))
    };
    impl_of("Placement");
    impl_of("Reach");
    let bodies: StdVec<&String> =
        records.0.iter().filter(|(t, w, _)| *w == crate::What::Body && t.contains("fn clone")).map(|(_, _, d)| d).collect();
    assert_eq!(bodies.len(), 2, "{:#?}", records.0);
    let placement = bodies.iter().find(|d| d.contains("Task")).expect("Placement's clone");
    assert!(
        placement.contains(
            "(match self@p0 (arm (tuple-struct (path Placement Task) f0_self@p1) (call (path Placement Task) (call (path $crate clone Clone clone) f0_self@p1))) (arm (path Placement HostedRoot) (path Placement HostedRoot)))"
        ),
        "{placement}"
    );
    let reach = bodies.iter().find(|d| d.contains("Shared")).expect("Reach's clone");
    for field in ["world", "env", "args"] {
        assert!(reach.contains(field), "{field}: {reach}");
    }
}

/// The hosted hello's entry: `#[bstd::main]` is bstd's `macro_rules! main` (blaze-std
/// entry.rs), an `attr()` arm. On `fn main(cx: &Cx, out: Out)` (D104: a grant by name) it makes the process's
/// `main() -> Exit`, holding the written `main`, the `MANIFEST` static, and
/// `bstd_hosted_start` with its local `hosted`: every one an item lowered from the
/// expansion's words, its bodies clean.
#[test]
fn bstd_main_makes_the_hosted_entry() {
    const BSTD_MAIN: &str = "attr() (
        $(#[$meta:meta])*
        $vis:vis fn main($cx:tt : $cxty:ty $(, $name:tt : $ty:ty)* $(,)?) $(-> $returns:ty)? $body:block
    ) => {
        $(#[$meta])*
        $vis fn main() -> $crate::entry::Exit {
            fn main($cx: $cxty $(, $name: $ty)*) $(-> $returns)? $body
            static MANIFEST: $crate::grant::Manifest = $crate::grant::Manifest::new(&[
                $( $crate::grant::Param::new(stringify!($name), <$ty as $crate::grant::Grant>::KIND) ),*
            ]);
            #[unsafe(no_mangle)]
            pub extern \"C\" fn bstd_hosted_start(table: *const $crate::wire::HostTable) -> i32 {
                fn hosted(cx: &$crate::Cx, io: $crate::Io) -> $crate::entry::Status {
                    let ran = main(cx $(, match $crate::guest::grant::<$ty>(&io, stringify!($name)) {
                        ::core::option::Option::Some(granted) => granted,
                        ::core::option::Option::None => return $crate::entry::Status::REFUSED,
                    })*);
                    $crate::guest::finish(&io, ran)
                }
                $crate::guest::start(table, hosted)
            }
            $crate::entry::launch(&MANIFEST, $crate::launch_body!(main; $($name : $ty),*))
        }
    };";
    const LAUNCH_BODY: &str = "($main:ident; $($name:tt : $ty:ty),*) => {
        |given: &mut $crate::grant::Given<'_>| {
            $( given.check::<$ty>(stringify!($name)); )*
            let filled = given.filled()?;
            ::core::result::Result::Ok($main(filled.cx() $(, filled.make::<$ty>(stringify!($name)))*))
        }
    };";
    let text = "#[bstd::main]
pub fn main(cx: &Cx, out: Out) -> Result<(), Error> {
    out.line(cx, \"Hello, world!\")?;
    Ok(())
}
";
    let mut rules: StdVec<(&'static str, Prepared<'static>)> = StdVec::new();
    for (name, body) in [("main", BSTD_MAIN), ("launch_body", LAUNCH_BODY)] {
        let stream = lex(body, Edition::E2024, blaze_own::testing::heap().alloc()).expect("the rules lex");
        let def: &'static MacroDefinition<'static> = Box::leak(Box::new(MacroDefinition::rules(stream, at())));
        rules.push((name, prepare(def).expect("the rules compile")));
    }
    let rules: &'static [(&'static str, Prepared<'static>)] = Box::leak(rules.into_boxed_slice());
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_failed), (1, 0), "{:#?}", records.0);
    let sig = |head: &str| {
        records
            .0
            .iter()
            .any(|(_, w, d)| *w == crate::What::Signature && d.starts_with(head))
    };
    assert!(sig("(sig FN main (ty (path $crate entry Exit)))") || records.0.iter().any(|(_, _, d)| d.contains("(sig FN main") && d.contains("(path $crate entry Exit)")), "{:#?}", records.0);
    assert!(records.0.iter().any(|(_, _, d)| d.contains("(sig FN bstd_hosted_start")), "{:#?}", records.0);
    // The written `main`, `hosted` and the process's `main`, each a body.
    let bodies: StdVec<&String> = records.0.iter().filter(|(_, w, _)| *w == crate::What::Body).map(|(_, _, d)| d).collect();
    assert!(bodies.iter().any(|d| d.contains("line") && d.contains("\"Hello, world!\"")), "{bodies:#?}");
    assert!(bodies.iter().any(|d| d.contains("(path $crate guest finish)")), "{bodies:#?}");
    assert!(bodies.iter().any(|d| d.contains("(path $crate entry launch)")), "{bodies:#?}");
}

#[test]
fn a_node_ending_in_a_call_has_a_site_to_the_calls_end() {
    // tempo's census: 379 bodies refused "text Malformed" at `.map_err(|e| format!(..))`, an
    // item node whose last child is a call's expansion.
    let text = "fn f() -> u32 { let g = |e: u32| double!(e); 1 + double!(2) }";
    let l = expanding(&[DOUBLE], text);
    let v = l.view();
    let mut sites: StdVec<&str> = StdVec::new();
    for i in 0..v.exprs.len() as u32 {
        let r = v.expr_range(ExprId(i)).expect("each expression has a range");
        let site = v.site(r).expect("each range has a place in the item");
        sites.push(&text[site.start as usize..site.end as usize]);
    }
    assert!(sites.contains(&"|e: u32| double!(e)"), "{sites:?}");
    assert!(sites.contains(&"1 + double!(2)"), "{sites:?}");
}

#[test]
fn an_expanded_bodys_ranges_read_their_own_bytes() {
    let long = ("long", "() => { 1000001 + 2000002 + double!(3000003) + 4000004 }");
    let text = "fn f() -> u32 { long!() }";
    let l = expanding(&[DOUBLE, long], text);
    let v = l.view();
    assert!(v.expanded().len() > text.len(), "the expansions outgrow the item");
    let mut lits: StdVec<&str> = StdVec::new();
    for i in 0..v.exprs.len() as u32 {
        let r = v.expr_range(ExprId(i)).expect("each expression has a range");
        let s = v.text_at(r).expect("each range is a text of the record");
        let site = v.site(r).expect("each range has a place in the item");
        let at = &text[site.start as usize..site.end as usize];
        if r.in_expansion() {
            assert!(at.starts_with("long!"), "a made node sits at the outermost call: {at:?} for {s:?}");
        } else {
            assert_eq!(at, s, "an item node is at its own text");
        }
        if matches!(v.expr(ExprId(i)), Ok(Expr::Lit(_))) {
            lits.push(s);
        }
    }
    lits.sort_unstable();
    assert_eq!(lits, ["1000001", "2", "2000002", "3000003", "4000004"]);
    // The same range through another record's view: refused, not read as its own.
    let other_text = "fn ff() -> u32 { long!() }";
    let other = expanding(&[DOUBLE, long], other_text);
    let r = v.expr_range(ExprId(0)).expect("a range");
    assert!(matches!(other.view().text_at(r), Err(crate::TextAt::OtherView(_))));
    // A record opened with a text other than its own: refused once, at the open.
    let record = l.columns.to_record(blaze_own::testing::heap().alloc());
    assert!(matches!(crate::open(&record, other_text), Err(crate::Open::ItemText { .. })));
    let reopened = crate::open(&record, text).expect("the record opens with its own text");
    let r = reopened.expr_range(ExprId(0)).expect("a range");
    assert_eq!(reopened.text_at(r), v.text_at(v.expr_range(ExprId(0)).expect("a range")));
}

/// The language's derives, every one bstd and blaze-core use, on the four shapes the Reference
/// names (a struct, a tuple struct, an enum with data and a `#[default]` unit variant, a
/// generic struct): each expands to its impl, lowered clean with its methods' bodies.
const SHAPES: &str = "
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct S { a: u8, b: u16 }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct T(u8, u16);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum E { A(u8), B { x: u16 }, #[default] C }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct G<X> { a: X }
";

fn derived(text: &str) -> (crate::FileStats, Records) {
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    (stats, records)
}

/// A resolver whose every answer is one planted refusal.
struct Planted(crate::by_name::NoMacro<'static>);

impl<'d> crate::by_name::MacroNames<'d> for Planted {
    fn resolve<'a>(
        &self,
        _: &str,
        _: crate::by_name::PathAt,
        _: blaze_expand::ProcKind,
        _: Alloc<'a>,
    ) -> Result<crate::by_name::Resolved<'d, 'a>, crate::by_name::NoMacro<'a>>
    where
        'd: 'a,
    {
        Err(self.0)
    }
}

/// `text`'s items lowered with every path resolved to `no`.
fn planted(no: crate::by_name::NoMacro<'static>, text: &str) -> (crate::FileStats, Records) {
    let names: &'static Planted = Box::leak(Box::new(Planted(no)));
    let alloc: Alloc<'static> = blaze_own::testing::heap().alloc();
    let mut expander = ByName::with_names(names, Host, alloc);
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, alloc);
    (stats, records)
}

/// A derive or an attribute whose path the resolver could not read is a typed refusal handed
/// to the sink, never the item lowered without the derive's impl (or with the attribute read
/// as inert) and a counter bumped: a step over records not held yet is a Need
/// (`Refused::is_need`), another refusal names its cause, and only a path found to name
/// nothing is `Unsupported` (an inert attribute's item is lowered).
/// CONTROLS: in by_name.rs `derive`, put back `Err(_) => return Expansion::Unsupported`: the
/// Need and Path asserts fail; in by_name.rs `attr`, put back `let Ok(resolved) = .. else {
/// return Expansion::Unsupported }`: the attribute's item is lowered and its assert fails; in
/// driver.rs `queue_expansion`, make the `Unsupported` arm bump the stat only: `records.1` of
/// the not-found derive is empty and its assert fails.
#[test]
fn an_unresolved_derive_or_attribute_is_a_refusal_naming_why() {
    use blaze_scope::names::{PathError, Unheld, Why as PathWhy};
    use blaze_scope::resolve::MacroDefError;
    use crate::by_name::NoMacro;
    let derive = "#[derive(Later)]\nstruct S { a: u8 }\n";
    let module = blaze_id::ItemKey(ContentId([3; 32]));
    let not_read = PathError { module, at: 0, why: PathWhy::NotRead { module, layer: Unheld::Step } };
    let (stats, records) = planted(NoMacro::Names(MacroDefError::Path(not_read)), derive);
    assert_eq!(records.1, [(String::from("Later"), Refused::Unresolved(Unresolved::Need(not_read)))]);
    assert!(records.1[0].1.is_need());
    assert_eq!((stats.needs, stats.macro_calls_unsupported, stats.macro_calls_failed), (1, 0, 0), "{stats:#?}");

    let private = PathError { module, at: 0, why: PathWhy::Private };
    let (stats, records) = planted(NoMacro::Names(MacroDefError::Path(private)), derive);
    assert_eq!(records.1, [(String::from("Later"), Refused::Unresolved(Unresolved::Path(private)))]);
    assert_eq!((stats.needs, stats.macro_calls_failed), (0, 1), "{stats:#?}");

    let not_found = PathError { module, at: 0, why: PathWhy::NotFound };
    let (stats, records) = planted(NoMacro::Names(MacroDefError::Path(not_found)), derive);
    assert_eq!(records.1, [(String::from("Later"), Refused::Unsupported)]);
    assert_eq!(stats.macro_calls_unsupported, 1, "{stats:#?}");

    // An attribute whose path did not resolve takes the item: nothing of it is lowered.
    let attr = "#[later]\nfn f() {}\n";
    let (_, records) = planted(NoMacro::Names(MacroDefError::Path(private)), attr);
    assert_eq!(records.1, [(String::from("later"), Refused::Unresolved(Unresolved::Path(private)))]);
    assert!(!records.0.iter().any(|(t, _, _)| t.contains("fn f")), "the item is lowered as if its attribute were inert: {:#?}", records.0);
    // An attribute found to name no macro is inert: the item is lowered, nothing refused.
    let (_, records) = planted(NoMacro::Names(MacroDefError::Path(not_found)), attr);
    assert!(records.1.is_empty(), "{:#?}", records.1);
    assert!(records.0.iter().any(|(t, _, _)| t.contains("fn f")), "{:#?}", records.0);
}

/// `#[cfg_attr(pred, derive(..))]` runs its derives when `pred` holds under the unit's cfg set
/// (here `unix`), and none when it does not; a nested `cfg_attr` too.
#[test]
fn a_cfg_attr_derive_runs_under_the_cfg_set() {
    let text = "
#[cfg_attr(unix, derive(Clone))]
#[cfg_attr(windows, derive(Debug))]
#[cfg_attr(all(), cfg_attr(unix, derive(PartialEq)))]
struct S { a: u8 }
";
    let (stats, records) = derived(text);
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_unsupported, stats.macro_calls_failed), (2, 0, 0));
    let heads: StdVec<&str> = records
        .0
        .iter()
        .filter(|(_, w, _)| *w == crate::What::Signature)
        .filter_map(|(t, _, _)| t.strip_prefix("# [ automatically_derived ] impl "))
        .map(|t| t.split(" {").next().unwrap_or(t).trim_end())
        .collect();
    let mut heads = heads;
    heads.sort_unstable();
    assert_eq!(
        heads,
        ["$crate :: clone :: Clone for S", "$crate :: cmp :: PartialEq for S", "$crate :: marker :: StructuralPartialEq for S"]
    );
}

/// A derive sees its item as rustc hands it over: a field or variant whose `#[cfg]` is false
/// is gone, a `cfg_attr` that holds leaves its attribute, and no `#[derive]` is left: `Debug`
/// names only what is left.
#[test]
fn a_derive_sees_its_item_cfg_stripped() {
    let text = "
#[derive(Debug)]
#[cfg_attr(unix, derive(Clone))]
struct S {
    a: u8,
    #[cfg(windows)]
    gone: u16,
    #[cfg_attr(unix, serde(rename = \"bee\"))]
    #[cfg(unix)]
    b: u32,
}

#[derive(Debug)]
enum E {
    #[cfg(windows)]
    Gone(u8),
    Kept { #[cfg(windows)] x: u8, y: u8 },
}
";
    let (stats, records) = derived(text);
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_unsupported, stats.macro_calls_failed), (3, 0, 0));
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    let fmt = |of: &str| {
        records
            .0
            .iter()
            .find(|(t, w, _)| *w == crate::What::Body && t.starts_with("fn fmt") && t.contains(of))
            .map(|(t, _, _)| t.clone())
            .unwrap_or_else(|| panic!("no fmt of {of}: {:#?}", records.0))
    };
    let s = fmt("\"S\"");
    assert!(s.contains("S { a : a_self , b : b_self , }"), "{s}");
    assert!(!s.contains("gone"), "{s}");
    let e = fmt("E :: Kept");
    assert!(e.contains("E :: Kept { y : y_self , }"), "{e}");
    assert!(!e.contains("Gone") && !e.contains("x_self"), "{e}");
    // Clone (from the `cfg_attr`) sees the same item: two fields.
    let clone = records
        .0
        .iter()
        .find(|(t, w, _)| *w == crate::What::Body && t.contains("fn clone"))
        .map(|(t, _, _)| t.clone())
        .expect("S's clone");
    assert!(clone.contains("S { a : a_self , b : b_self , }") && !clone.contains("gone"), "{clone}");
}

/// Each derive's impl header as the Reference specifies it: no bound on a type without
/// parameters, and on `G<X>` the bound `X: Trait` added per type parameter. `PartialEq` also
/// makes `StructuralPartialEq`, unbounded.
#[test]
fn every_builtin_derive_is_its_impl_on_each_shape() {
    let (stats, records) = derived(SHAPES);
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_unsupported, stats.macro_calls_failed), (36, 0, 0));
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    let heads: StdVec<&str> = records
        .0
        .iter()
        .filter(|(_, w, _)| *w == crate::What::Signature)
        .filter_map(|(t, _, _)| t.strip_prefix("# [ automatically_derived ] impl "))
        .map(|t| t.split(" {").next().unwrap_or(t).trim_end())
        .collect();
    let traits = [
        "$crate :: clone :: Clone",
        "$crate :: marker :: Copy",
        "$crate :: fmt :: Debug",
        "$crate :: default :: Default",
        "$crate :: cmp :: PartialEq",
        "$crate :: cmp :: Eq",
        "$crate :: cmp :: PartialOrd",
        "$crate :: cmp :: Ord",
        "$crate :: hash :: Hash",
    ];
    let mut want: StdVec<String> = StdVec::new();
    for ty in ["S", "T", "E"] {
        want.extend(traits.iter().map(|tr| format!("{tr} for {ty}")));
        want.push(format!("$crate :: marker :: StructuralPartialEq for {ty}"));
    }
    want.extend(traits.iter().map(|tr| format!("< X : {tr} , > {tr} for G < X , >")));
    want.push(String::from("< X , > $crate :: marker :: StructuralPartialEq for G < X , >"));
    let mut got: StdVec<String> = heads.iter().map(|h| String::from(*h)).collect();
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want);

    // Bodies, one per derive, across the shapes: the item's text as the derive writes it.
    let body = |start: &str, of: &str| {
        let hit: StdVec<&String> = records
            .0
            .iter()
            .filter(|(t, w, _)| *w == crate::What::Body && t.starts_with(start) && t.contains(of))
            .map(|(t, _, _)| t)
            .collect();
        assert_eq!(hit.len(), 1, "{start} … {of}: {:#?}", records.0);
        hit[0].clone()
    };
    // Clone of a Copy type without parameters is `*self` behind field asserts; with a type
    // parameter, field by field.
    assert_eq!(
        body("# [ inline ] fn clone", "G {"),
        "# [ inline ] fn clone ( & self ) -> Self { match self { G { a : a_self , } => G { a : $crate :: clone :: Clone :: clone ( a_self ) , } , } }"
    );
    let star = "# [ inline ] fn clone ( & self ) -> Self { let _ : $crate :: clone :: AssertParamIsClone < u8 >; let _ : $crate :: clone :: AssertParamIsClone < u16 >; * self }";
    assert_eq!(records.0.iter().filter(|(t, w, _)| *w == crate::What::Body && t == star).count(), 3, "S, T and E");
    // Debug: a struct variant through `debug_struct`, a tuple one through `debug_tuple`, a
    // unit one written.
    let debug = body("fn fmt", "E :: C");
    for part in [
        "E :: A ( f0_self , ) => { let mut ra_expand_builder = $crate :: fmt :: Formatter :: debug_tuple ( f , \"A\" ) ;",
        "$crate :: fmt :: DebugStruct :: field ( & mut ra_expand_builder , \"x\" , & x_self ) ;",
        "E :: C => $crate :: fmt :: Formatter :: write_str ( f , \"C\" ) ,",
    ] {
        assert!(debug.contains(part), "{part}: {debug}");
    }
    // Default: the `#[default]` variant; each field's default.
    assert_eq!(body("fn default", "E :: C"), "fn default ( ) -> Self { E :: C }");
    assert_eq!(
        body("fn default", "T ("),
        "fn default ( ) -> Self { T ( $crate :: default :: Default :: default ( ) , $crate :: default :: Default :: default ( ) , ) }"
    );
    // PartialEq on an enum: the discriminants first, then the fields of the same variant.
    let eq = body("fn eq", "E :: A");
    assert!(eq.contains("__self_discr == __arg1_discr && match ( self , other ) {"), "{eq}");
    assert!(eq.contains("_unused => true }"), "{eq}");
    // PartialOrd on a struct: lexicographic over fields, the first unequal answer returned.
    let partial_cmp = body("fn partial_cmp", "S {");
    assert!(
        partial_cmp.contains(
            "match $crate :: cmp :: PartialOrd :: partial_cmp ( & a_self , & a_other ) { $crate :: option :: Option :: Some ( $crate :: cmp :: Ordering :: Equal ) => { match $crate :: cmp :: PartialOrd :: partial_cmp ( & b_self , & b_other )"
        ),
        "{partial_cmp}"
    );
    // Ord on an enum: the discriminants' order, then the fields.
    let cmp = body("fn cmp", "E :: A");
    assert!(cmp.starts_with("fn cmp ( & self , other : & Self ) -> $crate :: cmp :: Ordering { match $crate :: cmp :: Ord :: cmp ( & $crate :: intrinsics :: discriminant_value ( self ) , & $crate :: intrinsics :: discriminant_value ( other ) )"), "{cmp}");
    // Hash on a tuple struct: each field in order.
    assert_eq!(
        body("fn hash", "T ("),
        "fn hash < __H : $crate :: hash :: Hasher > ( & self , ra_expand_state : & mut __H ) { match self { T ( f0_self , f1_self , ) => { $crate :: hash :: Hash :: hash ( f0_self , ra_expand_state ) ; $crate :: hash :: Hash :: hash ( f1_self , ra_expand_state ) ; } , } }"
    );
    // Hash on an enum hashes the discriminant first.
    assert!(body("fn hash", "E :: A").contains("{ $crate :: hash :: Hash :: hash ( & $crate :: mem :: discriminant ( self ) , ra_expand_state ) ; match self"));
}

/// Proc macros by the caller's [`crate::by_name::MacroNames`], after [`crate::by_name::Lists`]: `Marker` (a derive), `wrap` (an
/// attribute) and `seven` (function-like), each answered by the host as a wasm module's run
/// would be. Every token is made at the call site, except the attribute's item, passed on.
struct ProcHost;

impl ExpandCx for ProcHost {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Ok(false)
    }
    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Ok(Included::Missing)
    }
    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Ok(Place::Number(1))
    }
    fn run_proc_macro<'a>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        let failed = HostError { ask: HostAsk::ProcMacro, why: HostWhy::Failed };
        let made = |text: &str| -> Result<(TokenStream<'a>, blaze_own::AVec<'a, blaze_expand::TokenOrigin>), HostError> {
            let tokens = lex(text, Edition::E2024, alloc).map_err(|_| failed)?;
            let mut origins = blaze_own::Vec::new_in(alloc);
            origins.extend((0..tokens.len()).map(|_| blaze_expand::TokenOrigin::Made(blaze_expand::Transparency::Transparent)));
            Ok((tokens, origins))
        };
        let (tokens, origins) = match def.proc_name() {
            Some("Marker") => made("impl Marker for S { fn marker(&self) -> u32 { 7 } }")?,
            Some("seven") => made("7")?,
            Some("wrap") => {
                let tokens = call.input.copy_in(0..call.input.len(), alloc).map_err(|_| failed)?;
                let mut origins = blaze_own::Vec::new_in(alloc);
                origins.extend((0..tokens.len() as u32).map(blaze_expand::TokenOrigin::Input));
                (tokens, origins)
            }
            _ => return Err(failed),
        };
        Ok(Produced {
            tokens,
            origins,
            reads: blaze_expand::Reads::new_in(alloc),
            diagnostics: blaze_own::Vec::new_in(alloc),
            text: blaze_own::Vec::new_in(alloc),
        })
    }
}

struct Procs;

impl<'d> crate::by_name::MacroNames<'d> for Procs {
    fn resolve<'a>(
        &self,
        path: &str,
        _: crate::by_name::PathAt,
        kind: blaze_expand::ProcKind,
        alloc: Alloc<'a>,
    ) -> Result<crate::by_name::Resolved<'d, 'a>, crate::by_name::NoMacro<'a>>
    where
        'd: 'a,
    {
        let name = path.rsplit(':').next().ok_or(crate::by_name::NoMacro::NotAPath)?;
        let known = matches!(
            (name, kind),
            ("Marker", blaze_expand::ProcKind::Derive) | ("wrap", blaze_expand::ProcKind::Attr) | ("seven", blaze_expand::ProcKind::FnLike)
        );
        let krate = CrateItemKey(ContentId([2; 32]));
        known
            .then(|| MacroDefinition::proc_macro(krate, kind, name, &[], at(), alloc).ok())
            .flatten()
            .map(crate::by_name::Resolved::Def)
            .ok_or(crate::by_name::NoMacro::NotListed)
    }
}

/// A derive, an attribute and a body's function-like call, each a proc macro the expander
/// resolved through `MacroNames`: the derive's impl and the attribute's item are lowered as
/// items, and the call's `7` is the body's value; a name `MacroNames` does not know stays
/// unsupported.
#[test]
fn proc_macros_by_their_names_expand_into_items_and_bodies() {
    let text = "#[derive(Marker)]
struct S;

#[wrap]
fn f() -> u32 { seven!() }

#[unknown_attr]
fn g() {}
";
    let lists = crate::by_name::Lists { rules: &[], builtin_at: at(), then: Some(&Procs) };
    let mut expander = ByName::with_names(&lists, ProcHost, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_failed), (2, 0), "{stats:#?}");
    assert_eq!(stats.body_calls_expanded, 1, "{stats:#?}");
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    assert!(records.0.iter().any(|(t, _, _)| t.contains("fn marker")), "{:#?}", records.0);
    assert!(records.0.iter().any(|(t, _, d)| t.contains("fn f") && d.contains('7')), "{:#?}", records.0);
}

/// A body's `cfg!` is answered by the cfg set the body is lowered under, the one its `#[cfg]`s
/// get, never by the expander's host. core's `cfg!` (library/core/src/macros/mod.rs): "The
/// syntax given to this macro is the same syntax as the [`cfg`] attribute. `cfg!`, unlike
/// `#[cfg]`, does not remove any code and only evaluates to true or false." The tests' `Host`
/// answers every `cfg!` `false` and the body's set (`Unix`) answers `unix`: the call is `true`.
/// front2's host refuses every `cfg!`: that refusal stopped core's `panic_bounds_check`
/// (`cfg!(panic = "immediate-abort")`) and 665 bodies of core, alloc and bstd.
#[test]
fn a_body_s_cfg_is_answered_by_the_body_s_cfg_set_not_the_host() {
    let l = expanding(&[], "fn f() -> bool { #[cfg(unix)] let a = cfg!(unix); cfg!(any(unix, windows)) && a }");
    let v = l.view();
    assert_eq!(v.unhandled().count(), 0, "{}", dump_of(&l));
    let dump = dump_of(&l);
    assert!(!dump.contains("false"), "a `cfg!` the body's set answers true expanded to `false`:\n{dump}");
    assert!(dump.contains("true"), "{dump}");
}

/// A `panic!` as a match arm: core's `panic_2021` (library/core/src/panic.rs) is
/// `($($t:tt)+) => ({ $crate::panicking::panic_fmt($crate::const_format_args!($($t)+)); })`,
/// a block whose one statement diverges (the Reference, "Block expressions": "the type of the
/// block is the type of the final operand, or `()` if the final operand is omitted"; "Never
/// type": "Expressions of type `!` can be coerced into any other type"). The arm's body is that
/// block, with no tail and one statement, and every node of it has a place: the call's range.
/// bstd's `None => panic!(..)` arms (cx.rs `cancellation`) came to the checker as
/// "DiagWithoutPlace { code: Mismatch, name: None }".
#[test]
fn a_panic_arm_is_its_block_at_the_call_s_range() {
    let panic = ("p", "($($t:tt)+) => ({ stop(format_args!($($t)+)); })");
    let text = "fn f(x: u32) -> u32 { match x { 0 => 1, _ => p!(\"no {x} {}\", x) } }";
    let l = expanding(&[panic], text);
    let v = l.view();
    assert_eq!(v.unhandled().count(), 0, "{}", dump_of(&l));
    let call = text.find("p!(").expect("the call");
    let call = &text[call..call + "p!(\"no {x} {}\", x)".len()];
    let mut arms = 0;
    for i in 0..v.exprs.len() as u32 {
        let Ok(Expr::Match { arms: list, .. }) = v.expr(ExprId(i)) else { continue };
        let rows = v.rows(list).expect("the arms");
        let arm = Arm::decode(rows[1]).expect("an arm");
        let Ok(Expr::Block { stmts, tail, .. }) = v.expr(arm.body) else {
            panic!("the arm is {:?}\n{}", v.expr(arm.body), dump_of(&l))
        };
        assert_eq!((stmts.len, tail), (1, None), "{}", dump_of(&l));
        let site = v.site(v.expr_range(arm.body).expect("a range")).expect("a place");
        assert_eq!(&text[site.start as usize..site.end as usize], call);
        arms += 1;
    }
    assert_eq!(arms, 1);
    // Every node has a place in the item (an empty one is a diagnostic without a place).
    for i in 0..v.exprs.len() as u32 {
        let site = v.site(v.expr_range(ExprId(i)).expect("a range")).expect("a place");
        assert!(site.end > site.start, "expression {i} {:?} has no place: {site:?}\n{}", v.expr(ExprId(i)), dump_of(&l));
    }
    for i in 0..v.pats.len() as u32 {
        let site = v.site(v.pat_range(PatId(i)).expect("a range")).expect("a place");
        assert!(site.end > site.start, "pattern {i} has no place: {site:?}\n{}", dump_of(&l));
    }
}

/// core's `quicksort::inst_partition` (library/core/src/slice/sort/unstable/quicksort.rs:139):
/// a braced `cfg_select!` as the only content of an `if` block, beside an inner `const` item,
/// the one call of core whose `cfg_select!` still reached the host ("Host(HostError { ask:
/// Cfg, why: Refused })"). core's `cfg_select!` doc: "the first arm whose predicate is true
/// expands; `_` matches anything".
#[test]
fn a_braced_cfg_select_in_a_block_is_answered_by_the_body_s_cfg_set() {
    let text = "const fn f() -> u32 {
    const MAX: usize = 96;
    if 1 <= MAX {
        cfg_select! {
            feature = \"optimize_for_size\" => 1,
            _ => 2,
        }
    } else {
        3
    }
}";
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let Ok(l) = lower_body_expanding(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) else { panic!("needs a cfg") };
    let f = expander.findings();
    assert!(f.is_empty(), "{f:#?}\n{}", dump_of(&l));
    assert_eq!(l.view().unhandled().count(), 0, "{}", dump_of(&l));
}

/// core's `cfg_select!` (core/src/macros/mod.rs: "Selects code at compile-time based on `cfg`
/// predicates ... the first arm whose predicate evaluates to true is selected") in item
/// position is answered by the set the file is lowered under, the one answer its `#[cfg]`s get
/// ([`crate::cfg_outcome`]), never by the expander's host: [`Host`] says every predicate is
/// false, `Unix` says `unix` holds, so the `unix` arm's item is the one made.
#[test]
fn an_item_position_cfg_select_is_answered_by_the_file_s_cfg_set() {
    let text = "cfg_select! {
    unix => { fn on_unix() {} }
    _ => { fn elsewhere() {} }
}
";
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let mut records = Records::default();
    let stats = crate::lower_file(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, &mut records, blaze_own::testing::heap().alloc());
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_unsupported, stats.macro_calls_failed), (1, 0, 0));
    let made: StdVec<&String> = records.0.iter().filter(|(_, w, _)| *w == crate::What::Signature).map(|(t, _, _)| t).collect();
    assert!(made.iter().any(|t| t.contains("on_unix")) && !made.iter().any(|t| t.contains("elsewhere")), "{made:#?}");
}

/// std's `current_os_id` (library/std/src/sys/thread/unix.rs:349), cut to two arms: a braced
/// `cfg_select!` that is the fn body's TAIL, its taken arm a block of statements and a tail.
/// core's doc (core/src/macros/mod.rs): "This macro evaluates, at compile-time, a series of
/// `cfg` predicates, selects the first that is true, and emits the code guarded by that
/// predicate. The code guarded by other predicates is not emitted." The Reference, "Macros":
/// "When used as an item or a statement, the MacroInvocationSemi form is used where a semicolon
/// is required at the end when not using curly braces": a braced call ending a block is a
/// statement, so its expansion is statements whose last expression is the block's tail. Read
/// as an expression, `let mut id = 0u64; ..` was a `Syntax` diagnostic over the call (13
/// library fns, "things its lowering did not take"). `Unix` says `unix` holds and
/// `target_os = "linux"` does not, so the linux arm, and its `syntax!` call, never reach the
/// expander (no rules: a call that reached it would be a `NoMacro` finding).
/// Expected: passes; the body's block has 2 statements and the `if` as its tail.
#[test]
fn an_expression_cfg_select_with_a_block_arm_lowers() {
    let text = "fn current_os_id() -> Option<u64> {
    cfg_select! {
        any(target_os = \"linux\") => {
            syntax!(fn g() -> i32;);
            let id: i32 = 1;
            Some(id as u64)
        }
        unix => {
            let mut id = 0u64;
            id += 7;
            if id == 7 { Some(id) } else { None }
        }
        _ => None,
    }
}";
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let Ok(l) = lower_body_expanding(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) else { panic!("needs a cfg") };
    let f = expander.findings();
    assert!(f.is_empty(), "{f:#?}\n{}", dump_of(&l));
    let v = l.view();
    assert_eq!(v.unhandled().count(), 0, "{}", dump_of(&l));
    // The unix arm's statements are the body's own: two statements and the `if` as the tail
    // (an arm read as one expression, or the `_` arm taken, has no statements).
    let mut found = false;
    for i in 0..v.exprs.len() as u32 {
        if let Ok(Expr::Block { stmts, tail: Some(tail), .. }) = v.expr(ExprId(i))
            && stmts.len == 2
            && matches!(v.expr(tail), Ok(Expr::If { .. }))
        {
            found = true;
        }
    }
    assert!(found, "no block of 2 statements and an `if` tail\n{}", dump_of(&l));
}

/// The expanded `panic!` shapes, checked: a diverging block made by a macro is `!` as an arm,
/// as a `-> !` body's statement and as its tail, with no diagnostic (the type checker's
/// `a_macro_block_that_diverges_is_never` is the same shapes written by hand: clean).
#[test]
fn an_expanded_panic_block_checks_as_never() {
    use blaze_typeck::{InferCtx, Needs, Outcome, PortableTys, check};
    struct NoTypes;
    impl crate::typeck::Types for NoTypes {
        fn ty(&mut self, _: &View<'_>, _: crate::form::TypeId, _: &mut PortableTys<'_>) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            Err(crate::typeck::Refused::Form { what: "a written type", range: Default::default() })
        }
        fn const_arg(&mut self, view: &View<'_>, c: ConstIdx, _: &mut blaze_typeck::PortableTys<'_>) -> Result<blaze_typeck::PTy, crate::typeck::Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
        fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, crate::typeck::Refused> {
            Err(crate::typeck::Refused::Form { what: "a repeat length", range: Default::default() })
        }
    }
    let mut fx = blaze_typeck::fixture::Fx::new();
    let (u32_, never) = (fx.u32(), fx.never());
    fx.func("stop", 0, &[], never, StdVec::new());
    let f = fx.func("f", 0, &[u32_], u32_, StdVec::new());
    let g = fx.func("g", 0, &[], never, StdVec::new());
    fx.finish();
    let panic = ("p", "() => ({ stop(); })");
    for (owner, text) in [
        (f, "fn f(x: u32) -> u32 { match x { 0 => 1, _ => p!() } }"),
        (g, "fn g() -> ! { p!(); }"),
        (g, "fn g() -> ! { p!() }"),
    ] {
        let l = expanding(&[panic], text);
        let v = l.view();
        assert_eq!(v.unhandled().count(), 0, "{}", dump_of(&l));
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(alloc);
        let body = match crate::typeck::to_typeck(&v, owner, &mut tys, &mut NoTypes, alloc) {
            Ok(b) => b,
            Err(e) => panic!("to_typeck refused {e:?} in\n{text}"),
        };
        let bv = body.view(tys.view());
        let mut cx = InferCtx::new_in(alloc);
        match check(&bv, &fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => assert!(c.diags.is_empty(), "{text}: {:?}\n{}", c.diags, dump_of(&l)),
            Ok(Outcome::Need(n)) => panic!("{text}: the world missed {:?}", n.questions),
            Err(e) => panic!("{text}: check refused {e:?}\n{}", dump_of(&l)),
        }
    }
}

/// A body call whose path names a macro and whose expansion fails is a finding naming its path
/// and the expansion's own typed error (here the call's `compile_error!` message), never a bare
/// "failed". core's `compile_error!`: "Causes compilation to fail with the given error message
/// when encountered."
#[test]
fn a_failed_body_call_is_a_finding_naming_its_path_and_error() {
    let rules: &'static [(&'static str, Prepared<'static>)] = &[];
    let mut expander = ByName::new(rules, at(), Host, blaze_own::testing::heap().alloc());
    let text = "fn f() { compile_error!(\"no way\") }";
    let Ok(_) = lower_body_expanding(text, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) else { panic!("needs a cfg") };
    let f = expander.findings();
    assert_eq!(f.len(), 1, "{f:#?}");
    assert_eq!(f[0].path.as_str(), "compile_error");
    assert_eq!(format!("{}", f[0].why), "its expansion's error CompileError: `no way`");
}

/// core's built-in `pattern_type!` (library/core/src/pat.rs: "Creates a pattern type.
/// `type Positive = std::pat::pattern_type!(i32 is 1..);`") expands in a body's `let` to the
/// one form `TypeRef::Pat`: its base `u8` and its pattern the range `1..`; core's `NonNull`
/// pattern `!null` (`pattern_type!(*const T is !null)`) to `TyPat::NotNull`. No macro call
/// is left and nothing is counted unhandled.
#[test]
fn a_pattern_type_expands_to_its_one_form() {
    let l = expanding(&[], "fn f() { let a: pattern_type!(u8 is 1..) = x; let b: pattern_type!(*const u8 is !null) = y; }");
    let v = l.view();
    let tys: StdVec<TypeRef> = (0..v.types.len()).map(|i| v.ty(TypeId(i as u32)).expect("a type row")).collect();
    assert!(!tys.iter().any(|t| matches!(t, TypeRef::Macro(_) | TypeRef::Error)), "{tys:?}");
    let pats: StdVec<TypeRef> = tys.iter().copied().filter(|t| matches!(t, TypeRef::Pat { .. })).collect();
    assert_eq!(pats.len(), 2, "{tys:?}");
    match pats[0] {
        TypeRef::Pat { base, pat: TyPat::Of(p) } => {
            assert!(matches!(v.ty(base), Ok(TypeRef::Path(_))), "{:?}", v.ty(base));
            assert!(matches!(v.pat(p), Ok(Pat::Range { lo: Some(_), hi: None, inclusive: false })), "{:?}", v.pat(p));
        }
        other => panic!("{other:?}"),
    }
    match pats[1] {
        TypeRef::Pat { base, pat: TyPat::NotNull } => assert!(matches!(v.ty(base), Ok(TypeRef::Ptr { .. })), "{:?}", v.ty(base)),
        other => panic!("{other:?}"),
    }
}

/// Finite const value-set pattern types (`SemVer is in VERSIONS`, `SemVer is in [V1, V2, V3]`)
/// parse and lower to `TypeRef::Pat { base, pat: TyPat::In(const_idx) }` in both bare type
/// positions (including a function return type before `{ ... }`) and `pattern_type!(...)`.
#[test]
fn const_set_pattern_types_parse_and_lower_to_ty_pat_in() {
    let src = "fn f(x: SemVer is in [V1, V2, V3]) -> SemVer is in VERSIONS { let a: SemVer is in VERSIONS = x; let b: pattern_type!(SemVer is in [V1, V2, V3]) = a; b }";

    // Signature lowering: parameter and return type (`-> SemVer is in VERSIONS { ... }` must not consume the body).
    let sig = crate::lower_signature(src, Edition::E2024, &mut Unix, blaze_own::testing::heap().alloc()).expect("lower signature");
    let sv = sig.view();
    let sig_unhandled: StdVec<_> = sv.unhandled().collect();
    assert!(sig_unhandled.is_empty(), "unhandled {sig_unhandled:?}\n{}", dump_of(&sig));
    let sig_tys: StdVec<TypeRef> = (0..sv.types.len()).map(|i| sv.ty(TypeId(i as u32)).expect("a type row")).collect();
    let sig_pats: StdVec<TypeRef> = sig_tys.iter().copied().filter(|t| matches!(t, TypeRef::Pat { .. })).collect();
    assert_eq!(sig_pats.len(), 2, "{sig_tys:?}");
    for (pat, want) in sig_pats.iter().zip(["[V1, V2, V3]", "VERSIONS"].iter()) {
        match *pat {
            TypeRef::Pat { base, pat: TyPat::In(c) } => {
                assert!(matches!(sv.ty(base), Ok(TypeRef::Path(_))), "{:?}", sv.ty(base));
                let text = sv.text_at(sv.const_range(c).expect("const range")).expect("const text");
                assert_eq!(text, *want);
            }
            other => panic!("expected TyPat::In, got {other:?}"),
        }
    }

    // Body lowering (expanding): bare `SemVer is in VERSIONS` and `pattern_type!(SemVer is in [V1, V2, V3])`.
    let l = expanding(&[], src);
    let v = l.view();
    let unhandled: StdVec<_> = v.unhandled().collect();
    assert!(unhandled.is_empty(), "unhandled {unhandled:?}\n{}", dump_of(&l));
    let tys: StdVec<TypeRef> = (0..v.types.len()).map(|i| v.ty(TypeId(i as u32)).expect("a type row")).collect();
    assert!(!tys.iter().any(|t| matches!(t, TypeRef::Macro(_) | TypeRef::Error)), "{tys:?}");
    let pats: StdVec<TypeRef> = tys.iter().copied().filter(|t| matches!(t, TypeRef::Pat { .. })).collect();
    assert_eq!(pats.len(), 2, "{tys:?}");
    for (pat, want) in pats.iter().zip(["VERSIONS", "[ V1 , V2 , V3 ]"].iter()) {
        match *pat {
            TypeRef::Pat { base, pat: TyPat::In(c) } => {
                assert!(matches!(v.ty(base), Ok(TypeRef::Path(_))), "{:?}", v.ty(base));
                let text = v.text_at(v.const_range(c).expect("const range")).expect("const text");
                assert_eq!(text, *want);
            }
            other => panic!("expected TyPat::In, got {other:?}"),
        }
    }
}

fn label_diags(defs: &[(&'static str, &str)], text: &str) -> StdVec<DiagKind> {
    let l = expanding(defs, text);
    let v = l.view();
    let unhandled: StdVec<_> = v.unhandled().collect();
    assert!(unhandled.is_empty(), "{text}: unhandled {unhandled:?}\n{}", dump_of(&l));
    v.diags().filter_map(Result::ok).map(|d| d.kind).collect()
}

/// A label written at the call site keeps the call site's hygiene through the expansion; one
/// the macro writes does not see the caller's. The Reference, "Macros By Example", Hygiene:
/// "Macros by example have mixed-site hygiene. This means that loop labels, block labels,
/// and local variables are looked up at the macro definition site while other symbols are
/// looked up at the macro invocation site." A label token keeps the site that wrote it: one
/// the caller wrote and passed in is looked up at the caller's. So a `break 'outer` passed in
/// as `$b` is the caller's, and leaves the caller's loop (tempo's `'event_loop: loop {
/// tokio::select! { .. => { break 'event_loop; } } }`); a `break 'outer` in the macro's own
/// body is looked up at the definition, where no loop declares it: `UndeclaredLabel`.
/// The cause: an expansion's `'outer` is two tokens, `'` and `outer`, and one parser word;
/// the word began at the name, so the lowering read the label as `outer`, not `'outer`, and
/// never found the caller's loop. Expected: `test expand_tests::a_callers_label_resolves_through_a_macro ... ok`.
#[test]
fn a_callers_label_resolves_through_a_macro() {
    // (1) Passed in as a block: the caller's label.
    let pass = ("pass", "($b:block) => { $b }");
    let kinds = label_diags(&[pass], "fn f() { 'outer: loop { pass!({ break 'outer; }) } }");
    assert!(kinds.is_empty(), "the caller's `break 'outer` is the caller's: {kinds:?}");
    // Passed through a nested call as an expression, as `tokio::select!` passes `$handle`.
    let outer = ("again", "($e:expr) => { pass!({ $e }) }");
    let kinds = label_diags(&[pass, outer], "fn f() -> u8 { 'outer: loop { again!(break 'outer 1) } }");
    assert!(kinds.is_empty(), "through two expansions: {kinds:?}");
    // (2) Written by the macro: its `'outer` is not the caller's.
    let brk = ("brk", "() => { break 'outer; }");
    let kinds = label_diags(&[brk], "fn f() { 'outer: loop { brk!(); } }");
    assert_eq!(kinds, vec![DiagKind::UndeclaredLabel], "the macro's own `'outer` is hygienic");
    // A macro's own loop and label see each other.
    let spin = ("spin", "() => { 'l: loop { break 'l; } }");
    let kinds = label_diags(&[spin], "fn f() { spin!(); }");
    assert!(kinds.is_empty(), "the macro's label is its own: {kinds:?}");
    // (3) A label passed as `$l:lifetime` and used by the expansion: the caller's.
    let to = ("to", "($l:lifetime) => { break $l; }");
    let kinds = label_diags(&[to], "fn f() { 'outer: loop { to!('outer); } }");
    assert!(kinds.is_empty(), "a `$l:lifetime` is the caller's label: {kinds:?}");
    // And a nested call whose input ends in a lifetime takes the whole `'outer`.
    // (`to!($l);` with its `;`: a statement call, so `to!`'s `break $l;` is read as statements;
    // without it the call is the expansion's tail expression and the `;` in `to!`'s body is
    // not an expression's.)
    let fwd = ("fwd", "($l:lifetime) => { to!($l); }");
    let kinds = label_diags(&[to, fwd], "fn f() { 'outer: loop { fwd!('outer); } }");
    assert!(kinds.is_empty(), "a lifetime at a nested call's end is whole: {kinds:?}");
}

/// `inner!`, a `macro_rules!` that takes an expression after `k:` (as tracing's `callsite2!`
/// takes `kind: $kind:expr`), as a body call and as an item call.
const INNER: (&str, &str) = ("inner", "(k: $k:expr) => { $k }");
const INNER_ITEM: (&str, &str) = ("inner_item", "(k: $k:expr) => { const C: u8 = $k; }");

/// `text`, the copy of an item a macro wrote (front2 locals.rs), its body lowered with `defs`
/// and a mark of the defining crate at each byte of `marked` (where `mark_site::column_of_copy`
/// starts a word's row: a `$crate`'s `$`).
fn expanding_marked<'t>(defs: &[(&'static str, &str)], text: &'t str, marked: &[u32]) -> Lowered<'static, 't> {
    let defs: StdVec<Def> = defs.iter().map(|&(name, body)| Def { name, body, macro2: false, external: false }).collect();
    let mut expander = by_name(&defs);
    let mark = crate::mark_site::TextMark { site: at().site, transparency: blaze_expand::Transparency::SemiOpaque, edition: Edition::E2024, local_inner: false, hygiene: 0 };
    let rows: StdVec<(u32, crate::mark_site::TextMark)> = marked.iter().map(|&at| (at, mark)).collect();
    let column = crate::mark_site::column_of_copy(text, &rows, blaze_own::testing::heap().alloc()).expect("the copy's column writes");
    let column: &'static [u8] = Box::leak(StdVec::from(&column[..]).into_boxed_slice());
    let (column, _) = blaze_expand::origin_column::OriginsRef::open(column).expect("the copy's column opens");
    let marks = crate::mark_site::ItemMarks::of(text, blaze_scope::crate_roots::TextMarks { text, column }).expect("the marks are of the text");
    match crate::lower_body_expanding_marked(marks, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, blaze_own::testing::heap().alloc()) {
        Ok(l) => l,
        Err(need) => panic!("{text}: needs {:?}", need.atoms),
    }
}

/// The unhandled rows' reasons of `l`, and its dump.
fn outcome(l: &Lowered<'_, '_>) -> (StdVec<Why>, String) {
    (l.view().unhandled().map(|u| u.why).collect(), dump_of(l))
}

/// A call written in the copy of an item a macro wrote takes its input with the copy's marks
/// (by_name.rs `ByName::input`, blaze-expand `lex_marked`): the `$crate` the macro wrote is one
/// identifier, `k: $k:expr` matches, and the path stays `$crate`'s. The Reference, "Macros By
/// Example", "Hygiene": `$crate` "refers to the crate defining the macro". The real site:
/// tracing 0.1.44's `event!` writes `static __CALLSITE: .. = $crate::callsite2! { .., kind:
/// $crate::metadata::Kind::EVENT, .. }` in a fn body (tempo t1500: 14 tests NOT RUN, "Binding:
/// `expected expression`"). NEGATIVE TWIN: the same text unmarked, a `$crate` written outside
/// any macro, stays the expansion's error (rustc: "expected expression, found `$`"). CONTROL:
/// the call with no `$crate` lowers clean marked or not. Expected: `test expand_tests::
/// a_copied_items_body_call_reads_its_dollar_crate_by_its_mark ... ok`.
#[test]
fn a_copied_items_body_call_reads_its_dollar_crate_by_its_mark() {
    let text = "fn f() -> u8 { inner!{ k: $crate::K } }";
    let dollar = u32::try_from(text.find("$crate").expect("the text writes `$crate`")).expect("a short text");
    let l = expanding_marked(&[INNER], text, &[dollar]);
    let (whys, dump) = outcome(&l);
    assert!(whys.is_empty(), "{whys:?}\n{dump}");
    assert!(l.view().diags.is_empty(), "{dump}");
    assert!(dump.contains("(path $crate K)"), "{dump}");

    let l = expanding_marked(&[INNER], text, &[]);
    let (whys, dump) = outcome(&l);
    assert_eq!(whys, vec![Why::ExpansionFailed], "an unmarked `$crate` is `$` and `crate`\n{dump}");

    let plain = "fn f() -> u8 { inner!{ k: K } }";
    for marked in [&[][..], &[0u32][..]] {
        let l = expanding_marked(&[INNER], plain, marked);
        let (whys, dump) = outcome(&l);
        assert!(whys.is_empty(), "{whys:?}\n{dump}");
        assert!(dump.contains("(path K)"), "{dump}");
    }
}

/// Each start of `words` in `text`, ascending: where the copy's column starts a marked word's
/// row (every word the expansion that wrote the item made, in the real site).
fn starts_of(text: &str, words: &[&str]) -> StdVec<u32> {
    let mut at: StdVec<u32> = words.iter().flat_map(|w| text.match_indices(w).map(|(i, _)| u32::try_from(i).expect("a short text"))).collect();
    at.sort_unstable();
    at.dedup();
    at
}

/// A local of a macro-written item's text keeps its binding through an inner call's input
/// (blaze-expand `TextMark::as_outer_mark`: a re-lexed word's mark is transparent, so its local
/// hygiene is the 0 the item text's own words have, machine.rs `hygiene_at`). The Reference,
/// "Macros By Example", "Hygiene": locals are looked up at the definition site; a binder and a
/// use one expansion wrote are of one context, whatever inner call the use is handed through.
/// The real site: proptest's `proptest!` writes the test fn with `let mut config = ..;` and
/// hands `config` to `$crate::` helper calls in the same body (tempo a1630: 590 E0425
/// "cannot find value `config`" and the like, in `proptest!`, `hardfork!`, `paste!`,
/// `bitflags!` bodies, after the call input took the copy's marks).
///
/// Shapes, each with every `config` (and `$crate`) marked as the expansion wrote them:
/// (1) the outer's `let` used inside the inner call's input (with tracing's `$crate` beside it,
/// which must stay `$crate`'s); (2) the inner call's input binding a name the outer's text then
/// reads. NEGATIVE TWIN: a local the INNER macro writes is not the outer's (rustc: E0425).
/// CONTROL: the same texts unmarked (the input lexed by `lex`, as before marks were kept)
/// bind the same. Expected: `test expand_tests::
/// a_copied_items_local_keeps_its_binding_through_an_inner_calls_input ... ok`.
#[test]
fn a_copied_items_local_keeps_its_binding_through_an_inner_calls_input() {
    let id = ("id", "(k: $k:expr) => { $k }");
    let bind = ("bind", "($i:ident) => { let $i = 1; }");
    let shape1 = "fn f() -> u8 { let config = 1; id!{ k: $crate::g(config) } }";
    let shape2 = "fn f() -> u8 { bind!(config); config }";
    for (how, marked) in [("marked", true), ("control: unmarked", false)] {
        let rows = |text: &str| if marked { starts_of(text, &["config", "$crate"]) } else { StdVec::new() };
        // (1) Without marks a `$crate` is `$` and `crate` (the d1 twin): the control's shape 1
        // has no `$crate`.
        let one = if marked { String::from(shape1) } else { shape1.replace("$crate::", "") };
        let l = expanding_marked(&[id], &one, &rows(&one));
        let (whys, dump) = outcome(&l);
        assert!(whys.is_empty(), "{how} (1): {whys:?}\n{dump}");
        let v = l.view();
        let configs = binds(&v, "config");
        assert_eq!(configs.len(), 1, "{how} (1): one `let config`\n{dump}");
        assert_eq!(locals(&v), configs, "{how} (1): the inner call's `config` is the outer's `let`\n{dump}");
        if marked {
            assert!(dump.contains("(path $crate g)"), "{how} (1): `$crate` stays the defining crate's\n{dump}");
        }
        // (2)
        let l = expanding_marked(&[bind], shape2, &rows(shape2));
        let (whys, dump) = outcome(&l);
        assert!(whys.is_empty(), "{how} (2): {whys:?}\n{dump}");
        let v = l.view();
        let configs = binds(&v, "config");
        assert_eq!(configs.len(), 1, "{how} (2): the input's `config` is bound\n{dump}");
        assert_eq!(locals(&v), configs, "{how} (2): the outer's `config` reads the input's binding\n{dump}");
        // NEGATIVE TWIN: the inner macro's own `y` is hidden from the outer's `y`.
        let mk = ("mk", "() => { let y = 1; }");
        let twin = "fn f() { mk!(); y; }";
        let l = expanding_marked(&[mk], twin, &if marked { starts_of(twin, &["y", "mk"]) } else { StdVec::new() });
        let (whys, dump) = outcome(&l);
        assert!(whys.is_empty(), "{how} twin: {whys:?}\n{dump}");
        assert_eq!(binds(&l.view(), "y").len(), 1, "{how} twin: the macro's `let y`\n{dump}");
        assert!(locals(&l.view()).is_empty(), "{how} twin: the outer's `y` is no local of the macro's\n{dump}");
    }
}

/// The same seam at item position (driver.rs `macro_call`, `Expand::expand`'s `input_marks`):
/// an item macro's expansion writes an item call whose input holds the macro's `$crate`; the
/// call's input is lexed with the expansion's word marks. NEGATIVE TWIN: the item call written
/// in the file with `$crate` fails (rustc: "expected expression, found `$`"). CONTROL: an
/// expansion writing the call with no `$crate` expands both calls. Expected: `test
/// expand_tests::an_expansions_item_call_reads_its_dollar_crate_by_its_mark ... ok`.
#[test]
fn an_expansions_item_call_reads_its_dollar_crate_by_its_mark() {
    let outer = ("outer", "() => { inner_item!{ k: $crate::K } }");
    let (stats, records) = lower_items(&[outer, INNER_ITEM], "outer!{}");
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_failed), (2, 0), "{:#?}", records.0);
    let unclean: StdVec<_> = records.0.iter().filter(|(_, _, d)| d.starts_with("UNCLEAN")).collect();
    assert!(unclean.is_empty(), "{unclean:#?}");
    assert!(records.0.iter().any(|(t, _, d)| t.contains("const C") && d.contains("(path $crate K)")), "{:#?}", records.0);

    let (stats, _) = lower_items(&[INNER_ITEM], "inner_item!{ k: $crate::K }");
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_failed), (0, 1), "a `$crate` written in a file is refused");

    let plain = ("plain", "() => { inner_item!{ k: K } }");
    let (stats, records) = lower_items(&[plain, INNER_ITEM], "plain!{}");
    assert_eq!((stats.macro_calls_expanded, stats.macro_calls_failed), (2, 0), "{:#?}", records.0);
}

/// A macro called in statement position (`outer!();` or braced tail `outer! {}`) that expands to
/// an unbraced inner macro call with no trailing semicolon (`inner!(...)`) stays in statement
/// position (`Fragment::Stmts`), so `inner!` may expand to multiple statements (`let`, `unsafe`,
/// assignments — the exact shape of `cmov`'s `cseleq64!` -> `cseleq!` -> `asm!`).
/// NEGATIVE TWIN: an unbraced tail call directly in a block (`fn f() { inner!() }`) stays in
/// expression position (`Fragment::Expr`) and refuses `let` with `DiagKind::Syntax`, matching
/// rustc.
#[test]
fn nested_unbraced_call_in_macro_stmts_stays_in_statement_position() {
    let cseleq = (
        "cseleq",
        "($eor:expr, $cmp:expr, $instruction:expr, $lhs:expr, $rhs:expr, $condition:expr, $dst:expr) => { \
            let mut tmp = u16::from(*$dst); \
            let condition = u16::from($condition); \
            unsafe { \
                builtin # asm($eor, $cmp, $instruction, out(reg) _, in(reg) *$lhs, in(reg) *$rhs, inlateout(reg) tmp, in(reg) condition, in(reg) tmp, options(pure, nomem, nostack)); \
            }; \
            *$dst = (tmp & 0xFF) as u8; \
        }",
    );
    let cseleq64 = (
        "cseleq64",
        "($instruction:expr, $lhs:expr, $rhs:expr, $condition:expr, $dst:expr) => { \
            cseleq!(\"eor {0:x}, {1:x}, {2:x}\", \"cmp {0:x}, 0\", $instruction, $lhs, $rhs, $condition, $dst) \
        }",
    );
    let cmovne = r#"fn cmovne(a: &u64, rhs: &u64, input: u8, output: &mut u8) {
        cseleq64!("csel {3:x}, {4:x}, {5:x}, NE", a, rhs, input, output);
    }"#;
    let l = expanding(&[cseleq, cseleq64], cmovne);
    let (whys, dump) = outcome(&l);
    assert!(whys.is_empty(), "{whys:?}\n{dump}");
    assert!(l.view().diags.is_empty(), "diags: {:?}\n{dump}", l.view().diags);
    assert!(dump.contains("(asm "), "{dump}");

    // Braced tail outer call expanding to statements + unbraced inner call with a tail expression.
    let inner_ret = ("inner_ret", "() => { let y = 2; y + 3 }");
    let outer_ret = ("outer_ret", "() => { let x = 1; inner_ret!() }");
    let l = expanding(&[inner_ret, outer_ret], "fn f() -> i32 { outer_ret! {} }");
    let (whys, dump) = outcome(&l);
    assert!(whys.is_empty(), "{whys:?}\n{dump}");
    assert!(l.view().diags.is_empty(), "diags: {:?}\n{dump}", l.view().diags);
    assert!(dump.contains("(tail (bin Add "), "{dump}");

    // NEGATIVE TWIN: unbraced tail call directly inside a block (`STMT_LIST`) stays `Fragment::Expr`.
    let inner_stmts = ("inner_stmts", "() => { let a = 1; let _ = a; }");
    let l = expanding(&[inner_stmts], "fn f() { inner_stmts!() }");
    assert!(
        l.view().diags().filter_map(Result::ok).any(|d| d.kind == crate::DiagKind::Syntax),
        "unbraced tail macro call in a block must be parsed as an expression: {:?}",
        l.view().diags
    );
}

/// An item-level `macro_rules!` expansion (like `blaze-sys`'s `cold!`): a call-site parameter
/// `name: i32` (unmarked) MUST NOT shadow a def-site call `name(1)` (marked `SemiOpaque`),
/// while an unmarked reference to `name` still resolves to the parameter and a marked `let x`
/// still resolves to marked `x`.
#[test]
fn item_macro_call_site_param_does_not_shadow_def_site_call() {
    let text = "fn confstr(name: i32) { let found = name(1); call(found, name); }";
    let call_name_at = u32::try_from(text.find("name(1)").expect("def-site call")).expect("short");
    let let_found_at = u32::try_from(text.find("found =").expect("def-site let")).expect("short");
    let use_found_at = u32::try_from(text.find("found, ").expect("def-site use")).expect("short");
    let call_at = u32::try_from(text.find("call(").expect("def-site fn")).expect("short");
    let mut marked = vec![call_name_at, let_found_at, use_found_at, call_at];
    marked.sort_unstable();
    let l = expanding_marked(&[], text, &marked);
    let (whys, dump) = outcome(&l);
    assert!(whys.is_empty(), "{whys:?}\n{dump}");
    // Def-site `name(1)` stays a module path, NOT local `name: i32`.
    assert!(dump.contains("(call (path name)"), "def-site `name(1)` must stay a path:\n{dump}");
    // Both `found` (def-site) and `name` in `call(found, name)` (call-site) resolve as locals.
    let v = l.view();
    let local_names: StdVec<&str> = locals(&v)
        .into_iter()
        .map(|p| {
            let crate::Pat::Bind { name, .. } = v.pat(p).expect("bind") else { panic!("expected bind") };
            v.name_text(name).expect("name")
        })
        .collect();
    assert_eq!(local_names, vec!["found", "name"], "expected `found` then `name` locals:\n{dump}");
}

/// `file!()` and `module_path!()` filled via `ByName::fill_holes` must emit single-quoted valid
/// string literals (never double-quoted `""...""`), matching `blaze_expand::builtin::push_str_literal`.
#[test]
fn fill_holes_file_and_module_path_are_single_quoted_string_literals() {
    let wrap = ("wrap", "() => { (file!(), module_path!()) }");
    let l = expanding(&[wrap], "fn f() { let _ = wrap!(); }");
    let v = l.view();
    let mut lits = StdVec::new();
    for i in 0..v.exprs.len() as u32 {
        let id = ExprId(i);
        if matches!(v.expr(id), Ok(Expr::Lit(_))) {
            let r = v.expr_range(id).expect("expr range");
            lits.push(v.text_at(r).expect("literal text"));
        }
    }
    assert_eq!(lits.len(), 2, "expected file!() and module_path!() literals, got {lits:?}");
    for lit in &lits {
        let inner = lit.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or_else(|| panic!("not quoted: {lit:?}"));
        assert!(!inner.starts_with('"') && !inner.ends_with('"'), "double-quoted hole literal: {lit:?}");
        let mut ok = true;
        parser::unescape::unescape_str(inner, |_, unit| {
            if let Err(e) = unit
                && e.is_fatal()
            {
                ok = false;
            }
        });
        assert!(ok, "literal failed rustc unescape_str: {lit:?}");
    }
}

/// Non-local expression-position macro expansions (`Fragment::Expr` where the macro is defined in
/// another crate) tolerate a single trailing `;` (rustc's warn-by-default
/// `semicolon_in_expressions_from_non_local_macros`, as used in `cfg_aliases` 0.1.1 / 0.2.1's
/// recursive `@parser_clause` arms and `anyhow::bail!`), while:
/// - local macros (same crate or body-local `macro_rules!`) STILL fail with `DiagKind::Syntax`
///   (preserving rustc's deny-by-default `semicolon_in_expressions_from_macros`, docs/support.md),
/// - external macros emitting multiple trailing semicolons, lone semicolons, `let` statements,
///   incomplete expressions, or item declarations STILL fail with `DiagKind::Syntax`.
#[test]
fn expr_macro_expansion_strips_single_trailing_semicolon_matching_rustc() {
    let assert_external_expands = |defs: &[(&'static str, &str)], text: &str, fragments: &[&str]| {
        let l = expanding_external(defs, text);
        let dump = dump_of(&l);
        let v = l.view();
        assert!(v.unhandled().next().is_none(), "{text}: unhandled\n{dump}");
        assert!(v.diags.is_empty(), "{text}: diagnostics {:?}\n{dump}", v.diags);
        let mut at = 0;
        for f in fragments {
            match dump[at..].find(f) {
                Some(i) => at += i + f.len(),
                None => panic!("{text}: `{f}` not found after byte {at} of\n{dump}"),
            }
        }
    };

    // Positive (external): `cfg_aliases!`-shaped recursive `@parser_clause` macro with trailing `;` in `if`.
    let cfg_aliases = (
        "cfg_aliases",
        "(@parser_emit all $({$($grouped:tt)+})+) => { ($( ($crate::cfg_aliases!(@parser $($grouped)+)) )&&+) };
         (@parser_emit any $({$($grouped:tt)+})+) => { ($( ($crate::cfg_aliases!(@parser $($grouped)+)) )||+) };
         (@parser_clause $op:ident [$({$($grouped:tt)+})*] [, $($rest:tt)*] $($current:tt)+) => {
             $crate::cfg_aliases!(@parser_clause $op [$({$($grouped)+})* {$($current)+}] [$($rest)*]);
         };
         (@parser_clause $op:ident [$({$($grouped:tt)+})*] [$tok:tt $($rest:tt)*] $($current:tt)*) => {
             $crate::cfg_aliases!(@parser_clause $op [$({$($grouped)+})*] [$($rest)*] $($current)* $tok);
         };
         (@parser_clause $op:ident [$({$($grouped:tt)+})*] [] $($current:tt)+) => {
             $crate::cfg_aliases!(@parser_emit $op $({$($grouped)+})* {$($current)+});
         };
         (@parser all($($tokens:tt)+)) => { $crate::cfg_aliases!(@parser_clause all [] [$($tokens)+]) };
         (@parser any($($tokens:tt)+)) => { $crate::cfg_aliases!(@parser_clause any [] [$($tokens)+]) };
         (@parser not($($tokens:tt)+)) => { !($crate::cfg_aliases!(@parser $($tokens)+)) };
         (@parser $key:ident = $val:literal) => { true };
         (@parser $name:ident) => { false };",
    );
    assert_external_expands(
        &[cfg_aliases],
        r#"fn f() -> u8 { if cfg_aliases!(@parser all(unix, not(any(windows, target_os = "macos")))) { 1 } else { 0 } }"#,
        &["(if (paren (bin And", "(lit 1)", "(lit 0)"],
    );

    // Positive (external): single trailing `;` on literal, attributed macro call, nested expr
    // macros, and diverging / control-flow expressions.
    assert_external_expands(&[("m", "() => { 1; }")], "fn f() { let _x = m!(); }", &["(let _x@p0 (lit 1))"]);
    assert_external_expands(
        &[("foo", "() => { 42; }"), ("m", "() => { #[allow(unused)] foo!(); }")],
        "fn f() -> u8 { m!() }",
        &["(tail (lit 42))"],
    );
    assert_external_expands(&[("m", "() => { return; }")], "fn f() { let _ = m!(); }", &["(return)"]);
    assert_external_expands(&[("m", "() => { break; }")], "fn f() { loop { let _ = m!(); } }", &["(break ->"]);
    assert_external_expands(&[("m", "() => { continue; }")], "fn f() { loop { let _ = m!(); } }", &["(continue ->"]);
    assert_external_expands(
        &[("m", "() => { if let Some(v) = Some(1) { v } else { 0 }; }")],
        "fn f() -> u8 { m!() }",
        &["(tail (if (let"],
    );

    // Negative controls (local macros): same-crate and body-local macros MUST stay refused with
    // `DiagKind::Syntax` (preserving deny-by-default `semicolon_in_expressions_from_macros`).
    let assert_local_syntax_error = |label: &str, defs: &[(&'static str, &str)], fn_text: &str| {
        let l = expanding(defs, fn_text);
        let has_syntax = l.view().diags().filter_map(Result::ok).any(|d| d.kind == crate::DiagKind::Syntax);
        assert!(has_syntax, "{label}: expected DiagKind::Syntax, got diags {:?}\n{}", l.view().diags, dump_of(&l));
    };
    assert_local_syntax_error("same-crate expr with trailing semi", &[("m", "() => { 1; }")], "fn f() { let _ = m!(); }");
    assert_local_syntax_error("same-crate return with trailing semi", &[("m", "() => { return; }")], "fn f() { let _ = m!(); }");
    assert_local_syntax_error(
        "body-local macro_rules with trailing semi",
        &[],
        "fn f() -> u8 { macro_rules! m { () => { 1; }; } m!() }",
    );

    // Negative controls (external macros): invalid shapes MUST still emit `DiagKind::Syntax`.
    let assert_external_syntax_error = |label: &str, body: &str, fn_text: &str| {
        let l = expanding_external(&[("m", body)], fn_text);
        let has_syntax = l.view().diags().filter_map(Result::ok).any(|d| d.kind == crate::DiagKind::Syntax);
        assert!(has_syntax, "{label}: expected DiagKind::Syntax, got diags {:?}\n{}", l.view().diags, dump_of(&l));
    };

    assert_external_syntax_error("lone semicolon", "() => { ; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("double semicolon alone", "() => { ;; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("expr with double trailing semicolon", "() => { 1;; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("return with double trailing semicolon", "() => { return;; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("two expressions", "() => { 1; 2; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("incomplete binary expr", "() => { 1 + ; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("let statement in value pos", "() => { let x = 1; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("let statement in if cond", "() => { let x = 1; }", "fn f() { if m!() {} }");
    assert_external_syntax_error("attributed let statement", "() => { #[cfg(all())] let x = 1; }", "fn f() { if m!() {} }");
    assert_external_syntax_error("doc-commented let statement", "() => { /// doc\n let x = 1; }", "fn f() { if m!() {} }");
    assert_external_syntax_error("attribute before lone semicolon", "() => { #[allow(unused)] ; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("const item", "() => { const X: i32 = 1; }", "fn f() { let _ = m!(); }");
    assert_external_syntax_error("struct item", "() => { struct S; }", "fn f() { let _ = m!(); }");
}

/// An item macro (including nested item macros) invoked inside a Rust 2015 `trait { ... }` block
/// preserves `ItemContext::Trait` across `driver.rs`'s expansion jobs so anonymous method
/// parameters (`fn hash_word(&mut self, Self);`) lower cleanly with `ty: Some(Self)`, while the
/// same macro invoked at top level still lowers under `ItemContext::TopLevel` and emits a syntax
/// diagnostic.
#[test]
fn trait_macro_expansion_preserves_rust_2015_trait_context() {
    use crate::{ItemContext, Outcome, Param, SelfKind, Sink, What, head};

    struct Capture {
        fn_sigs: u32,
        clean_anon_self: u32,
        syntax_diag_no_ty: u32,
    }
    impl Sink for Capture {
        fn record(&mut self, at: &crate::ItemRef<'_>, what: What, key: blaze_id::ContentId, outcome: Outcome<'_, '_>) {
            if what != What::Signature || !matches!(at.item.detail, blaze_surface::ItemDetail::Fn { .. }) {
                return;
            }
            self.fn_sigs += 1;
            let Outcome::Record { view, .. } = outcome else { panic!("expected signature record") };
            let rows = view.rows(view.list(head::PARAMS)).expect("params");
            let p0 = Param::decode(rows[0]).expect("p0");
            let p1 = Param::decode(rows[1]).expect("p1");
            assert_eq!(p0.self_kind, SelfKind::Ref(crate::Mutbl::Mut));
            let has_syntax = view.diags().any(|d| d.is_ok_and(|d| d.kind == crate::DiagKind::Syntax));
            if !has_syntax && p1.pat.is_none() && p1.ty.is_some() {
                let expected = crate::signature_key(
                    at.item.signature.get(at.item_text()).unwrap_or(at.item_text()),
                    Edition::E2015,
                    false,
                    ItemContext::Trait,
                );
                assert_eq!(key, expected, "expanded trait method key must encode ItemContext::Trait");
                self.clean_anon_self += 1;
            } else if has_syntax && p1.ty.is_none() {
                let expected = crate::signature_key(
                    at.item.signature.get(at.item_text()).unwrap_or(at.item_text()),
                    Edition::E2015,
                    false,
                    ItemContext::TopLevel,
                );
                assert_eq!(key, expected, "top-level expanded fn key must encode ItemContext::TopLevel");
                self.syntax_diag_no_ty += 1;
            }
        }

        fn refused(&mut self, _item: &crate::ItemRef<'_>, _refusal: crate::Refusal<'_>) {}
    }

    let alloc = blaze_own::testing::heap().alloc();
    let at_2015 = DefAt { edition: Edition::E2015, ..at() };
    let outer_stream = lex("() => { inner!(); }", Edition::E2015, alloc).expect("outer lex");
    let inner_stream = lex("() => { fn hash_word(&mut self, Self); }", Edition::E2015, alloc).expect("inner lex");
    let outer_def = MacroDefinition::rules(outer_stream, at_2015);
    let inner_def = MacroDefinition::rules(inner_stream, at_2015);
    let rules = [
        ("outer", prepare(&outer_def).expect("outer prepare")),
        ("inner", prepare(&inner_def).expect("inner prepare")),
    ];

    // Positive control: nested macro inside a Rust 2015 trait preserves `ItemContext::Trait`.
    let mut expander = ByName::new(&rules, at_2015, Host, alloc);
    let mut cap = Capture { fn_sigs: 0, clean_anon_self: 0, syntax_diag_no_ty: 0 };
    let stats = crate::lower_file(
        "trait HashWord { outer!(); }",
        Edition::E2015,
        &mut Unix,
        &mut crate::NoModule,
        &mut expander,
        &mut cap,
        alloc,
    );
    assert_eq!(stats.macro_calls_expanded, 2);
    assert_eq!(cap.fn_sigs, 1);
    assert_eq!(cap.clean_anon_self, 1);
    assert_eq!(cap.syntax_diag_no_ty, 0);

    // Negative control: same nested macro at top level stays `ItemContext::TopLevel`.
    let mut top_expander = ByName::new(&rules, at_2015, Host, alloc);
    let mut top_cap = Capture { fn_sigs: 0, clean_anon_self: 0, syntax_diag_no_ty: 0 };
    let top_stats = crate::lower_file(
        "outer!();",
        Edition::E2015,
        &mut Unix,
        &mut crate::NoModule,
        &mut top_expander,
        &mut top_cap,
        alloc,
    );
    assert_eq!(top_stats.macro_calls_expanded, 2);
    assert_eq!(top_cap.fn_sigs, 1);
    assert_eq!(top_cap.clean_anon_self, 0);
    assert_eq!(top_cap.syntax_diag_no_ty, 1);
}

/// Body-level proc-macro calls emitted by a `macro_rules!` expansion (both nested inside a body
/// expansion and written in an item-level macro expansion) inherit the enclosing `macro_rules!`'s
/// `CallSite.ctx`: `Span::call_site()` (`Transparent`) tokens resolve to the `macro_rules!`'s
/// `let host` binding, whereas `Span::def_site()` (`Opaque`) and `Span::mixed_site()`
/// (`SemiOpaque`) tokens stay hygienically isolated and do NOT capture `host`.
#[test]
fn body_macro_call_inside_macro_rules_inherits_call_site_ctx_hygiene() {
    use blaze_expand::{
        HostAsk, HostError, HostWhy, Included, IncludeAs, Place, PlaceOf, ProcCall, ProcKind,
        Produced, Reads, TokenOrigin, Transparency,
    };
    use blaze_own::AVec;

    struct HygieneProcHost;
    impl ExpandCx for HygieneProcHost {
        fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
            Err(HostError { ask: HostAsk::Env, why: HostWhy::Refused })
        }
        fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
            Err(HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })
        }
        fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
            Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused })
        }
        fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
            Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused })
        }
        fn run_proc_macro<'a>(&self, def: &MacroDefinition<'_>, _: ProcCall<'_>, alloc: Alloc<'a>) -> Result<Produced<'a>, HostError> {
            let transparency = match def.proc_name() {
                Some("use_call_site") => Transparency::Transparent,
                Some("use_mixed_site") => Transparency::SemiOpaque,
                Some("use_def_site") => Transparency::Opaque,
                _ => return Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused }),
            };
            let tokens = lex("host", Edition::E2021, alloc).expect("lex");
            let mut origins = AVec::new_in(alloc);
            origins.extend(tokens.tokens().iter().map(|_| TokenOrigin::Made(transparency)));
            Ok(Produced { tokens, origins, reads: Reads::new_in(alloc), diagnostics: AVec::new_in(alloc), text: AVec::new_in(alloc) })
        }
    }

    struct HygieneProcs;
    impl<'d> crate::by_name::MacroNames<'d> for HygieneProcs {
        fn resolve<'a>(
            &self,
            path: &str,
            _: crate::by_name::PathAt,
            kind: ProcKind,
            alloc: Alloc<'a>,
        ) -> Result<crate::by_name::Resolved<'d, 'a>, crate::by_name::NoMacro<'a>>
        where
            'd: 'a,
        {
            let name = path.rsplit(':').next().ok_or(crate::by_name::NoMacro::NotAPath)?;
            let known = kind == ProcKind::FnLike && matches!(name, "use_call_site" | "use_mixed_site" | "use_def_site");
            let krate = CrateItemKey(ContentId([0x7E; 32]));
            known
                .then(|| MacroDefinition::proc_macro(krate, kind, name, &[], at(), alloc).ok())
                .flatten()
                .map(crate::by_name::Resolved::Def)
                .ok_or(crate::by_name::NoMacro::NotListed)
        }
    }

    // 1. Body-level `macro_rules!` emitting `let host = 1u32; use_call_site!()` (CallInput::Expanded).
    let run_body_case = |mac_name: &str| {
        let alloc = blaze_own::testing::heap().alloc();
        let bump = blaze_own::testing::bump();
        let body_rule = format!("() => {{{{ let host = 1u32; {mac_name}!() }}}}");
        let def = MacroDefinition::rules(lex(&body_rule, Edition::E2024, bump.alloc()).expect("lex"), at());
        let def: &'static MacroDefinition<'static> = bump.alloc_val(def);
        let rules: &'static [(&'static str, Prepared<'static>)] =
            bump.alloc_val([("make_body", prepare(def).expect("prepare"))]);
        let lists = crate::by_name::Lists { rules, builtin_at: at(), then: Some(&HygieneProcs) };
        let mut expander = ByName::with_names(&lists, HygieneProcHost, alloc);
        let l = crate::lower_body_expanding("fn f() -> u32 { make_body!() }", Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, alloc)
            .expect("body lowers");
        let v = l.view();
        assert!(v.diags.is_empty(), "{mac_name}: diags {:?}\n{}", v.diags, dump_of(&l));
        locals(&v).len()
    };
    assert_eq!(run_body_case("use_call_site"), 1, "Span::call_site() inside body macro_rules! must bind to `let host`");
    assert_eq!(run_body_case("use_mixed_site"), 0, "Span::mixed_site() inside body macro_rules! must NOT capture `let host`");
    assert_eq!(run_body_case("use_def_site"), 0, "Span::def_site() inside body macro_rules! must NOT capture `let host`");

    // 2. Item-level macro-written body calling a body-level proc-macro (`CallInput::Text` + `ItemMarks`).
    let run_item_marked_case = |mac_name: &str| {
        let alloc = blaze_own::testing::heap().alloc();
        let text = format!("fn f() -> u32 {{ let host = 1u32; {mac_name}!() }}");
        let host_at = u32::try_from(text.find("host").expect("host")).expect("short");
        let call_at = u32::try_from(text.find(mac_name).expect("call")).expect("short");
        let mark = blaze_expand::origin_column::TextMark {
            site: DefSite { krate: CrateItemKey(ContentId([0x6D; 32])), module: None },
            transparency: Transparency::SemiOpaque,
            edition: Edition::E2024,
            local_inner: false,
            hygiene: 0,
        };
        let mut col = blaze_expand::origin_column::OriginColumn::new_in(alloc);
        col.push(host_at as usize, host_at as usize + 4, blaze_expand::origin_column::TextOrigin::Made, Some(mark)).expect("push host");
        col.push(call_at as usize, call_at as usize + mac_name.len(), blaze_expand::origin_column::TextOrigin::Made, Some(mark)).expect("push call");
        let mut bytes = AVec::new_in(alloc);
        col.write(&mut bytes).expect("write");
        let (origins, _) = blaze_expand::origin_column::OriginsRef::open(&bytes).expect("open");
        let marks = crate::mark_site::ItemMarks::of(&text, blaze_scope::crate_roots::TextMarks { text: &text, column: origins }).expect("marks");
        let lists = crate::by_name::Lists { rules: &[], builtin_at: at(), then: Some(&HygieneProcs) };
        let mut expander = ByName::with_names(&lists, HygieneProcHost, alloc);
        let l = crate::lower_body_expanding_marked(marks, Edition::E2024, &mut Unix, &mut crate::NoModule, &mut expander, alloc)
            .expect("marked body lowers");
        let v = l.view();
        assert!(v.diags.is_empty(), "{mac_name} (item-marked): diags {:?}\n{}", v.diags, dump_of(&l));
        locals(&v).len()
    };
    assert_eq!(run_item_marked_case("use_call_site"), 1, "Span::call_site() in item-marked body must bind to `let host`");
    assert_eq!(run_item_marked_case("use_mixed_site"), 0, "Span::mixed_site() in item-marked body must NOT capture `let host`");
    assert_eq!(run_item_marked_case("use_def_site"), 0, "Span::def_site() in item-marked body must NOT capture `let host`");
}
