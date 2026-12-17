//! The rules on written cases and their look-alikes, the fix round trip, the item-alone
//! property over generated files, and planted bugs those checks must catch.

use core::fmt::{Arguments, Write};

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, DropWith, FixedString, FixedVec, LinearGuard};
use blaze_own::cap::{BTreeSet, String, Vec};
use blaze_sim::{Broke, Config, Tape};
use blaze_zir::{Edition, ZirFile, detect_blaze_extensions, lower_file};

use bstd::automaton::{TokenDfa, TokenDfaDims, TokenPattern, compile_token_dfa, token_dfa_dims};
use crate::rules::tests::{Rows, message};
use crate::dup::{CloneKind, FnFingerprint, HealthKind, HealthLimits, analyze_health, find_duplicates, fingerprint_file};
use crate::pgo::{
    AdviceKind, EffectiveLevel, FnSpan, Heat, HotSite, JitObservation, JitTelemetryKind, PgoHints,
    PgoPolicy, rank_findings, suggest_from_jit, suggest_from_pgo,
};
use crate::sequences::{DFA_STATES, LIVE, OTHER, PATTERNS, SEQ_DFA};
use crate::{
    ALLOWED_STATICS, CrateMarks, FileMarks, FixError, Findings, Levels, LevelSet, Level, OwnHeads, RootMarks, Rule, RuleMask, RuleSet, Scope, Span, Step, Template, TestBits, Unit, Units, Variants, apply,
    apply_all, is_hermetic_path, lint, show_message, statics_of_path,
};

const FILE: Scope = Scope::file(TestBits::NONE, false, false);

/// What `rules` finds in `text` linted as one unit: each finding's kind and range text.
fn found<'t>(rules: &RuleSet, text: &'t str, scope: Scope) -> Rows<(&'static str, &'t str)> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope };
    match lint(rules, &unit, alloc, &mut out) {
        Ok(_) => Rows::from_iter(out.list.iter().map(|f| (f.template.kind(), f.range.of(text)))),
        Err(error) => panic!("lint refused {text:?}: {error:?}"),
    }
}

/// The kinds `rule` finds in `text`, in order.
fn kinds(rule: Rule, text: &str) -> Rows<&'static str> {
    Rows::from_iter(found(&RuleSet::only(&[rule]), text, FILE).iter().map(|&(kind, _)| kind))
}

fn none(rule: Rule, texts: &[&str]) {
    for text in texts {
        assert_eq!(kinds(rule, text), [], "{} fired on {text:?}", rule.name());
    }
}

pub(crate) fn fixture_text(args: Arguments<'_>) -> FixedString<4096> {
    let mut text = FixedString::new();
    assert_eq!(text.write_fmt(args), Ok(()));
    text
}

#[test]
fn walk_visits_every_token_once() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = crate::Scratch::new_in(alloc);
    let mut out = Findings::new_in(alloc);
    let text = concat!(
        "use api::{Used};\n",
        "mod m {\n",
        "    use api::{Thing, Missing};\n",
        "    fn cached_child() {}\n",
        "    fn digest(i: Inputs) -> ContentId { let Inputs { x, .. } = i; let _ = store.put(x); hash(x) }\n",
        "    fn demo(io: &Io, thing: Thing) {\n",
        "        let mut n = 0; bump(&uniq n);\n",
        "        let a = Vec::new(); let b = Vec::new(); let c = Vec::new();\n",
        "        for x in thing { if a.contains(x) { handle.send(x); } }\n",
        "        Used::call();\n",
        "    }\n",
        "    fn kernel(t: Thread, w: u32) { let i = t.global().y * w + t.global().x; }\n",
        "}\n",
    );
    let child = "fn cached_child() {}";
    let Some(start) = text.find(child).map(crate::low_u32) else { panic!("missing fixture item") };
    let holes = [Span::new(start, start + crate::low_u32(child.len()))];
    let unit = Unit { text, holes: &holes, scope: FILE };
    let variants = Variants::new_in(alloc);
    let Ok(item) = crate::lint_in_scratch(&RuleSet::ALL, &unit, &variants, 0, &mut scratch, &mut out) else { panic!("lint failed") };
    assert!(item.tokens > 0);
    assert_eq!(item.walk_visits, crate::index(item.tokens) + holes.len());
    for rule in [
        Rule::MutForUniqBorrow, Rule::IoRef, Rule::ParallelVecs, Rule::LinearInLoop, Rule::RawThreadMath,
        Rule::SilentStoreErrorDrop, Rule::IncompleteKeyHashDestructure,
    ] {
        assert!(out.list.iter().any(|finding| finding.template.rule() == rule), "missing {}", rule.name());
    }

    let file = with alloc = alloc {
        crate::engine::run_file_imports(text, FILE, &mut scratch, &mut out)
    };
    let Ok(file) = file else { panic!("file import lint failed") };
    assert!(file.tokens > item.tokens);
    assert_eq!(file.walk_visits, crate::index(file.tokens));
    assert!(out.list[crate::index(file.findings.from)..crate::index(file.findings.to)]
        .iter().any(|finding| finding.template.rule() == Rule::UnusedImport));

    // Keep both entry points free of the retired full-stream dispatch paths.
    let engine = include_str!("engine.rs");
    let rules = include_str!("rules.rs");
    for retired in [
        "mut_for_uniq_borrow_pass(",
        "io_ref_pass(",
        "unused_import_pass(",
        "parallel_vecs_pass(",
        "linear_in_loop_pass(",
        "run_residual(",
    ] {
        assert!(!engine.contains(retired) && !rules.contains(retired), "legacy scan: {retired}");
    }
}

#[test]
fn casts() {
    let rule = Rule::Casts;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f(x: u64) -> u32 { x as u32 }", FILE), [("cast", "as u32")]);
    assert_eq!(kinds(rule, "fn f() -> usize {\n    y.len() as usize\n}"), ["cast"]);
    none(rule, &[
        "fn f() { let a = x as f64; }",
        "use a::b as u8;",
        "fn f() { let s = \"x as u32\"; }",
        "fn f() { let s = r#\"x as u32\"#; }",
        "fn f() {\n    // x as u32\n    /* y as u8 */\n}",
        "fn f() { let has_u32 = as_u32; }",
        "fn f() { let a = b as u32::Assoc; }",
        "#[test]\nfn t() { let a = x as u32; }",
        "#[cfg(test)]\nmod t {\n    fn t() { let a = x as u32; }\n}",
        "#[blaze_sim::test]\nfn t() { let a = x as u32; }",
    ]);
}

#[test]
fn clones() {
    let rule = Rule::Clones;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let a = x.clone(); }", FILE), [("unknown", "clone()")]);
    assert_eq!(kinds(rule, "fn f() {\n    // clone: a refcount\n    let a = x.clone();\n}"), ["handle"]);
    assert_eq!(kinds(rule, "fn f() {\n    let a = x.clone(); // clone: error path only\n}"), ["error-path"]);
    assert_eq!(kinds(rule, "fn f() {\n    // clone: copies the vec\n    let a = x.clone();\n}"), ["deep"]);
    assert_eq!(kinds(rule, "fn f() {\n    // clone: for the cache\n    let a = x.clone();\n}"), ["unknown"]);
    // A comment line goes on, a statement's unended line goes on; a finished statement stops.
    assert_eq!(kinds(rule, "fn f() {\n    // clone: arc\n    // more\n    let a = g(\n        x.clone());\n}"), ["handle"]);
    assert_eq!(kinds(rule, "fn f() {\n    // clone: arc\n    let b = 1;\n    let a = x.clone();\n}"), ["unknown"]);
    assert_eq!(kinds(rule, "fn f(h: &Arc<u8>) {\n    let a = h.clone();\n}"), ["handle"]);
    assert_eq!(kinds(rule, "fn f() {\n    let h = std::rc::Rc::new(1);\n    let a = h.clone();\n}"), ["handle"]);
    assert_eq!(kinds(rule, "fn f() { let a = Clone::clone(&x); }"), ["unknown"]);
    none(rule, &[
        "fn clone(&self) -> Self { Self }",
        "fn f() { let s = \"x.clone()\"; }",
        "fn f() {\n    // x.clone()\n}",
        "fn f() { let my_clone = x.clone_from(&y); }",
        "#[test]\nfn t() { let a = x.clone(); }",
    ]);
}

#[test]
fn allocs() {
    let rule = Rule::Allocs;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() -> String { g() }", FILE), [("signature", "fn f")]);
    assert_eq!(kinds(rule, "fn f() -> Vec<u8> { g() }"), ["signature"]);
    assert_eq!(kinds(rule, "fn f() using { alloc: Alloc<'_> } -> std::vec::Vec<u8> { g() }"), ["signature"]);
    assert_eq!(kinds(rule, "fn f(m: BTreeMap<u8, u8>) {}"), ["signature"]);
    assert_eq!(kinds(rule, "fn f(v: Vec<u8, Global>) {}"), ["signature", "global"]);
    assert_eq!(kinds(rule, "fn f() {\n    let x = 1; // alloc: the root's\n}"), ["comment"]);
    assert_eq!(kinds(rule, "#[expect(blaze::implicit_allocator, reason = \"x\")]\nfn f() {}"), ["expect"]);
    // A test function is not exempt from allocs, `#[cfg(test)]` is.
    assert_eq!(kinds(rule, "#[test]\nfn t() { let g = Global; }"), ["global"]);
    none(rule, &[
        "fn f(v: Vec<u8, A>) {}",
        "fn main() -> String { g() }",
        "fn f(s: blaze_own::cap::String) {}",
        "fn f(s: blaze_own::cap::Vec<u8>) {}",
        "use blaze_own::cap::{Vec, String, BTreeMap}; fn f(s: Vec<String>) -> BTreeMap<u8, u8> using alloc: Alloc<'_> { g() }",
        "fn f(s: bstd::cap::VecDeque<bstd::cap::Box<u8>>) {}",
        "use std::alloc::Global;",
        "fn f() {\n    // alloc:\n}",
        "fn f() { let s = \"Global // alloc: x\"; }",
        "impl Display for S {\n    fn fmt(&self) -> String { g() }\n}",
        "#[cfg(test)]\nfn t() { let g = Global; }",
        "fn f() { let global = Globals; }",
    ]);
}

#[test]
fn untyped() {
    let rule = Rule::Untyped;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() -> Result<u8, String> { g() }", FILE), [("string", "fn f")]);
    assert_eq!(kinds(rule, "fn f() -> Result<(), &'static str> { g() }"), ["str"]);
    assert_eq!(kinds(rule, "fn f() -> Result<u8, Box<dyn std::error::Error + Send>> { g() }"), ["boxed"]);
    assert_eq!(kinds(rule, "fn f() -> anyhow::Result<u8> { g() }"), ["anyhow"]);
    assert_eq!(kinds(rule, "fn f(e: anyhow::Error) {}"), ["anyhow"]);
    assert_eq!(kinds(rule, "type R = Result<u8, String>;"), ["alias"]);
    assert_eq!(kinds(rule, "fn f() -> Result<String, String> { g() }"), ["string"]);
    assert_eq!(kinds(rule, "fn f() -> Result<fn() -> Result<T, String>, E> { g() }"), ["string"]);
    none(rule, &[
        "fn f() -> Result<u8, MyError> { g() }",
        "fn f() -> Result<String> { g() }",
        "impl T for S {\n    fn f() -> Result<u8, String> { g() }\n}",
        "fn f() { let s = \"Result<u8, String>\"; }",
        "#[test]\nfn t() -> Result<u8, String> { g() }",
    ]);
    let script = Scope::file(TestBits::NONE, false, true);
    assert!(found(&RuleSet::only(&[rule]), "fn f() -> Result<u8, String> { g() }", script).is_empty());
    let bin = Scope::file(TestBits::NONE, true, false);
    assert!(found(&RuleSet::only(&[rule]), "fn f() -> Result<u8, String> { g() }", bin).is_empty());
    assert_eq!(found(&RuleSet::only(&[rule]), "mod m {\n    fn f() -> Result<u8, String> { g() }\n}", bin).len(), 1);
}

#[test]
fn recursion() {
    let rule = Rule::Recursion;
    assert_eq!(kinds(rule, "fn f() using { alloc: Alloc<'_> } -> u8 { f() }"), ["recursion"]);
    assert_eq!(kinds(rule, "fn f() -> u8 using { alloc: Alloc<'_> } { f() }"), ["recursion"]);
    assert_eq!(kinds(rule, "fn f() -> using { f() }"), ["recursion"]);
    assert_eq!(kinds(rule, "fn f() -> types::using { f() }"), ["recursion"]);
    assert_eq!(
        found(&RuleSet::only(&[rule]), "fn f(n: u32) -> u32 {\n    f(n - 1)\n}", FILE),
        [("recursion", "f")]
    );
    assert_eq!(kinds(rule, "impl S {\n    fn f(&self) {\n        self.f();\n    }\n}"), ["recursion"]);
    assert_eq!(kinds(rule, "impl S {\n    fn f() {\n        Self::f();\n    }\n}"), ["recursion"]);
    assert_eq!(kinds(rule, "fn f() {\n    self::f::<u8>();\n}"), ["recursion"]);
    none(rule, &[
        "impl S {\n    fn f() {\n        f();\n    }\n}",
        "impl S {\n    fn f() {\n        self.f();\n    }\n}",
        "fn f() {\n    Self::f();\n}",
        "// recursion: calls another impl\nfn f() {\n    f();\n}",
        "fn f() {\n    let f = 1;\n    g.f();\n    x.y.f();\n}",
        "fn f() {\n    let s = \"f()\";\n}",
        "#[test]\nfn f() {\n    f();\n}",
    ]);
}

#[test]
fn stops() {
    let rule = Rule::Stops;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { x.unwrap(); }", FILE), [("unwrap", "unwrap()")]);
    assert_eq!(kinds(rule, "fn f() { x.expect(\"why\"); }"), ["expect"]);
    assert_eq!(kinds(rule, "fn f() { panic!(\"x\"); unreachable!(); todo!(); unimplemented!() }"), [
        "panic",
        "unreachable",
        "todo",
        "unimplemented"
    ]);
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let a = v[i]; }", FILE), [("index", "[i]")]);
    assert_eq!(kinds(rule, "fn f() { let a = g()[i + 1]; }"), ["index"]);
    none(rule, &[
        "fn f() { x.unwrap_or(1); }",
        "fn f() { let unwrap = 1; }",
        "fn unwrap(self) -> T { self.0 }",
        "macro_rules! panic { () => {} }",
        "fn f() { if a != b {} }",
        "fn f() { let a = v[0]; let b = v[1..3]; let c = v[..]; }",
        "fn f() { let a = [1, 2]; let b: [u8; 4] = z; }",
        "fn f() { let s = \"x.unwrap() v[i]\"; }",
        "fn f() {\n    // x.unwrap()\n}",
        "#[test]\nfn t() { x.unwrap(); }",
        "#[cfg(test)]\nmod t {\n    fn t() { x.unwrap(); }\n}",
    ]);
}

#[test]
fn ambient() {
    let rule = Rule::Ambient;
    assert_eq!(found(&RuleSet::only(&[rule]), "use std::mem;", FILE), [("std", "std")]);
    assert_eq!(kinds(rule, "fn f() { std::mem::take(x); }"), ["std"]);
    assert_eq!(kinds(rule, "extern crate alloc;"), ["alloc"]);
    assert_eq!(
        found(&RuleSet::only(&[rule]), "fn f() { let s = std::string::String::new(); }", FILE),
        [("std", "std"), ("vec_box", "std::string::String")]
    );
    none(rule, &[
        "fn f() { self.std; }",
        "fn f() { my_std::x(); }",
        "fn f() { crate::std::x(); }",
        "fn f() { let s = \"std::mem\"; }",
        "#[test]\nfn t() { std::mem::take(x); }",
    ]);
}

#[test]
fn unsafe_comment() {
    let rule = Rule::UnsafeComment;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() {\n    unsafe { g() }\n}", FILE), [("no-safety-comment", "unsafe")]);
    assert_eq!(kinds(rule, "unsafe impl Send for S {}"), ["no-safety-comment"]);
    // A test is not exempt: the comment states the assumption wherever the block is.
    assert_eq!(kinds(rule, "#[test]\nfn t() {\n    unsafe { g() }\n}"), ["no-safety-comment"]);
    none(rule, &[
        "fn f() {\n    // SAFETY: g has no precondition\n    unsafe { g() }\n}",
        "fn f() {\n    // Safety: the caller holds the lock.\n    // More.\n    unsafe { g() }\n}",
        "// SAFETY: S holds no thread-bound state\nunsafe impl Send for S {}",
        "fn f() {\n    let a = unsafe { g() }; // SAFETY: none\n}",
        "unsafe fn f() {}",
        "fn f() { let s = \"unsafe { }\"; }",
    ]);
}

#[test]
fn format_macro() {
    let rule = Rule::FormatMacro;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let s = format!(\"x\"); }", FILE), [("format", "format!")]);
    // The library format! is flagged, but its capture preserves the error.
    let rules = RuleSet::only(&[rule, Rule::LossyMapErr, Rule::SwallowedErrorCause]);
    let text = r#"#[cfg(any())] pub fn off() { #[macro_export] macro_rules! format { ($s:literal) => { $s }; } }
                  fn f() { r.map_err(|e| format!("{e}")) }"#;
    assert_eq!(found(&rules, text, FILE), [("format", "format!")]);
    assert_eq!(kinds(rule, "fn f() { write!(out, \"x\"); println!(); }"), ["format", "format"]);
    none(rule, &[
        "macro_rules! format { () => {} }",
        "fn format(&self) {}",
        "fn f() { out.write(b); let formatter = 1; }",
        "fn f() { let s = \"format!()\"; }",
        "#[test]\nfn t() { println!(\"x\"); }",
        "#[cfg(test)]\nmod t {\n    fn t() { println!(\"x\"); }\n}",
    ]);
}

#[test]
fn ambient_heap() {
    let rule = Rule::AmbientHeap;
    let all = RuleSet::only(&[rule]);
    assert_eq!(found(&all, "fn f() { let a = Alloc::global(); }", FILE), [("reach", "Alloc::global")]);
    assert_eq!(kinds(rule, "fn f() { let h = blaze_own::Heap::process(); let t = testing::heap(); }"), ["reach", "reach"]);
    assert_eq!(found(&all, "fn f() { let v = Vec::new(); }", FILE), [("constructor", "Vec::new")]);
    assert_eq!(kinds(rule, "fn f() { let w = Vec::with_capacity(4); let b = Box::new(1); }"), ["constructor", "constructor"]);
    assert_eq!(kinds(rule, "fn f() { let s = String::from(\"x\"); let r = std::rc::Rc::new(1); }"), [
        "constructor",
        "constructor"
    ]);
    assert_eq!(kinds(rule, "fn f() { let v = vec![1]; let s = format!(\"x\"); }"), ["macro", "macro"]);
    assert_eq!(found(&all, "fn f() { let s = x.to_string(); }", FILE), [("method", "to_string")]);
    assert_eq!(kinds(rule, "fn f() { let o = y.to_owned(); let v = z.to_vec(); }"), ["method", "method"]);
    none(rule, &[
        "use bstd::cap::{Vec, Box}; fn f() using alloc: Alloc<'_> { let v = Vec::new(); let b = Box::new(1); }",
        "fn f(al: A) { let v = vec_in![al; 1]; let s = format_in!(al, \"x\"); }",
        "fn f() { let g = Alloc::global; }",
        "fn f() { let r = a..to_vec(); }",
        "fn f() { let s = \"Vec::new() x.to_string()\"; }",
        "fn f() {\n    // Vec::new()\n}",
        "#[test]\nfn t() { let v = Vec::new(); }",
        "#[cfg(test)]\nmod t {\n    fn h() { let a = Alloc::global(); }\n}",
    ]);
}

#[test]
fn ambient_heap_resolves_collection_bindings() {
    let rule = Rule::AmbientHeap;
    none(rule, &[
        "fn f() { blaze_own::cap::Vec::new(); bstd::cap::String::new(); blaze_own::cap::Box::new(1); }",
        "use blaze_own::cap::{Vec, String}; fn f() { Vec::new(); Vec::with_capacity(1); String::new(); }",
        "use blaze_own::{cap::{Vec, Box}, Alloc}; fn f() { Vec::new(); Box::new(1); }",
        "fn f() { Vec::new(); } use blaze_own::cap::Vec;",
        "use blaze_own::cap; fn f() { cap::Vec::new(); }",
        "use bstd::cap::{self, String}; fn f() { cap::Vec::new(); String::new(); }",
        "use blaze_own::cap::Vec; use std::vec::*; fn f() { Vec::new(); }",
        "use blaze_own::cap::Vec; use std::vec::Vec as StdVec; fn f() { Vec::new(); }",
        "use blaze_own::cap::*; mod child { use super::*; fn f() { Vec::new(); } }",
        "fn f() { use bstd::cap::String; String::with_capacity(2); }",
    ]);
    for text in [
        "use blaze_own::cap::Vec; fn f() { std::vec::Vec::new(); }",
        "use blaze_own::cap::Vec; fn f() { alloc::vec::Vec::new(); }",
        "use blaze_own::cap::*; fn f() { std::string::String::new(); }",
        "use blaze_own::cap::*; fn f() { alloc::boxed::Box::new(1); }",
        "use blaze_own::cap::Vec; fn f() { std::collections::HashMap::new(); }",
        "use blaze_own::cap::Vec; fn f() { alloc::collections::BTreeSet::new(); }",
        "use std::vec::Vec; fn f() { Vec::new(); }",
        "use alloc::collections::*; fn f() { HashMap::new(); }",
        "use blaze_own::cap::{Vec as Local}; fn f() { Vec::new(); }",
        "use bstd::unrelated::*; fn f() { Vec::new(); }",
        "use blaze_own::cap::*; use std::vec::Vec; fn f() { Vec::new(); }",
        "use blaze_own::cap::Vec; fn f() { Vec::new(); String::new(); }",
        "use blaze_own::cap::Vec; fn f() { use std::vec::Vec; Vec::new(); }",
        "use blaze_own::cap::Vec; mod child { fn f() { Vec::new(); } }",
        "fn f() { { use blaze_own::cap::Vec; Vec::new(); } Vec::new(); }",
        "#[cfg(test)] use blaze_own::cap::Vec; fn f() { Vec::new(); }",
    ] {
        assert_eq!(kinds(rule, text), ["constructor"], "{text}");
    }
}

#[test]
fn ambient_heap_keys_separate_import_and_function_items() {
    let alloc = blaze_own::testing::heap().alloc();
    let check = |text: &str, expected: usize| {
        let rules = RuleSet::only(&[Rule::AmbientHeap]);
        let zir = parsed_zir(text, alloc);
        let view = zir.view();
        let Ok(units) = Units::plan_zir(view, alloc) else { panic!("plan") };
        let mut out = Findings::new_in(alloc);
        let mut scopes = Vec::new();
        let mut key = None;
        let Ok(_) = units.lint_all(&rules, text, FILE, alloc, &mut out, &mut scopes, |_| {}) else { panic!("lint fixture failed") };
        assert_eq!(out.list.len(), expected, "{text}");
        out.clear();
        let Ok(_) = units.lint_all_zir(&rules, view, FILE, alloc, &mut out, &mut scopes, |done| {
            if text[crate::index(units.list[done.unit].base)..].starts_with("fn f") {
                key = Some(done.scope.key());
            }
        }) else { panic!("lint ZIR failed") };
        with alloc = alloc { scopes.free(); }
        assert_eq!(out.list.len(), expected, "{text}");
        let Some(key) = key else { panic!("missing function unit") };
        key
    };
    let owned = check("use blaze_own::cap::Vec;\nfn f() { Vec::new(); }", 0);
    let global = check("use std::vec::Vec;\nfn f() { Vec::new(); }", 1);
    assert_ne!(owned, global);
}

#[test]
fn no_async() {
    let rule = Rule::NoAsync;
    assert_eq!(found(&RuleSet::only(&[rule]), "async fn f() {}", FILE), [("async", "async")]);
    assert_eq!(kinds(rule, "pub async unsafe fn f() {}"), ["async"]);
    assert_eq!(kinds(rule, "fn f() { let a = async move { 1 }; let b = async { 2 }; let c = async |x| x; }"), [
        "async", "async", "async"
    ]);
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let r = fut.await; }", FILE), [("await", "await")]);
    none(rule, &[
        "fn f() { let async_ = 1; let r = fut.r#await; }",
        "fn f() { let r = x..await_all(); }",
        "fn f() { let s = \"async fn .await\"; }",
        "#[test]\nfn t() { let a = async { x.await }; }",
    ]);
}

#[test]
fn ambient_read() {
    let rule = Rule::AmbientRead;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let t = Instant::now(); }", FILE), [("clock", "Instant::now")]);
    assert_eq!(kinds(rule, "fn f() { let s = std::time::SystemTime::now(); }"), ["clock"]);
    assert_eq!(kinds(rule, "fn f() { let v = std::env::var(\"X\"); let a = env::args(); let d = env::current_dir(); }"), [
        "env", "env", "env"
    ]);
    assert_eq!(kinds(rule, "fn f() { let r = rand::thread_rng(); }"), ["random"]);
    assert_eq!(kinds(rule, "fn f() { let m: HashMap<u8, u8> = HashMap::new(); let s = HashSet::with_capacity(4); }"), [
        "hash-seed",
        "hash-seed"
    ]);
    assert_eq!(kinds(rule, "fn f() { std::process::exit(1); let i = process::id(); }"), ["process", "process"]);
    none(rule, &[
        "fn f(clock: &C) { let t = clock.now(); }",
        "fn thread_rng() -> R { R }",
        "fn f() { let m = HashMap::with_hasher(seed); let t = Instant::from(x); }",
        "fn f() { let v = env::var; }",
        "#[cfg(test)]\nmod t {\n    fn h() { let t = Instant::now(); }\n}",
    ]);
}

#[test]
fn left_undone() {
    let rule = Rule::LeftUndone;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { todo!() }", FILE), [("todo", "todo!")]);
    assert_eq!(kinds(rule, "fn f() { unimplemented!(\"later\") }"), ["unimplemented"]);
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let a = dbg!(g(1)); }", FILE), [("dbg", "dbg!")]);
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { unreachable!() }", FILE), [(
        "unreachable-no-message",
        "unreachable!()"
    )]);
    none(rule, &[
        "fn f() { unreachable!(\"the length was checked above\") }",
        "fn f() { if todo != 1 {} }",
        "fn f() { x.dbg(); }",
        "fn todo() {}",
        "#[test]\nfn t() { dbg!(x); todo!() }",
    ]);
}

/// How many fixes `rule` offers in `text`.
fn fix_count(rule: Rule, text: &str) -> usize {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out).is_ok());
    out.list.iter().map(|f| out.fixes_of(f).len()).sum()
}

#[test]
fn dbg_fix_keeps_the_value() {
    assert_eq!(fixed("fn f() { let a = dbg!(g(1)); }").as_str(), "fn f() { let a = g(1); }");
    assert_eq!(fixed("fn f() { let n = dbg!(a.len()?); }").as_str(), "fn f() { let n = a.len()?; }");
    assert_eq!(fixed("fn f() { let v = dbg!(vec_in![al; 1]); }").as_str(), "fn f() { let v = vec_in![al; 1]; }");
    // A place would be moved by the macro and borrowed without it; an operator would bind to
    // its neighbours; a turbofish is not read: each is found, none fixed.
    for text in [
        "fn f() { dbg!(x); }",
        "fn f() { let a = dbg!(a + b) * 2; }",
        "fn f() { let a = dbg!(s.field); }",
        "fn f() { let a = dbg!(v[0]); }",
        "fn f() { let a = dbg!(f::<u8>()); }",
        "fn f() { let a = dbg!(a, b); }",
    ] {
        assert_eq!(kinds(Rule::LeftUndone, text), ["dbg"], "{text}");
        assert_eq!(fix_count(Rule::LeftUndone, text), 0, "{text}");
    }
}

#[test]
fn unbounded_wait() {
    let rule = Rule::UnboundedWait;
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() { let m = rx.recv(); }", FILE), [("call", "recv()")]);
    assert_eq!(kinds(rule, "fn f() { let g = m.lock(); h.join(); c.wait(); }"), ["call", "call", "call"]);
    assert_eq!(found(&RuleSet::only(&[rule]), "fn f() {\n    loop {\n        g();\n    }\n}", FILE), [("loop", "loop")]);
    none(rule, &[
        "fn f() { let m = rx.recv_timeout(d); let g = m.lock(deadline); h.join(t); }",
        "fn f() {\n    loop {\n        if g() {\n            break;\n        }\n    }\n}",
        "fn f() -> R {\n    loop {\n        g()?;\n    }\n}",
        "fn f() -> u8 {\n    loop {\n        return 1;\n    }\n}",
        "fn f() { let r = 0..lock(); }",
        "#[test]\nfn t() { rx.recv(); }",
    ]);
}

#[test]
fn ambient_hasher() {
    let rule = Rule::AmbientHasher;
    let only = RuleSet::only(&[rule]);
    assert_eq!(found(&only, "use std::collections::HashMap;", FILE), [("std-table", "collections::HashMap")]);
    assert_eq!(kinds(rule, "use std::collections::{hash_map::RandomState, HashSet};"), ["std-table"]);
    assert_eq!(kinds(rule, "fn f() { let h = std::hash::DefaultHasher::new(); let s: hashbrown::HashSet<u8> = g(); }"), [
        "std-table",
        "std-table"
    ]);
    assert_eq!(found(&only, "fn f(a: A) { let m = HashMap::new_in(a); }", FILE), [("default-hasher", "HashMap::new_in")]);
    assert_eq!(
        kinds(rule, "fn f(a: A) { let s = IndexSet::with_capacity_in(4, a); let b = ByHash::from_iter_in(i, a); }"),
        ["default-hasher", "default-hasher"]
    );
    none(rule, &[
        "fn f() { let m = bstd::cap::Map::with_hasher(FixedState); }",
        "fn f(a: A) { let m = HashMap::with_hasher_in(FixedState, a); }",
        "use core::hash::{BuildHasher, Hash};",
        "use blaze_hash::hash_map::Entry;",
        "fn f() { let m: my_collections::HashMap = g(); let h = my_hash::RandomState; }",
        "fn new_in(alloc: A) -> Self { g(alloc) }",
        "fn f() { let s = \"std::collections::HashMap HashMap::new_in(a)\"; }",
        "fn f() {\n    // HashMap::new_in(a)\n}",
        "#[test]\nfn t() { let m = HashMap::new_in(a); }",
        "#[cfg(test)]\nmod t {\n    use std::collections::HashMap;\n}",
    ]);
    assert_eq!(
        kinds(rule, "fn f() { HashSet::with_capacity(8); HashSet::default(); HashMap::default(); }"),
        ["default-hasher", "default-hasher", "default-hasher"]
    );
    for rule in [Rule::AmbientHeap, Rule::AmbientRead, Rule::AmbientHasher] {
        none(rule, &["use bstd::cap::Map as HashMap; fn f() { HashMap::new(); }"]);
    }
    // The message names a capability constructor with the matching capacity (D126).
    let alloc = blaze_own::testing::heap().alloc();
    let text = "fn f(a: A) { let m = HashMap::with_capacity_in(8, a); }";
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&only, &unit, alloc, &mut out).is_ok());
    let mut said = Rows::new();
    for finding in out.list.iter() {
        let mut line = FixedString::<2048>::new();
        show_message(&only, text, &out, finding, &mut line);
        said.push(line);
    }
    assert!(said.iter().any(|s| s.contains("bstd::cap::Map::with_capacity_and_hasher(n, FixedState)")), "{said:?}");
}

/// Where a std path and a constructor overlap on one table, one finding: the std path's, the
/// more specific; the constructor's only where `ambient-hasher` does not run.
#[test]
fn a_std_table_path_is_one_finding() {
    let both = RuleSet::only(&[Rule::AmbientHasher, Rule::AmbientRead]);
    assert_eq!(found(&both, "fn f() { let m = std::collections::HashMap::new(); }", FILE), [(
        "std-table",
        "collections::HashMap"
    )]);
    assert_eq!(found(&both, "fn f() { let s = hashbrown::HashSet::with_capacity(4); }", FILE), [(
        "std-table",
        "hashbrown::HashSet"
    )]);
    assert_eq!(found(&both, "fn f() { let r = std::hash::RandomState::new(); }", FILE), [(
        "std-table",
        "hash::RandomState"
    )]);
    assert_eq!(found(&both, "fn f(a: A) { let m = hashbrown::HashMap::new_in(a); }", FILE), [(
        "std-table",
        "hashbrown::HashMap"
    )]);
    // Not one site: each is its own finding.
    assert_eq!(kinds(Rule::AmbientHasher, "use std::collections::HashMap;\nfn f(a: A) { let m = HashMap::new_in(a); }"), [
        "std-table",
        "default-hasher"
    ]);
    // Without ambient-hasher the constructor is ambient-read's finding, as before.
    assert_eq!(kinds(Rule::AmbientRead, "fn f() { let m = std::collections::HashMap::new(); }"), ["hash-seed"]);
}

/// `variant-count`'s findings in `text` (one unit, its whole file): kind, range text, and the
/// text after its fixes are applied.
fn counted(text: &str) -> (Rows<(&'static str, &str)>, FixedString<4096>) {
    let only = RuleSet::only(&[Rule::VariantCount]);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    if let Err(error) = lint(&only, &unit, alloc, &mut out) {
        panic!("lint refused {text:?}: {error:?}");
    }
    let found = Rows::from_iter(out.list.iter().map(|f| (f.template.kind(), f.range.of(text))));
    match apply_all(text, &out, alloc) {
        Ok(new) => (found, copy_fixed_text(new, alloc)),
        Err(error) => panic!("fixes refused on {text:?}: {error:?}"),
    }
}

/// `variant-count`'s messages in `text`.
fn count_messages(text: &str) -> Rows<FixedString<1024>> {
    let only = RuleSet::only(&[Rule::VariantCount]);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&only, &unit, alloc, &mut out).is_ok());
    Rows::from_iter(out.list.iter().map(|finding| message(&only, text, &out, finding)))
}

const KIND: &str = "enum Kind {\n    A,\n    B(u8),\n    #[default]\n    C { x: u8 } ,\n}\n";

#[test]
fn variant_count_finds_the_three_positions() {
    // (a) a `const`'s whole initializer, fixed.
    let text = fixture_text(format_args!("{KIND}pub const KINDS: usize = 3;\n"));
    let (found, fixed) = counted(&text);
    assert_eq!(found, [("count", "3")]);
    assert_eq!(fixed, fixture_text(format_args!("{KIND}pub const KINDS: usize = core::mem::variant_count::<Kind>();\n")));
    let text = fixture_text(format_args!("{KIND}static S: usize = 0x3;\n"));
    assert_eq!(counted(&text).0, [("count", "0x3")]);
    // (b) an array type's and a repeat's length, both `usize`, both fixed.
    let text = fixture_text(format_args!("{KIND}fn f() -> [u8; 3] {{\n    [0; 3_usize]\n}}\n"));
    let (found, fixed) = counted(&text);
    assert_eq!(found, [("count", "3"), ("count", "3_usize")]);
    assert_eq!(
        fixed,
        fixture_text(format_args!("{KIND}fn f() -> [u8; core::mem::variant_count::<Kind>()] {{\n    [0; core::mem::variant_count::<Kind>()]\n}}\n"))
    );
    // (c) a range's end: found, not fixed (its type is not known from text).
    let text = fixture_text(format_args!("{KIND}fn f() {{\n    for i in 0..3 {{}}\n    let s = &v[..0b11];\n}}\n"));
    let (found, fixed) = counted(&text);
    assert_eq!(found, [("count", "3"), ("count", "0b11")]);
    assert_eq!(fixed, text);
    // A `u32` constant and a suffixed literal are found, not fixed: the call is a `usize`.
    let text = fixture_text(format_args!("{KIND}const N: u32 = 3;\nconst M: usize = 3u8;\n"));
    let (found, fixed) = counted(&text);
    assert_eq!(found, [("count", "3"), ("count", "3u8")]);
    assert_eq!(fixed, text);
    // Test code is not exempt: a stale count is stale there too.
    let text = fixture_text(format_args!("{KIND}#[cfg(test)]\nmod t {{\n    use super::*;\n    #[test]\n    fn t() {{ let a = [0; 3]; }}\n}}\n"));
    assert_eq!(counted(&text).0, [("count", "3")]);
}

#[test]
fn variant_count_is_silent_off_its_positions() {
    for case in [
        // Two variants: too common a number.
        "enum Two { A, B }\nconst N: usize = 2;",
        // A `cfg`'d variant: the count is not one number.
        "enum K { A, B, #[cfg(x)] C, D }\nconst N: usize = 3;\nconst M: usize = 4;",
        "enum K { A, B, #[cfg_attr(x, cfg(y))] C }\nconst N: usize = 3;",
        // Explicit discriminants are the enum's own literals.
        "enum K { A = 3, B = 4, C = 5 }",
        // A larger expression, either side.
        "enum K { A, B, C }\nconst N: usize = 3 + 1;\nconst M: usize = 1 + 3;\nfn f() { let a = [0; 3 * 2]; let r = 0..3 + 1; }",
        // An inclusive range, a different number, a float, a tuple index, a `let`, a compare.
        "enum K { A, B, C }\nfn f() { let r = 0..=2; let s = 0..=3; let t = 0..4; let x = t.3; let y = 3; }\nconst F: f64 = 3.0;",
        "enum K { A, B, C }\nfn f() { if a == 3 { g(); } b <= 3; }",
        // An attribute, a macro_rules body.
        "enum K { A, B, C }\n#[a([0; 3], x = 3)]\nfn f() {}\nmacro_rules! m { () => { [0; 3] } }",
        // No enum in the file: the file is not lexed.
        "const N: usize = 3;\nfn f() -> [u8; 3] { [0; 3] }",
        // An enum inside an attribute or a macro body is no fact.
        "enum K { A, B, C }\nmacro_rules! m ( () => ([0; 3]) ); macro_rules! n [ () => ([0; 3]) ];",
        "macro_rules! m { () => { enum K { A, B, C } } }\nconst N: usize = 3;",
    ] {
        assert_eq!(counted(case).0, [], "variant-count fired on {case:?}");
    }
}

#[test]
fn variant_count_names_each_enum_and_fixes_only_by_a_bare_name() {
    // Two enums of one count: both named, no fix.
    let text = "enum A { X, Y, Z }\nenum B { P, Q, R }\nconst N: usize = 3;\n";
    let (found, fixed) = counted(text);
    assert_eq!(found, [("count-many", "3")]);
    assert_eq!(fixed.as_str(), text);
    let said = count_messages(text);
    assert!(said[0].starts_with("`3` is the number of variants of `A`, `B`: if it counts one of them"), "{said:?}");
    // The one enum of the count, its message and fix.
    let said = count_messages(&fixture_text(format_args!("{KIND}pub const KINDS: usize = 3;\n")));
    assert_eq!(Rows::from_iter(said.iter().map(FixedString::as_str)), [
        "`3` is the number of variants of `Kind`: write `core::mem::variant_count::<Kind>()` (feature `variant_count`) so a \
         new variant cannot leave it stale"
    ]);
    // In another module: found, not fixed, the message says why.
    let text = "mod m {\n    pub enum K { A, B, C }\n}\nconst N: usize = 3;\n";
    let (found, fixed) = counted(text);
    assert_eq!(found, [("count", "3")]);
    assert_eq!(fixed.as_str(), text);
    assert!(count_messages(text)[0].contains("not fixed: `K` is in another module"), "{:?}", count_messages(text));
    // In the same module, nested: fixed.
    let text = "mod m {\n    pub enum K { A, B, C }\n    fn f() -> [u8; 3] { g() }\n}\n";
    assert_eq!(counted(text).1.as_str(), "mod m {\n    pub enum K { A, B, C }\n    fn f() -> [u8; core::mem::variant_count::<K>()] { g() }\n}\n");
    // In a function body: not reached by a bare name from the module.
    let text = "fn f() {\n    enum K { A, B, C }\n}\nconst N: usize = 3;\n";
    let (found, fixed) = counted(text);
    assert_eq!(found, [("count", "3")]);
    assert_eq!(fixed.as_str(), text);
    // Generic: not fixed.
    let text = "enum K<T> { A(T), B, C }\nconst N: usize = 3;\n";
    let (found, fixed) = counted(text);
    assert_eq!(found, [("count", "3")]);
    assert_eq!(fixed.as_str(), text);
}

/// The enum and the literal are different units: the file's fact joins them, and the literal's
/// unit's key moves when the enum's count does, the enum's own unit's key never.
#[test]
fn variant_count_reads_the_file_and_keys_the_unit() {
    let alloc = blaze_own::testing::heap().alloc();
    let rules = RuleSet::only(&[Rule::VariantCount]);
    let find = |text: &str| {
        let zir = parsed_zir(text, alloc);
        let units = match Units::plan_zir(zir.view(), alloc) {
            Ok(units) => units,
            Err(error) => panic!("{error:?}"),
        };
        let mut out = Findings::new_in(alloc);
        let mut scratch = Vec::new();
        let mut by_unit = Rows::new();
        let linted = units.lint_all_zir(&rules, zir.view(), FILE, alloc, &mut out, &mut scratch, |done| by_unit.push(done.findings.len()));
        with alloc = alloc { scratch.free(); }
        assert!(linted.is_ok(), "{linted:?}");
        let variants = match Variants::gather(text, alloc) {
            Ok(variants) => variants,
            Err(error) => panic!("{error:?}"),
        };
        // The constant's unit (its text starts the line `pub const`), and every other's key.
        let Some(at) = (0..units.list.len()).find(|u| text[crate::index(units.list[*u].base)..].starts_with("pub const")) else {
            panic!("no unit is the constant in {text:?}")
        };
        let key = |u: usize| {
            let plan = units.list[u];
            variants.unit_key(plan.base, plan.end - plan.base, units.holes_of(u))
        };
        let others_none = (0..units.list.len()).filter(|u| *u != at).all(|u| key(u).is_none());
        let found = Rows::from_iter(out.list.iter().map(|f| f.template.kind()));
        (found, by_unit[at], key(at), others_none)
    };
    let three = "enum Kind { A, B, C }\npub const KINDS: usize = 3;\n";
    let (found, in_const, key, others_none) = find(three);
    // The finding is the constant's unit's; no other unit reads the enums.
    assert_eq!(found, ["count"]);
    assert_eq!(in_const, 1);
    assert!(key.is_some() && others_none, "{key:?}");
    // A fourth variant: the constant's unit's key moves (its text did not), and it finds nothing.
    let (found, in_const, moved, _) = find("enum Kind { A, B, C, D }\npub const KINDS: usize = 3;\n");
    assert_eq!((found.len(), in_const), (0, 0));
    assert_eq!(moved, None);
    // A renamed enum moves it too; an edit elsewhere that keeps the enums leaves it.
    let (_, _, renamed, _) = find("enum Kinds { A, B, C }\npub const KINDS: usize = 3;\n");
    assert!(renamed.is_some() && renamed != key);
    let (_, _, kept, _) = find("enum Kind { A, B, C }\n\n\npub const KINDS: usize = 3;\n");
    assert_eq!(kept, key);
}

#[test]
fn variant_count_runs_from_suggest_up() {
    let rule = Rule::VariantCount;
    assert!(!Step::Rust.rules().runs(rule));
    for step in [Step::Suggest, Step::Edition, Step::Strict] {
        assert!(step.rules().runs(rule), "{} does not run {}", step.name(), rule.name());
    }
    assert_eq!(Rule::from_name("variant-count"), Some(rule));
    assert_eq!(Template::VariantCount.rule(), rule);
    assert_eq!(Template::VariantCountMany.rule(), rule);
    assert_eq!(Template::HasherDefault.rule(), Rule::AmbientHasher);
}

/// The compiled `bstd::automaton::TokenDfa` preserves the exact 292-state automaton while
/// compressing the legacy 103.6 KB trie well inside the 16 KB L1 cache budget.
#[test]
fn the_rule_trie_has_the_nodes_its_doc_says() {
    assert_eq!(DFA_STATES, 292);
    assert!(
        core::mem::size_of_val(&SEQ_DFA) <= 16_384,
        "SEQ_DFA footprint {} bytes exceeds 16 KB L1 cache budget",
        core::mem::size_of_val(&SEQ_DFA)
    );
}

#[test]
fn new_rules_are_off_until_named() {
    for rule in [
        Rule::AmbientHeap,
        Rule::NoAsync,
        Rule::AmbientRead,
        Rule::LeftUndone,
        Rule::UnboundedWait,
        Rule::AmbientHasher,
        Rule::ProcessStatic,
        Rule::SansIoCore,
        Rule::LockWithoutReason,
        Rule::DoubleIndirectionArc,
        Rule::RawSandboxExec,
        Rule::MutRef,
        Rule::MagicSliceLen,
        Rule::BoolAsInt,
        Rule::ManualSliceIdioms,
        Rule::TestAmbientLeak,
        Rule::MutForUniqBorrow,
        Rule::IoRef,
        Rule::UnusedImport,
        Rule::UnusedMut,
        Rule::HeapLeak,
        Rule::ParallelVecs,
        Rule::ConstantTime,
        Rule::UnprovenUnsafe,
    ] {
        assert!(!Step::Strict.rules().runs(rule), "{} runs in strict", rule.name());
        assert!(Step::Strict.rules().with(rule).runs(rule));
        assert_eq!(Rule::from_name(rule.name()), Some(rule));
        assert_ne!(Step::Strict.rules().with(rule).id(), Step::Strict.rules().id());
    }
    assert!(Rule::HOUSE.iter().all(|rule| Step::Strict.rules().runs(*rule)));
    assert_eq!(Rule::from_name("no_async"), None);
    assert_eq!(Rule::COUNT, 147);
    assert_eq!(crate::rules::MODULES.len(), 84);
    assert_eq!(RuleSet::ALL.enabled_bits(), RuleMask([u64::MAX - 1, u64::MAX, 1_048_575, 0]));
    assert_eq!(Step::EDITION.len(), 76);
    assert_eq!(Rule::UncheckedSymbolUnderscoreStrip.bit(), RuleMask::bit(125));
    assert_eq!(Rule::TransmuteLifetimeExtend.bit(), RuleMask::bit(126));
    assert_eq!(Rule::UncheckedNanPartialCmpSort.bit(), RuleMask::bit(127));
    assert_eq!(Rule::ALL.len(), Rule::COUNT);
    assert!(Rule::ALL.iter().enumerate().all(|(at, rule)| rule.index() == at + 1));
}

#[test]
fn rule_masks_cross_every_word_boundary() {
    let ids = [
        0, 63, 64, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144,
        145, 146, 147, 255,
    ];
    let mut mask = RuleMask::EMPTY;
    for id in ids {
        let bit = RuleMask::bit(id);
        assert!(mask.intersect(bit).is_empty());
        mask = mask.union(bit);
        assert_eq!(mask.intersect(bit), bit);
        assert!(mask.without(bit).intersect(bit).is_empty());
    }
    let ends = (1u64 << 63) | 1;
    assert_eq!(mask, RuleMask([ends, ends, 1_048_575, 1u64 << 63]));
    for id in ids {
        assert_eq!(mask.pop_first(), Some(id));
    }
    assert_eq!(mask.pop_first(), None);
    assert!(mask.is_empty());
}

#[test]
fn high_rule_bits_survive_level_keys_and_forbid() {
    use crate::{LintLevels, MarksKey};
    assert_eq!(LintLevels::KEY_BYTES, 192);
    assert_eq!(MarksKey::BYTES, 197);
    let rules = [
        Rule::UnboundedWithCapacity, Rule::Stage0UnsupportedStd, Rule::UnorderedMapIterInCodegen,
        Rule::UnwrapExpectInProd, Rule::UncheckedIndexInProd, Rule::ForbidUnsafeByDefault,
        Rule::NoMacrosInBlazeEdition, Rule::LossyMapErr, Rule::IgnoredFallibleResult, Rule::UnusedNonUnitReturn,
        Rule::LegacyVecInBlazeEdition, Rule::GlobImport, Rule::LegacyEffectAttr, Rule::ReversedSyntaxSugar,
        Rule::AmbiguousPositionalArgs, Rule::UncheckedIntArith, Rule::LegacyContainerWrapper,
        Rule::AsyncAwaitInEdition, Rule::LegacyProofSyntax, Rule::AdHocConstOrSafePrefix,
    ];
    for (offset, rule) in rules.into_iter().enumerate() {
        let set = RuleSet::only(&[rule]);
        assert_eq!(set.enabled_bits(), RuleMask([0, 0, 1 << offset, 0]));
        assert_ne!(set.id(), RuleSet::only(&[]).id());
        for other in rules {
            assert_eq!(set.id() == RuleSet::only(&[other]).id(), rule == other);
        }
        let levels = LintLevels::NONE.set(rule.bit(), LevelSet::Forbid)
            .under(LintLevels::NONE.set(rule.bit(), LevelSet::Allow));
        assert!(levels.refused(rule));
        assert_eq!(levels.of(rule), Some(LevelSet::Forbid));
        let mut expected = [0; LintLevels::KEY_BYTES];
        expected[3 * 32 + 16 + offset / 8] = 1 << (offset % 8);
        expected[4 * 32 + 16 + offset / 8] = 1 << (offset % 8);
        expected[5 * 32 + 16 + offset / 8] = 1 << (offset % 8);
        assert_eq!(levels.key(), expected);
    }
}

#[test]
fn item_rules_round_trip_through_the_tool_registry() {
    use blaze_lint_defs::{BLAZE_TOOL, Store, groups};

    let store = Store::default();
    for rule in Rule::ALL {
        assert_eq!(Rule::from_name(rule.name()), Some(rule));
        if let Some(name) = rule.lint() {
            assert_eq!(Rule::from_lint(name), Some(rule));
            let [lint] = store.lints_named(Some(BLAZE_TOOL), name) else {
                panic!("expected one registered Blaze lint for {name}");
            };
            assert_eq!(lint.name.strip_prefix("blaze::"), Some(name));
            assert_eq!(Rule::lint_bits(name), rule.bit());
            if lint.default_level.is_error() {
                assert_eq!(Step::Edition.levels().of(rule), Level::Error, "{name}");
                assert_eq!(Step::Strict.levels().of(rule), Level::Error, "{name}");
            }
            for group in groups() {
                if let Some(short) = group.name.strip_prefix("blaze::") {
                    assert_eq!(Rule::lint_bits(short).contains(rule), group.has(lint.id()), "{short}: {name}");
                }
            }
        }
    }
}

#[test]
fn root_and_local_attributes_resolve_tool_groups_and_aliases() {
    let marks = RootMarks::read("#![forbid(blaze::general)]\n#![warn(blaze::shared_lock, blaze::std_hashmap)]");
    assert_eq!(marks.levels.of(Rule::SharedLock), Some(LevelSet::Forbid));
    assert_eq!(marks.levels.of(Rule::AmbientHasher), Some(LevelSet::Warn));
    assert_eq!(marks.levels.of(Rule::DiscardedError), None);
    assert!(marks.denies(Rule::WildcardEnumMatch));
    let rules = marks.rules(Step::Rust.rules());
    assert!(rules.runs(Rule::SharedLock));
    assert!(!rules.runs(Rule::WildcardEnumMatch));
    let group = RootMarks::read(r#"#![expect(blaze::general, reason = "legacy")]"#);
    assert_eq!(group.levels.of(Rule::SharedLock), Some(LevelSet::Allow));
    assert_eq!(group.levels.of(Rule::PreferExpectOverAllow), None);
    let direct = RootMarks::read(r#"#![expect(blaze::prefer_expect_over_allow, reason = "generated")]"#);
    assert_eq!(direct.levels.of(Rule::PreferExpectOverAllow), Some(LevelSet::Allow));
    let text = r#"#[expect(blaze::general, reason = "legacy")] fn f() { #[expect(foo)] let a = 0; }"#;
    assert_eq!(kinds(Rule::PreferExpectOverAllow, text), ["expect-without-reason"]);
}

#[test]
fn wildcard_enum_match_is_controlled_by_typed_lint_levels() {
    let rule = Rule::WildcardEnumMatch;
    assert_eq!(rule.id(), 99);
    assert!(rule.typed());
    assert_eq!(rule.name(), "wildcard-enum-match");
    assert_eq!(rule.lint(), Some("wildcard_enum_match"));
    assert_eq!(Rule::from_name("wildcard-enum-match"), Some(rule));
    assert_eq!(Rule::from_lint("wildcard_enum_match"), Some(rule));
    for (step, level) in [
        (Step::Rust, Level::Off),
        (Step::Suggest, Level::Off),
        (Step::Edition, Level::Error),
        (Step::Strict, Level::Error),
    ] {
        assert!(!step.rules().runs(rule));
        assert_eq!(step.levels().of(rule), level);
    }
    for (root, level) in [
        ("#![deny(blaze::wildcard_enum_match)]", LevelSet::Deny),
        ("#![forbid(blaze::wildcard_enum_match)]", LevelSet::Forbid),
    ] {
        let marks = RootMarks::read(root);
        assert_eq!(marks.levels.of(rule), Some(level));
        assert!(marks.denies(rule));
        assert_eq!(marks.levels(Step::Rust.levels()).of(rule), Level::Error);
        assert!(!marks.rules(Step::Rust.rules()).runs(rule));
    }
}

#[test]
fn edition_module_rules_follow_step_and_file_levels() {
    for (rule, template, id, name, lint_name) in [
        (Rule::FailOpenBudgetBreak, Template::FailOpenBudgetBreak, 118, "fail-open-budget-break", "fail_open_budget_break"),
        (Rule::BoolStateAcrossTry, Template::BoolStateAcrossTry, 119, "bool-state-across-try", "bool_state_across_try"),
        (Rule::LossyIoInDigest, Template::LossyIoInDigest, 120, "lossy-io-in-digest", "lossy_io_in_digest"),
        (Rule::NestedLinearScan, Template::NestedLinearScan, 121, "nested-linear-scan", "nested_linear_scan"),
        (Rule::UncheckedAlignRound, Template::UncheckedAlignRound, 122, "unchecked-align-round", "unchecked_align_round"),
        (Rule::BrandedAllocNew, Template::BrandedAllocNew, 123, "branded-alloc-new", "branded_alloc_new"),
        (Rule::UncheckedSliceCopyCast, Template::UncheckedSliceCopyCast, 124, "unchecked-slice-copy-cast", "unchecked_slice_copy_cast"),
        (Rule::UncheckedSymbolUnderscoreStrip, Template::UncheckedSymbolUnderscoreStrip, 125,
            "unchecked-symbol-underscore-strip", "unchecked_symbol_underscore_strip"),
        (Rule::TransmuteLifetimeExtend, Template::TransmuteLifetimeExtend, 126,
            "transmute-lifetime-extend", "transmute_lifetime_extend"),
        (Rule::UncheckedNanPartialCmpSort, Template::UncheckedNanPartialCmpSort, 127,
            "unchecked-nan-partial-cmp-sort", "unchecked_nan_partial_cmp_sort"),
        (Rule::UnboundedWithCapacity, Template::UnboundedWithCapacity, 128,
            "unbounded-with-capacity", "unbounded_with_capacity"),
        (Rule::Stage0UnsupportedStd, Template::Stage0UnsupportedStd, 129,
            "stage0-unsupported-std", "stage0_unsupported_std"),
        (Rule::UnorderedMapIterInCodegen, Template::UnorderedMapIterInCodegen, 130,
            "unordered-map-iter-in-codegen", "unordered_map_iter_in_codegen"),
    ] {
        assert_eq!(rule.id(), id);
        assert_eq!(template.id(), crate::TEMPLATE_BASE + id);
        assert_eq!(template.rule(), rule);
        assert_eq!(template.kind(), name);
        assert_eq!(rule.name(), name);
        assert_eq!(rule.lint(), Some(lint_name));
        assert_eq!(Rule::from_name(name), Some(rule));
        assert_eq!(Rule::from_lint(lint_name), Some(rule));
        let safety = matches!(rule, Rule::UncheckedAlignRound | Rule::BrandedAllocNew | Rule::UncheckedSliceCopyCast
            | Rule::UnboundedWithCapacity | Rule::Stage0UnsupportedStd);
        let version = if rule == Rule::FailOpenBudgetBreak {
            25
        } else if rule == Rule::LossyIoInDigest {
            14
        } else if matches!(rule,
            Rule::NestedLinearScan | Rule::UncheckedSliceCopyCast | Rule::UncheckedSymbolUnderscoreStrip
        ) {
            13
        } else if matches!(rule,
            Rule::UnboundedWithCapacity | Rule::Stage0UnsupportedStd | Rule::UnorderedMapIterInCodegen
        ) {
            12
        } else if matches!(rule,
            Rule::BoolStateAcrossTry | Rule::UncheckedNanPartialCmpSort | Rule::TransmuteLifetimeExtend
        ) { 3 } else { 2 };
        assert_eq!(rule.version(), version);
        assert_eq!(rule.exempt(), if safety { TestBits::NONE } else { TestBits::ANY });
        assert!(!rule.typed());
        for (step, level) in [
            (Step::Rust, Level::Off),
            (Step::Suggest, Level::Off),
            (Step::Edition, Level::Error),
            (Step::Strict, Level::Error),
        ] {
            assert_eq!(step.rules().runs(rule), level == Level::Error, "{name}");
            assert_eq!(step.levels().of(rule), level, "{name}");
        }
        let root = fixture_text(format_args!("#![deny(blaze::{lint_name})]\n"));
        let marks = RootMarks::read(&root);
        assert!(marks.denies(rule));
        assert!(marks.rules(Step::Rust.rules()).runs(rule));
        assert_eq!(marks.levels(Step::Rust.levels()).of(rule), Level::Error);
    }
    assert!(crate::pgo::is_perf_rule(Rule::NestedLinearScan));
}

#[test]
fn budget_breaks_use_the_body_after_ranges_casts_and_block_operands() {
    let only = RuleSet::only(&[Rule::FailOpenBudgetBreak]);
    for text in [
        "fn f() -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> {
            for steps in 0.. {
                for _ in 0..({ if steps >= MAX_STEPS { break; } 1 }) {}
                ()
            }
            {}
            Ok(())
        }",
        "fn f() -> Result<()> { for steps in 0.. { for _ in { if steps >= MAX_STEPS { break; } iter } {} () } {} Ok(()) }",
        "fn f() -> Result<()> { for steps in 0.. { while ({ if steps >= MAX_STEPS { break; } ready }) {} () } {} Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..({ for _ in 0..(n) { break; } limit }) { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } } *out = 1; Ok(()) }",
        "fn f() -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } } (); Ok(()) }",
        "fn f() -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } } [0]; Ok(()) }",
        "fn f() -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } } { work(); } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0.. { if steps >= MAX_STEPS { break; } tick(); } { work(); } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..'bound: { break 'bound 100 } { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..loop { break 100 } { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 'a: loop { break 'a xs } { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { while loop { break true } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while let () = for x in xs {} { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..({ limit }) { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..({ loop { break; } limit }) { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..({ loop { break limit; } }) { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { for steps in 0..({ if fast { a } else { b } }) { if steps >= MAX_STEPS { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as *const Option<u8> { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as &{ pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as &out { pos: f32, ..R } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as &mut { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as &uniq { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as &'a out { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as *mut { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as *const { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == q as fn() -> { pos: f32 } { if fuel == 0 { break; } } Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as *const <T as Trait>::Assoc<u8> { if steps >= MAX_STEPS { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as fn() -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as fn() -> &'static dyn Fn() -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &uniq Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &uniq &&Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &out Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &out<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &uniq<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &dyn (Send) + Fn() -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &dyn (Send) + Fn() -> ! { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &'static dyn Send + Fn() -> ! { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &dyn Send + 'static + for<'a> core::ops::FnOnce(&'a u8) -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &'static uniq dyn FnMut(u8) -> ! { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &dyn Fn() -> Option<u8> + 'static { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as &dyn Fn() + Send { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        r#"fn f(out: &mut u8) -> Result<()> { while p == q as unsafe extern "C" fn(u8) -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }"#,
        "fn f(out: &mut u8) -> Result<()> { while p == q as for<'a> fn(&'a u8) -> Option<u8> { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as ! { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        "fn f(out: &mut u8) -> Result<()> { while p == q as fn() -> ! { if fuel == 0 { break; } } *out = 1; Ok(()) }",
        r#"fn f(out: &mut u8) -> Result<()> { while p == q as unsafe extern "C" fn() -> ! { if fuel == 0 { break; } } *out = 1; Ok(()) }"#,
        "fn f() -> Result<()> { while { flags }[0] { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while !{ ready() } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while { get_fn }() { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while let Some(_) = &mut { next() } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == &raw mut { next() } { if fuel == 0 { break; } } Ok(()) }",
        "fn f() -> Result<()> { while p == &raw const { next() } { if fuel == 0 { break; } } Ok(()) }",
        "fn f(x: E) -> Result<()> { while let E::A { .. } | E::B { .. } = x { if fuel == 0 { break; } } Ok(()) }",
        "fn f(x: E) -> Result<()> { while ready && let E::A { .. } | E::B { .. } = x { if fuel == 0 { break; } } Ok(()) }",
        "fn f(x: (u8, [E; 1]), y: E) -> Result<()> {
            while ready && let (0..=2, [E::A { .. }]) | (3, [E::B { .. }]) = x
                && let E::A { .. } | E::B { .. } = y {
                if fuel == 0 { break; }
            }
            Ok(())
        }",
        "fn f(raw: bool) -> Result<()> { while raw { if fuel == 0 { break; } } { work(); } Ok(()) }",
        "fn f(r#mut: bool) -> Result<()> { while r#mut { if fuel == 0 { break; } } { work(); } Ok(()) }",
        "fn f() -> Result<()> { while flag { if fuel == 0 { break; } } (x); Ok(()) }",
    ] {
        assert_eq!(found(&only, text, FILE), [("fail-open-break", "break")], "{text}");
    }
}

#[test]
fn budget_breaks_distinguish_long_range_bounds_from_long_loop_bodies() {
    let only = RuleSet::only(&[Rule::FailOpenBudgetBreak]);
    for (prefix, suffix) in [
        ("0..{ ", "if steps >= MAX_STEPS { break; } } { work(); } Ok(()) }"),
        ("0..({ ", "limit }) { if steps >= MAX_STEPS { break; } } Ok(()) }"),
    ] {
        let mut text = FixedString::<8192>::new();
        assert_eq!(text.write_str("fn f() -> Result<()> { for steps in "), Ok(()));
        assert_eq!(text.write_str(prefix), Ok(()));
        for _ in 0..1025 {
            assert_eq!(text.write_str("tick();"), Ok(()));
        }
        assert_eq!(text.write_str(suffix), Ok(()));
        assert_eq!(found(&only, &text, FILE), [("fail-open-break", "break")], "{suffix}");
    }
}

#[test]
fn budget_breaks_distinguish_outer_labels_from_range_bound_labels() {
    let only = RuleSet::only(&[Rule::FailOpenBudgetBreak]);
    let body = "fn f() -> Result<()> {
        'outer: for steps in 0.. {
            loop {
                if steps >= MAX_STEPS { break 'outer; }
                break;
            }
            tick()
        }
        { work(); }
        Ok(())
    }";
    assert_eq!(found(&only, body, FILE), [("fail-open-break", "break")]);

    let bound = "fn f() -> Result<()> {
        for steps in 0..({
            'inner: loop {
                if retry() { continue 'inner; }
                break 'inner;
            }
            limit
        }) {
            if steps >= MAX_STEPS { break; }
        }
        Ok(())
    }";
    assert_eq!(found(&only, bound, FILE), [("fail-open-break", "break")]);

    let condition = "fn f() -> Result<()> {
        for steps in 0..({ 'inner: while { ready() } { break 'inner; } limit }) {
            if steps >= MAX_STEPS { break; }
        }
        Ok(())
    }";
    assert_eq!(found(&only, condition, FILE), [("fail-open-break", "break")]);

    let nested = "fn f() -> Result<()> {
        for steps in 0..({ 'bound: loop {
            'inner: { break 'inner; }
            break 'bound limit;
        } }) {
            if steps >= MAX_STEPS { break; }
        }
        Ok(())
    }";
    assert_eq!(found(&only, nested, FILE), [("fail-open-break", "break")]);

    let sibling = "fn f() -> Result<()> {
        'inner: for steps in 0.. {
            if steps >= MAX_STEPS {
                'inner: loop { break 'inner; }
                break 'inner;
            }
            tick()
        }
        { work(); }
        Ok(())
    }";
    assert_eq!(found(&only, sibling, FILE), [("fail-open-break", "break")]);
}

#[test]
fn edition_module_diagnostics_pin_ranges_kinds_and_advice() {
    let alloc = blaze_own::testing::heap().alloc();
    for (template, text, control, kind, range, hint) in [
        (
            Template::FailOpenBudgetBreak,
            "fn f() -> Result<bool, E> { loop { if steps >= MAX_STEPS { break; } } Ok(false) }",
            "fn f() -> Result<bool, E> { loop { if steps >= MAX_STEPS { return Err(Limit); } } Ok(false) }",
            "fail-open-break", "break", "explicit `Err(..)` limit error",
        ),
        (
            Template::BoolStateAcrossTry,
            "impl Db { fn f(&mut self) { self.in_tx = true; self.flush()?; self.in_tx = false; } }",
            "impl Db { fn f(&mut self) { self.in_tx = true; let r = self.flush(); self.in_tx = false; r?; } }",
            "bool-across-try", "self.in_tx = true", "RAII rollback",
        ),
        (
            Template::LossyIoInDigest,
            "fn listing_digest() { for e in fs::read_dir(p)?.flatten() { visit(e); } }",
            "fn listing_digest() { for e in fs::read_dir(p)? { visit(e?); } }",
            "read-dir-flatten", "flatten", "directory entry errors",
        ),
        (
            Template::NestedLinearScan,
            "fn f() { for x in items { Vec::contains(&xs, &x); } }",
            "fn f() { for x in 0..8 { Vec::contains(&xs, &x); } }",
            "ufcs-linear-scan", "Vec::contains(&xs, &x)", "linear scan inside a loop",
        ),
        (
            Template::UncheckedAlignRound,
            "fn round(x: usize) -> usize { (x + 7) & !7 }",
            "fn round(x: usize) -> Option<usize> { x.checked_add(7).map(|v| v & !7) }",
            "unchecked-align-round", "(x + 7) & !7", "checked_add",
        ),
        (
            Template::BrandedAllocNew,
            "fn make() { BrandedAlloc::<A>::new(a, brand); }",
            "fn make() { BrandedAlloc::scope(a, |alloc| consume(alloc)); }",
            "branded-alloc-new", "BrandedAlloc::<A>::new", "BrandedAlloc::scope",
        ),
        (
            Template::UncheckedSliceCopyCast,
            "fn read<T>(p: &[u8]) -> &[T] where T: Copy { unsafe { slice::from_raw_parts(p.as_ptr().cast::<T>(), 1) } }",
            "fn read<T: Copy>(p: &[T]) -> &[T] { unsafe { slice::from_raw_parts(p.as_ptr(), p.len()) } }",
            "unchecked-slice-copy-cast", "from_raw_parts", "FromBytes",
        ),
        (
            Template::UncheckedSymbolUnderscoreStrip,
            "fn resolve_symbol(name: &str) { name.strip_prefix('_'); }",
            "fn resolve_symbol(name: &str) { if is_macho { name.strip_prefix('_'); } }",
            "unchecked-symbol-underscore-strip", "strip_prefix", "Mach-O",
        ),
        (
            Template::UncheckedNanPartialCmpSort,
            "fn sort(xs: &mut [f64]) { xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
            "fn sort(xs: &mut [f64]) { xs.sort_by(f64::total_cmp); }",
            "unchecked-nan-partial-cmp-sort", "sort_by", "total_cmp",
        ),
        (
            Template::TransmuteLifetimeExtend,
            "fn f() { let a: Alloc<'static> = unsafe { core::mem::transmute(x) }; }",
            "fn f() { let a: Alloc<'_> = unsafe { core::mem::transmute(x) }; }",
            "transmute-lifetime-extend", "transmute", "use-after-free",
        ),
    ] {
        let rules = RuleSet::only(&[template.rule()]);
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: FILE };
        let mut scratch = crate::Scratch::new_in(alloc);
        let variants = Variants::new_in(alloc);
        let Ok(run) = crate::lint_in_scratch(&rules, &unit, &variants, 0, &mut scratch, &mut out)
        else { panic!("lint edition fixture failed") };
        assert_eq!(run.walk_visits, crate::index(run.tokens));
        assert_eq!(out.list.len(), 1, "{text}");
        let finding = &out.list[0];
        assert_eq!(finding.template, template);
        assert_eq!(crate::kind_of(template, out.args_of(finding)), Some(kind));
        assert_eq!(finding.range.of(text), range);
        let rendered = message(&rules, text, &out, finding);
        assert!(rendered.contains(hint), "{rendered}");
        with alloc = alloc {
            assert_partitioned_findings(text, FILE, template, &[(template, finding.range.start, finding.range.end)]);
        }
        assert!(found(&rules, control, FILE).is_empty(), "{control}");
        for test in [TestBits::CFG, TestBits::ATTR] {
            let hits = found(&rules, text, Scope::file(test, false, false));
            assert_eq!(hits.is_empty(), template.rule().exempt() == TestBits::ANY, "{text}");
        }
    }
}

#[test]
fn strict_module_rules_are_registered_with_deny_defaults() {
    for (rule, template, id, name, lint) in [
        (Rule::SwallowedErrorCause, Template::SwallowedErrorCause, 100, "swallowed-error-cause", "swallowed_error_cause"),
        (
            Rule::IncompleteKeyHashDestructure,
            Template::IncompleteKeyHashDestructure,
            114,
            "incomplete-key-hash-destructure",
            "incomplete_key_hash_destructure",
        ),
    ] {
        assert_eq!(rule.id(), id);
        assert_eq!(template.id(), id + crate::rules::TEMPLATE_BASE);
        assert_eq!(template.rule(), rule);
        assert_eq!(rule.name(), name);
        assert_eq!(rule.lint(), Some(lint));
        assert_eq!(Rule::from_name(name), Some(rule));
        assert_eq!(Rule::from_lint(lint), Some(rule));
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert_eq!(step.rules().runs(rule), matches!(step, Step::Edition | Step::Strict));
            assert_eq!(step.levels().of(rule), Level::Error);
        }
    }
}

#[test]
fn lossy_map_err_denies_discarded_bindings() {
    let rule = Rule::LossyMapErr;
    assert_eq!(rule.version(), 49);
    assert_eq!(Rule::SwallowedErrorCause.version(), 49);
    assert_eq!(Rule::DiscardedError.version(), 16);
    assert_eq!(rule.id(), 135);
    assert_eq!(Template::LossyMapErr.id(), crate::TEMPLATE_BASE + rule.id());
    assert_eq!(Template::LossyMapErr.rule(), rule);
    assert_eq!(Rule::from_name("lossy-map-err"), Some(rule));
    assert_eq!(Rule::from_lint("lossy_map_err"), Some(rule));
    for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
        let active = matches!(step, Step::Edition | Step::Strict);
        assert_eq!(step.rules().runs(rule), active);
        assert_eq!(step.levels().of(rule), if active { Level::Error } else { Level::Off });
    }
    let denied = RootMarks::read("#![deny(blaze::lossy_map_err)]");
    assert!(denied.rules(Step::Rust.rules()).runs(rule));
    assert_eq!(denied.levels(Levels::ADVICE).of(rule), Level::Error);

    let only = RuleSet::only(&[rule]);
    for (text, binding) in [
        ("pub comptime fn f() -> type { r |> map_err(|_| Bad) }", "_"),
        ("fn f() { r |> Result::map_err(|_| Bad) }", "_"),
        ("fn f() { r |> core::result::Result::map_err(|_| Bad) }", "_"),
        ("fn f() { r |> normalize() |> map_err(_, move |_e: Error| Bad) }", "_e"),
        ("fn f() { r.match { Ok(v) => v, Err(e) => retry(e) |> map_err(|_| Bad) } }", "_"),
        ("fn f() { read().map_err(|_| ()) }", "_"),
        ("fn f() { read().map_err(|_| { () }) }", "_"),
        ("fn f() { read().map_err(move |_e: Foo| { /* ignored */ }) }", "_e"),
        ("fn f() { read().map_err(|_| {}) }", "_"),
        ("fn f() { read().map_err(|_| (),) }", "_"),
        ("fn f() { read().map_err(|_| -> () { log(); }) }", "_"),
        ("fn f() { read().map_err(|_| MyErr::Failed) }", "_"),
        ("fn f() { read().map_err(|_e| MyErr::Bad) }", "_e"),
        ("fn f() { read().map_err(move |_err| MyErr::Bad) }", "_err"),
        ("fn f() { read().map_err(|_e: Foo| MyErr::Bad) }", "_e"),
        ("fn f() { read().map_err(|_: Foo| { MyErr::Failed }) }", "_"),
        ("fn f() { read()\n . map_err (\n move /* why */ | _err : Foo<A, B> |\n { MyErr::Bad },\n ) }", "_err"),
        ("fn f() { read().map_err(|_e| { /* _e */ MyErr::Bad }); use_it(_e); }", "_e"),
        ("fn f() { read().map_err(|_e| other._e) }", "_e"),
        ("fn f() { read().map_err(|_e| errors::_e) }", "_e"),
        ("fn f() { read().map_err(|r#_e| E::Bad) }", "r#_e"),
        ("fn f() { read().r#map_err(|_| E::Bad) }", "_"),
        ("fn f() { read().map_err(|_| { return E::Bad; }) }", "_"),
        ("fn f() { read().map_err(|_e| { let _e = replacement(); wrap(_e) }) }", "_e"),
        ("fn f() { read().map_err(|_e| other.map_err(|_e| wrap(_e))) }", "_e"),
        ("fn f() { read().map_err(|_e| other.map(|_e| wrap(_e))) }", "_e"),
        ("fn f() { read().map_err(|_e| other.map(|_e: Foo| wrap(_e))) }", "_e"),
        (r#"fn f() { read().map_err(|_e| format!("{{_e}}")) }"#, "_e"),
        (r#"fn f() { read().map_err(|_e| "{_e}") }"#, "_e"),
        ("fn f() { let c = '\"'; read().map_err(|_e| E::Char('}')) }", "_e"),
    ] {
        assert_eq!(found(&only, text, FILE), [("lossy-map-err", binding)], "{text}");
    }
    let allowed = "#[allow(blaze::lossy_map_err)] fn f() { read().map_err(|_| E::Bad) }";
    assert!(found(&only.with(Rule::SwallowedErrorCause), allowed, FILE).is_empty());
    let nested = "fn f() { read().map_err(|_outer| wrap(_outer, other().map_err(|_inner| E::Bad))) }";
    assert_eq!(found(&only, nested, FILE), [("lossy-map-err", "_inner")]);
}

#[test]
fn result_cost_rules_are_advice_and_render_actionable_messages() {
    let text = "enum ReadError { Bad([u8; 128]) } fn f() { x.ok_or(make_err(x)) }";
    for (rule, template, lint_name, hint) in [
        (Rule::EagerOkOrConstruct, Template::EagerOkOrConstruct, "eager_ok_or_construct", ".ok_or_else(||"),
        (Rule::LargeResultErr, Template::LargeResultErr, "large_result_err", "Box<"),
    ] {
        assert_eq!(template.rule(), rule);
        assert_eq!(Rule::from_name(template.kind()), Some(rule));
        assert_eq!(Rule::from_lint(lint_name), Some(rule));
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert_eq!(step.rules().runs(rule), matches!(step, Step::Edition | Step::Strict));
            assert_eq!(step.levels().of(rule), Level::Advice);
        }
        let rules = RuleSet::only(&[rule]);
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: FILE };
        assert!(lint(&rules, &unit, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 1);
        let finding = &out.list[0];
        assert_eq!(finding.template, template);
        assert!(finding.fixes.is_empty());
        assert!(message(&rules, text, &out, finding).as_str().contains(hint));
    }
}

#[test]
fn eager_ok_or_construct_finds_calls_macros_and_structs() {
    let only = RuleSet::only(&[Rule::EagerOkOrConstruct]);
    for text in [
        "fn f() { x.ok_or(E::Short { what, at: self.at }) }",
        "fn f() { x.ok_or::<E>(E::Short { what, at: self.at }) }",
        "fn f() { x.ok_or((E::Short { a: 1 } as _)) }",
        "fn f() { x.ok_or(make_err(x)) }",
        "fn f() { x.ok_or(E::Tuple(a, b)) }",
        "fn f() { x.ok_or(Foo::bar(a)) }",
        "fn f() { x.ok_or(x.to_err()) }",
        "fn f() { x.ok_or::<E>(source().to_err::<A, B>()) }",
        r#"fn f() { x.ok_or(format!("bad: {}", n)) }"#,
        "fn f() { x.ok_or((E::Short { what, at: self.at })) }",
        "fn f() { x. /* why */ ok_or ( { make_err(a, b) }, )? }",
    ] {
        assert_eq!(found(&only, text, FILE), [("eager-ok-or-construct", "ok_or")], "{text}");
    }
}

#[test]
fn eager_ok_or_construct_skips_cheap_values_and_lazy_calls() {
    none(Rule::EagerOkOrConstruct, &[
        "fn f() { x.ok_or(E::Eof); x.ok_or(E::Short) }",
        r#"fn f() { x.ok_or(0); x.ok_or(0u32); x.ok_or("msg"); x.ok_or(true) }"#,
        "fn f() { x.ok_or(local_err); x.ok_or(self.err); x.ok_or(&err); x.ok_or(*err) }",
        "fn f() { x.ok_or((err)); x.ok_or({ E::Eof }) }",
        "fn f() { x.ok_or(if cond { E::A } else { E::B }) }",
        "fn f() { x.ok_or(match x { true => E::A, false => E::B }) }",
        "fn f() { x.ok_or(E::Eof as _); x.ok_or(local_copy as _) }",
        "x.ok_or(); x.ok_or(,); x.ok_or(())",
        "x.ok_or::<E",
        "x.ok_or(E::Short {",
        "stringify!(x.ok_or(make_err())",
        "macro_rules! m { () => { x.ok_or(make_err()) } }",
        "fn f() { x.ok_or(|| make_err()); x.ok_or((a, b)); x.ok_or(arr[0]) }",
        "fn f() { stringify!(x.ok_or(make_err())); }",
        "fn f() { x.ok_or_else(|| E::Short { what, at: self.at }) }",
        "fn f() { ok_or(make_err(x)); Option::ok_or(x, make_err(x)) }",
        r#"fn f() { let s = "x.ok_or(make_err())"; /* x.ok_or(E::Bad(x)) */ }"#,
    ]);
}

#[test]
fn result_cost_suppression_is_local_to_the_named_rule_and_item() {
    let rules = RuleSet::only(&[Rule::EagerOkOrConstruct, Rule::LargeResultErr]);
    for attr in ["expect", "allow"] {
        let text = fixture_text(format_args!(
            "#[{attr}(blaze::large_result_err)] enum HiddenErr {{ A([u8; 65]) }}
             #[{attr}(blaze::eager_ok_or_construct)] fn hidden() {{ x.ok_or(make_err()) }}
             #[{attr}(blaze::eager_ok_or_construct)] enum VisibleErr {{ A([u8; 65]) }}
             #[{attr}(blaze::large_result_err)] fn visible() {{ x.ok_or(make_err()) }}"
        ));
        let rows = found(&rules, text.as_str(), FILE);
        assert_eq!(rows.len(), 2);
        assert!(rows.contains(&("large-result-err", "VisibleErr")));
        assert!(rows.contains(&("eager-ok-or-construct", "ok_or")));
    }
}

#[test]
fn large_result_err_finds_wide_variants_and_multiple_inline_errors() {
    let only = RuleSet::only(&[Rule::LargeResultErr]);
    for (text, name) in [
        ("enum HeadRecordError { OpaqueOwner { error: FillError } }", "HeadRecordError"),
        ("enum HeadRecordError { OpaqueOwner { key: ItemKey, owner: ItemKey, error: super::fill::FillError } }", "HeadRecordError"),
        (
            "enum HeadRecordError { OpaqueOwner { error: FillError, path: String, offset: usize },
                                    Decode { error: DecodeError, at: usize }, Io(IoError) }",
            "HeadRecordError",
        ),
        ("enum ReadErr { Fill(FillError), Decode(DecodeErr) }", "ReadErr"),
        ("enum ReadErr { Both(Option<crate::FillError>, DecodeErr) }", "ReadErr"),
        ("enum ReadErr { Bad(Option<[u16; 0x21]>) }", "ReadErr"),
        ("enum ReadErr { Bad([u128; 18446744073709551615], u8) }", "ReadErr"),
        ("enum ReadErr<'a> { Bad(&'a [u8], &'a dyn Display, &'a str, String, [u8; 32]) }", "ReadErr"),
        ("enum ParseError { Large([u8; 128]) }", "ParseError"),
        ("enum IoErr { Large(String, Vec<u8>, PathBuf, [u8; 32]) }", "IoErr"),
        ("enum ErrorKind { Bad { data: (u128, [u64; 7]) } }", "ErrorKind"),
        ("struct Payload([u8; 65]); enum ReadErr { Bad(Payload) }", "ReadErr"),
        ("enum ReadErr { Bad(Body) } enum Body { Data { bytes: [u32; 17] } }", "ReadErr"),
    ] {
        assert_eq!(found(&only, text, FILE), [("large-result-err", name)], "{text}");
    }
}

#[test]
fn large_result_err_skips_small_payloads_indirection_and_non_errors() {
    none(Rule::LargeResultErr, &[
        "enum ReadErr { Short { at: usize }, Corrupt { tag: u8, at: usize } }",
        "enum ErrorCode { Missing, Invalid, Other }",
        "enum ReadError { A(String), B(String), C(String), D(usize) }",
        "enum ReadError { Limit([u64; 8]) }",
        "enum ReadError { Words([usize; 9]) }",
        "enum ReadErr<'a> { Bad(&'a [u8], &'a dyn Display, &'a str, String) }",
        "enum IoErr { Large(String, Vec<u8>, PathBuf) }",
        "enum ReadErr<'a> { Message(&'a str, usize), Other(Option<String>) }",
        "enum HeadRecordError { OpaqueOwner { error: Box<FillError> }, Decode(Box<DecodeError>) }",
        "enum ReadErr { A(Arc<FillError>), B(Rc<DecodeError>), C(NonNull<IoErr>) }",
        "enum ReadErr<'a> { A(&'a FillError), B(&'a mut DecodeError), C(*const IoErr), D(*mut IoErr) }",
        "enum BigState { A([u8; 256]), B(String, String, String) }",
        "enum Terrain { Bad(FillError, DecodeError) }",
        "struct SmallError(u8); enum ReadErr { Small(SmallError, String, String) }",
        "enum ReadErr { Bad(Body) } struct Body(Box<ReadErr>);",
        "enum ReadErr { Bad(Body) } struct Body(Body);",
        "enum ReadErr { Bad(Option<Box<FillError>>, std::sync::Arc<DecodeError>) }",
        "enum ReadErr { Bad([u8; 0], [u8; 64]) }",
        "struct TinyError(u8); enum ReadErr { Bad { error: TinyError } }",
        "enum ReadErr { Bad { error: Option<Box<FillError>> } }",
        "enum ReadErr { Bad { error: [FillError; 0] } }",
        "enum ReadErr { Bad { error: Box<",
        "stringify!(enum ReadErr { Bad([u8; 128]) });",
        "mod m { struct Body([u8; 128]); } enum ReadErr { Bad(Body) }",
    ]);
}

#[test]
fn lossy_map_err_owns_discarded_bindings_once() {
    let rules = RuleSet::only(&[Rule::SwallowedErrorCause, Rule::LossyMapErr]);
    let text = concat!(
        "fn f() { a.map_err(|_| E::Bad); b.map_err(|_e| E::Bad); c.map_err(|_unit| ());\n",
        "         d.map_err(|cause| E::Bad); e.map_err(|_typed: Foo| E::Bad); }\n",
        "#[cfg(test)]\nfn t() { f.map_err(|_test| E::Bad); }",
    );
    assert_eq!(found(&rules, text, FILE), [
        ("lossy-map-err", "_"),
        ("lossy-map-err", "_e"),
        ("lossy-map-err", "_unit"),
        ("lossy-map-err", "cause"),
        ("lossy-map-err", "_typed"),
        ("swallowed-error-cause", "_test"),
    ]);
}

#[test]
fn map_err_test_exemption_only_applies_to_lossy_map_err() {
    let lossy = RuleSet::only(&[Rule::LossyMapErr]);
    let swallowed = RuleSet::only(&[Rule::SwallowedErrorCause]);
    let both = RuleSet::only(&[Rule::LossyMapErr, Rule::SwallowedErrorCause]);
    let discarded = "#[test] fn t() { r.map_err(|cause| Bad); }";
    let preserved = "#[test] fn t() { r.map_err(|cause| wrap(cause)); }";
    assert!(found(&lossy, discarded, FILE).is_empty());
    for rules in [&swallowed, &both] {
        assert_eq!(found(rules, discarded, FILE), [("swallowed-error-cause", "cause")]);
        assert!(found(rules, preserved, FILE).is_empty());
    }
}

#[test]
fn map_err_tracks_reads_of_the_original_cause() {
    for rule in [Rule::SwallowedErrorCause, Rule::LossyMapErr] {
        let only = RuleSet::only(&[rule]);
        for (text, pattern) in [
            ("fn f() { Result::map_err(r, |_| Bad) }", "_"),
            ("fn f() { core::result::Result::map_err(r, |e| Bad) }", "e"),
            ("fn f() { std::result::Result::map_err(read::<A, B>(x, y), (move |e| Bad),) }", "e"),
            ("fn f() { Result::<T, E>::map_err::<B, _>(read(e), |e| Bad) }", "e"),
            ("fn f() { r.map_err(|E| core::mem::size_of::<E>()) }", "E"),
            ("fn f() { r.map_err(|E| make::<Option<E>, T>()) }", "E"),
            ("fn f() { r.map_err(|e| { fn inner() { use crate::e; e(); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { fn inner() -> e { make() } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { fn inner() { s.map_err(|x| pair(e(), x)); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { let f: fn(u8) -> u8 = id; Bad }) }", "e"),
            ("fn f() { r.map_err(|mut e| { { e = replacement(); } wrap(e) }) }", "e"),
            ("fn f() { r.map_err(|mut e| { if flag { { e = other(); } log(e); } Bad }) }", "e"),
            ("fn f() { r.map_err(|mut e| { { let x = 1; { e = make(x); } } wrap(e) }) }", "e"),
            ("fn f() { r.map_err(|_: Error| Bad) }", "_"),
            ("fn f() { r.map_err(|_e: Error| Bad) }", "_e"),
            ("fn f() { r.map_err(|(_, _): (A, B)| Bad) }", "(_, _)"),
            ("fn f() { r.map_err(|e| { fn inner(e: u8) -> u8 { e } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { if let Some(e) = &&other { log(e); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { if let Some(e) = x as &Option<u8> && *e == 0 { log(e); } Bad }) }", "e"),
            ("fn f<'a>() { r.map_err(|e| { if let Some(e) = x as &'a mut Option<u8> && *e == 0 { log(e); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { if let Some(e) = x as &&Option<u8> && *e == 0 { log(e); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { if p == q as fn() -> ! && let Some(e) = x { log(e); } Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { if let Some(e) = x && let Some(f) = &&e { log(f); } Bad }) }", "e"),
            ("fn f() { r.map_err(|mut e| { e = replacement(); Bad }) }", "e"),
            ("fn f() { r.map_err(|mut e| { e = replacement(); e }) }", "e"),
            ("fn f() { r.map_err(|mut e| { e = <Pair<A, B>>::default(); wrap(e) }) }", "e"),
        ] {
            assert_eq!(found(&only, text, FILE), [(rule.name(), pattern)], "{text}");
        }
        let nested = "fn f() { Result::map_err(s.map_err(|inner| Bad), |outer| Bad) }";
        assert_eq!(found(&only, nested, FILE), [(rule.name(), "inner"), (rule.name(), "outer")]);
        let item = "fn f() { r.map_err(|e| { fn inner() { s.map_err(|x| Bad); } wrap(e) }) }";
        assert_eq!(found(&only, item, FILE), [(rule.name(), "x")]);
        none(rule, &[
            "fn f() { r.map_err(|_e: Error| wrap(_e)) }",
            "fn f() { r.map_err(|e| { if let Some(e) = &e { log(e); } Bad }) }",
            "fn f() { r.map_err(|e| { if let Some(e) = &&e { log(e); } Bad }) }",
            "fn f() { r.map_err(|e| { if let Some(x) = e as &Option<u8> && *x == 0 { log(x); } Bad }) }",
            "fn f() { r.map_err(|e| { if let Some(e) = &&mut e { log(e); } Bad }) }",
            "fn f() { r.map_err(|e| { if let e = x == &&e { log(e); } Bad }) }",
            "fn f() { r.map_err(|e| Result::map_err(retry(e), |e| wrap(e))) }",
            "fn f() { Result::map_err(r, |e| wrap(e)) }",
            "fn f() { r.map_err(|E| wrap::<Option<E>, T>(E)) }",
            "fn f() { core::result::Result::map_err(r, Into::into) }",
            "fn f() { Result::map_err(xs.binary_search(k), |_| Missing) }",
            "fn f() { other::Result::map_err(r, |_| Bad) }",
            "fn f() { map_err(r, |_| Bad) }",
            "fn f() { r.map_err(|e| { fn inner() { use crate::e; e(); } wrap(e) }) }",
            "fn f() { r.map_err(|e| { let f: fn(u8) -> u8 = id; f(e) }) }",
            "fn f() { r.map_err(|e| { take(id as fn(u8) -> u8, { wrap(e) }) }) }",
            "fn f() { r.map_err(|mut e| { { e = wrap(e); } Bad }) }",
            "fn f() { r.map_err(|mut e| { { let mut e = x; e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag { { e = other(); } } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag {} else { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match x { A => { e = other(); } B => {} } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { while flag { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { for x in xs { e = x; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { if flag { break; } e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let f = || { e = other(); }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { s.map_err(|x| { e = other(); wrap(x) }); wrap(e) }) }",
            "fn f() { r.map_err(|(_, e): (A, B)| wrap(e)) }",
            "fn f() { r.map_err(|e| { fn inner(e: u8) -> u8 { e } inner(e) }) }",
            "fn f() { r.map_err(|mut e| { e = wrap(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { e = <Pair<A, B>>::convert(e); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { e = if <Pair<A, B>>::test() { wrap(e) } else { other() }; e }) }",
            "fn f() { r.map_err(|mut e| { e = match <Pair<A, B>>::get() { Some(_) => wrap(e), None => other() }; e }) }",
            "fn f() { r.map_err(|mut e| { e = convert::<A, B>(e); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { e = <Pair<A, B>>::convert((a, b), |x, y| { log(x, y); wrap(e) }); Bad }) }",
            "fn f() { r.map_err(|mut e| { e += 1; Bad }) }",
            "fn f() { r.map_err(|mut e| { e.push(x); Bad }) }",
            "fn f() { r.map_err(|e| { *e = replacement(); Bad }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = replacement(); } e }) }",
            "fn f() { r.map_err(|e| e == other) }",
        ]);
    }
}

#[test]
fn map_err_only_loses_the_cause_after_definite_writes() {
    for rule in [Rule::SwallowedErrorCause, Rule::LossyMapErr] {
        let only = RuleSet::only(&[rule]);
        for text in [
            "fn f() { r.map_err(|e| { let _ = stringify!(e); Bad }) }",
            "fn f() { r.map_err(|e| { let _ = quote! { e }; Bad }) }",
            "use quote::quote; fn f() { r.map_err(|e| quote!(e)) }",
            "fn f() { dbg!({ macro_rules! quote { ($x:expr) => { $x } } }); r.map_err(|e| quote!(e)) }",
            r#"fn f() { dbg!({ macro_rules! write { ($d:expr, $s:literal) => { $s } } r.map_err(|e| write!((), "{e}")) }); }"#,
            r#"fn f() { r.map_err(|e| alloc::write!((), "{e}")) }"#,
            "macro_rules! quote { ($x:expr) => { wrap($x) }; } fn f() { r.map_err(|e| quote::quote!(e)) }",
            r#"macro_rules! write { ($dst:expr, $s:literal) => { $s }; } fn f() { r.map_err(|e| write!((), "{e}")) }"#,
            r#"macro_rules! panic { ($s:literal) => { $s }; } fn f() { r.map_err(|e| panic!("{e}")) }"#,
            r#"mod m { #[macro_export] macro_rules! format { ($s:literal) => { $s }; } }
                fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| { macro_rules! format { ($s:literal) => { $s }; } format!("{e}") }) }"#,
            r#"fn f() { r.map_err(|e| dbg!({ macro_rules! format { ($s:literal) => { $s }; } format!("{e}") })) }"#,
            r#"use other::render as format; fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"fn f() { dbg!({ use other::render as format; r.map_err(|e| format!("{e}")) }); }"#,
            r#"fn f() { dbg!({ r.map_err(|e| write!((), "{e}")); use other::render as write; }); }"#,
            r#"fn f() {
                dbg!({ use other::{item, render as format}; r.map_err(|e| format!("{e}")) });
                s.map_err(|cause| format!("{cause}"))
            }"#,
            r#"fn f() {
                dbg!({
                    macro_rules! format { ($s:literal) => { $s }; }
                    macro_rules! format { ($s:literal) => { $s }; }
                    { macro_rules! format { ($s:literal) => { $s }; } }
                    r.map_err(|e| format!("{e}"))
                });
                s.map_err(|cause| format!("{cause}"))
            }"#,
            "fn f() { r.map_err(|e| { macro_rules! unused { ($e:expr) => { $e } } Bad }) }",
            "fn f() { r.map_err(|e| { dbg!({ macro_rules! quote { ($x:expr) => { $x } } }); quote!(e) }) }",
            "fn f() { r.map_err(|e| { let _ = quote! { #[e] fn g() {} }; Bad }) }",
            "fn f() { r.map_err(|e| { let _ = quote_spanned! { span => e }; Bad }) }",
            "fn f() { r.map_err(|e| { let (e,) = other(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { (e) = replacement(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { (e, _) = pair(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { S { f: e } = make(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { (_, (e, _)) = nested(); Bad }) }",
            r#"fn f() { r.map_err(|mut e| { #[cfg(feature = "x")] [e] = [other()]; Bad }) }"#,
            "fn f() { r.map_err(|mut e| { #[cfg_attr(all(), cfg(any()))] [e] = [other()]; Bad }) }",
            "fn f() { r.map_err(|mut e| { let _ = e = other(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { for _ in 0.. { tick() } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { for _ in 0..{ n } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { for _ in 0..={ n } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = (e, _) = pair(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = (e) = other(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = S { f: e } = make(); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { consume(e = other()); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| pair(e = other(), e)) }",
            "fn f() { r.map_err(|mut e| pair(e = <Pair<A, B>>::default(), e)) }",
            "fn f() { r.map_err(|mut e| pair((e, _) = other(), e)) }",
            "fn f() { r.map_err(|mut e| { if flag || { other() } { e = a; } else { e = b; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = a; } else { e = b; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { e = a; } else if y { (e) = b; } else { e = c; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { if y { e = a } else { e = b } } else { e = c } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match flag { true => { e = a; } false => { e = b; } } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match x { A => e = a, B => e = b, C => e = c, } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match x { A if ok => e = a, B => e = b, A => e = c } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if x > 0 => e = a, _ => e = b } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if { e = a; x > 0 } => e = b, _ => e = c } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if { e = a; x > 0 } => wrap(e), _ => () } Bad }) }",
            "fn f() { r.map_err(|mut e| { match x { A => if y { e = a } else { e = b }, B => e = c } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { e = other(); break; } wrap(e) }) }",
            r#"fn f() { r.map_err(|mut e| { loop { e = other(); #[cfg(feature = "x")] break; break; } wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { loop { #[cfg(feature = "x")] { log(); } e = other(); break; } wrap(e) }) }"#,
            "fn f() { r.map_err(|mut e| { loop { let f = || { return; }; e = other(); break; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { let f = move || { return; }; e = other(); break; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { 'skip: { e = replacement(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { 'skip: { e = replacement(); break 'skip; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { tick(); e = a; if done { break; } } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { check::<A, B>({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { pair(flag && a < b, { e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { pair(flag && a < b, { e = other(); c } > ::LIMIT); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = x || check::<A, B>({ e = a; true }); e = b; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = x || check({ e = a; true }); e = b; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && { e = other(); true }; Bad }) }",
            "fn f() { r.map_err(|mut e| { let _ = x > &&{ e = other(); 0 }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if let Some(_) = { e = other(); opt } {} wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x < { e = other(); limit } {} wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _fut = async move { e = other(); }; Bad }) }",
        ] {
            assert_eq!(found(&only, text, FILE), [(rule.name(), "e")], "{text}");
        }
        none(rule, &[
            "macro_rules! quote { ($x:expr) => { wrap($x) }; } fn f() { r.map_err(|e| quote!(e)) }",
            "fn f() { r.map_err(|e| dbg!({ macro_rules! quote { ($x:expr) => { $x } } quote!(e) })) }",
            "fn f() { dbg!({ macro_rules! quote { ($x:expr) => { $x } } r.map_err(|e| quote!(e)) }); }",
            "fn f() { dbg!({ macro_rules! quote { ($x:expr) => { $x } }
                r.map_err(|e| quote!(e)); s.map_err(|e| quote!(e))
            }); }",
            r#"fn f() { r.map_err(|e| alloc::format!("{e}")) }"#,
            r#"#[cfg(any())] mod core {} fn f() { r.map_err(|e| core::format!("{e}")) }"#,
            r#"#[cfg(any())] mod m { #[macro_export] macro_rules! format { ($s:literal) => { $s }; } }
                fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"#[cfg(false)] #[macro_use] mod m { macro_rules! format { ($s:literal) => { $s }; } }
                fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"#[cfg(any())] macro_rules! format { ($s:literal) => { $s }; } fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"#[cfg(any(),)] macro_rules! format { ($s:literal) => { $s }; } fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"#[cfg(false,)] macro_rules! format { ($s:literal) => { $s }; } fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"#[cfg(any( ))] #[macro_export] macro_rules! format { ($s:literal) => { $s }; }
                fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"fn f() { dbg!({ #[cfg(false)] macro_rules! format { ($s:literal) => { $s }; } r.map_err(|e| format!("{e}")) }); }"#,
            r#"fn f() { dbg!({ use std::format; r.map_err(|e| format!("{e}")) }); }"#,
            "fn f() { dbg!({ use other::quote; r.map_err(|e| quote!(e)) }); }",
            r#"fn f() { r.map_err(|e| ::alloc::format!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| { macro_rules! format { ($s:literal) => { $s }; } std::format!("{e}") }) }"#,
            "macro_rules! stringify { ($x:expr) => { wrap($x) }; } fn f() { r.map_err(|e| stringify!(e)) }",
            "macro_rules! concat { ($x:expr) => { wrap($x) }; } fn f() { r.map_err(|e| concat!(e)) }",
            "fn f() { r.map_err(|e| other::quote!(e)) }",
            "fn f() { r.map_err(|mut e| { let _ = stringify!(e = other()); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = quote! { e = other(); }; wrap(e) }) }",
            "fn f() { r.map_err(|e| { let _ = quote! { #e }; Bad }) }",
            "fn f() { r.map_err(|e| { let _ = quote_spanned! { e.span() => err }; Bad }) }",
            "fn f() { r.map_err(|e| { let _ = quote_spanned! { span => #e }; Bad }) }",
            "fn f() { r.map_err(|mut e| { #[cfg(any())] { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { #[cfg(any())] e = other(); wrap(e) }) }",
            r#"fn f() { r.map_err(|mut e| { #[cfg(feature = "x")] [e] = [other()]; wrap(e) }) }"#,
            "fn f() { r.map_err(|mut e| { #[cfg_attr(all(), cfg(any()))] [e] = [other()]; wrap(e) }) }",
            "fn f() { r.map_err(|e| { #[cfg(any())] let (e,) = other(); wrap(e) }) }",
            "fn f() { r.map_err(|e| { #[cfg(any())] let e = other(); wrap(e) }) }",
            "fn f() { r.map_err(|e| { #[cfg(any())] let (e,) = wrap(e); Bad }) }",
            "fn f() { r.map_err(|e| { #[cfg(any())] let _ = wrap(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { (e, _) = pair(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { let _ = e = wrap(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { let _ = (e, _) = pair(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { let _ = S { f: e } = make(e); Bad }) }",
            "fn f() { r.map_err(|e| { if let (e, _) = pair() { log(e); } wrap(e) }) }",
            "fn f() { r.map_err(|e| { xs[e] = other(); Bad }) }",
            "fn f() { r.map_err(|mut e| { if flag || { other() } { e = replacement(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag && x < { limit } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = other(); } { wrap(e); } }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = other(); } (x); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && x > &&{ e = other(); 0 }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { while p == q as *const Option<u8> { e = other(); } { wrap(e); } }) }",
            "fn f() { r.map_err(|mut e| { if x == { limit } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x == { a } && y < { b } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if let Some(x) = { expr } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if S { a: 1 } == y { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if loop { break flag; } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { while x > { limit } { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { for x in 0..({ limit }) { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if FLAG::<T> { e = other(); } wrap(e) }) }",
            "fn f() { r.map_err(|e| (e) == other) }",
            "fn f() { r.map_err(|e| e != other) }",
            "fn f() { r.map_err(|e| e <= other) }",
            "fn f() { r.map_err(|e| e >= other) }",
            "fn f() { r.map_err(|e| match x { a if a == e => A, b => B }) }",
            "fn f() { r.map_err(|mut e| { (e) = wrap(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { (*e, _) = pair(); Bad }) }",
            "fn f() { r.map_err(|mut e| { (e.f, _) = pair(); Bad }) }",
            "fn f() { r.map_err(|mut e| { S { f: e } = make(e); Bad }) }",
            "fn f() { r.map_err(|mut e| { e.f = other(); Bad }) }",
            "fn f() { r.map_err(|mut e| { e[i] = other(); Bad }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = a; } else { keep(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag { e = a; } else { e = wrap(e); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { e = a; } else if y { e = b; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { e = a; } else if y { keep(); } else { e = c; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match x { A => e = a, B => keep(), C => e = c } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if { e = a; x > 0 } => wrap(e), _ => () } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if x > 0 => e = a, _ => () } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if x > 0 => { log(e); e = a }, _ => e = b } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if check(e) => e = a, _ => e = b } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match n { x if { e = a; x > 0 } => (), _ => e = b } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { match flag { true => { e = a; } false => { e = wrap(e); } } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { match flag { true => break, false => () } e = a; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { let _ = flag && ready(); e = a; break; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { loop { ready()?; e = a; break; } wrap(e) }) }",
            r#"fn f() { r.map_err(|mut e| { loop { #[cfg(feature = "x")] break; e = other(); break; } wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { loop { #[cfg(feature = "x")] { if flag { break; } } e = other(); break; } wrap(e) }) }"#,
            "fn f() { r.map_err(|mut e| { loop { e = wrap(e); break; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { 'skip: { if flag { break 'skip; } e = replacement(); } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && check::<A, B>({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && <Pair<A, B>>::check({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && x > <Pair<A, B>>::check({ e = other(); 0 }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && x < <Pair<A, B>>::check({ e = other(); 0 }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag || <Pair<A, B> as Trait>::check({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag || check::<Pair<A, B>, C>({ e = a; true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && { e = other(); true }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = p == q as *const Option<u8> && { e = other(); true }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = p == q as fn() -> ! && { e = other(); true }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = p == q as *const Option<u8> || { e = other(); true }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag && let Some(_) = { e = other(); opt } {} wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag && let Some(x) = { e = other(); opt } && check(x) {} wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if flag && let Some(x) = opt && let Some(_) = { e = other(); x } {} wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag || { e = other(); true }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag && ({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _ = flag || check({ e = other(); true }); wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { e = a; } else { let _ = y && { e = b; true }; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { if x { let mut e = a; e = b; } else { e = c; } wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _fut = async { e = other(); }; wrap(e) }) }",
            "fn f() { r.map_err(|mut e| { let _fut = async move { e = other(); }; wrap(e) }) }",
        ]);
    }
}

#[test]
fn map_err_distinguishes_format_captures_from_argument_labels() {
    for rule in [Rule::SwallowedErrorCause, Rule::LossyMapErr] {
        let only = RuleSet::only(&[rule]);
        for text in [
            r#"fn f() { r.map_err(|e| format!("{e}", e = other)) }"#,
            r#"fn f() { r.map_err(|e| format!("\x7be\x7d", e = other)) }"#,
            r#"fn f() { r.map_err(|e| format!("\x7b{e}\u{7d}")) }"#,
            r#"fn f() { r.map_err(|e| format!("\\x7be\\x7d")) }"#,
            r#"fn f() { r.map_err(|e| format!(r"\x7be\x7d")) }"#,
            r##"fn f() { r.map_err(|e| format!(r#"\x7be\x7d"#)) }"##,
            r#"fn f() { r.map_err(|e| format!("{e }", e = other)) }"#,
            r#"fn f() { r.map_err(|e| format!("{e other}")) }"#,
            r#"fn f() { r.map_err(|e| format!("{:e$}", 1, e = width)) }"#,
            r#"fn f() { r.map_err(|e| format!("{:.e$}", 1, e = precision)) }"#,
            r#"fn f() { r.map_err(|e| format!("{:size$}", 1)) }"#,
            r#"fn f() { r.map_err(|e| format!("{{:e$}}")) }"#,
            "fn f() { r.map_err(|e| format!(\"{{\\\n    e}}\")) }",
            r#"fn f() { r.map_err(|e| format!("{:e}", 1)) }"#,
            r#"fn f() { r.map_err(|e| write!(&mut s, "{{e}}")) }"#,
            r#"fn f() { r.map_err(|e| writeln!(&mut s, "{e:?}", e = other)) }"#,
            r#"fn f() { r.map_err(|e| format!("{}", "{e}")) }"#,
            r#"fn f() { r.map_err(|e| write!(&mut s, "{}", "{e}")) }"#,
        ] {
            assert_eq!(found(&only, text, FILE), [(rule.name(), "e")], "{text}");
        }
        none(rule, &[
            r#"fn f() { r.map_err(|e| write!(&mut s, "{e}")) }"#,
            r#"fn f() { r.map_err(|e| writeln!(dest(a, b), "{e:?}")) }"#,
            r#"fn f() { r.map_err(|e| write!(dest::<A, B>(), "{e}")) }"#,
            r#"fn f() { r.map_err(|e| format!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| format!("\x7be\x7d")) }"#,
            r#"fn f() { r.map_err(|e| format!("\u{7b}e\u{7d}")) }"#,
            r#"fn f() { r.map_err(|e| format!("\\\"\n\r\t\0\'{\u{6_5}}")) }"#,
            r#"fn f() { r.map_err(|err| format!("{e\
                rr}")) }"#,
            "fn f() { r.map_err(|e| format!(\"{\\\r\n    e}\")) }",
            r#"fn f() { r.map_err(|e| format!(r"{e}")) }"#,
            r##"fn f() { r.map_err(|e| format!(r#"{e}"#)) }"##,
            r#"fn f() { r.map_err(|e| format!("{e }")) }"#,
            r#"fn f() { r.map_err(|e| format!("{:e$}", 1)) }"#,
            r#"fn f() { r.map_err(|e| format!("{:.e$}", 1)) }"#,
            r#"fn f() { r.map_err(|e| format!("{:0>e$.p$}", 1, p = 2)) }"#,
            r#"fn f() { r.map_err(|p| format!("{:0>e$.p$}", 1, e = 2)) }"#,
            r#"fn f() { r.map_err(|e| format_args!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| { if flag { panic!("{e}"); } Bad }) }"#,
            r#"fn f() { r.map_err(|e| println!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| print!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| eprintln!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| eprint!("{e}")) }"#,
            r#"fn f() { r.map_err(|e| format!("{x}", x = e)) }"#,
            r#"fn f() { r.map_err(|e| format!("{e}", e = wrap(e))) }"#,
            r#"fn f() { r.map_err(|e| { format!("{e}", e = other); wrap(e) }) }"#,
        ]);
    }
}

#[test]
fn map_err_reports_allocation_refusal_during_decoding_and_continuation_folding() {
    use crate::rules::lossy_map_err::captures_without_space;

    for literal in [r#""\x7be\x7d""#, r#""\n""#, "\"plain\\\n    text\"", "\"plain\\\r\n    text\""] {
        assert!(matches!(
            captures_without_space(literal),
            Err(crate::LintError::Refused(blaze_own::AllocFailure::Refused { .. }))
        ), "{literal}");
    }
    assert_eq!(captures_without_space(r#""{e}""#), Ok(true));
    assert_eq!(captures_without_space(r#""{{e}}""#), Ok(false));
    assert_eq!(captures_without_space("\"unterminated"), Ok(false));
}

#[test]
fn map_err_reads_implicit_captures_after_explicit_format_arguments() {
    for rule in [Rule::SwallowedErrorCause, Rule::LossyMapErr] {
        let only = RuleSet::only(&[rule]);
        for (name, args) in [
            ("assert", "cond, "), ("debug_assert", "cond, "),
            ("assert_eq", "a, b, "), ("assert_ne", "a, b, "),
            ("debug_assert_eq", "a, b, "), ("debug_assert_ne", "a, b, "),
            ("unreachable", ""), ("todo", ""), ("unimplemented", ""),
        ] {
            // An unconditional diverging handler is already exempt.
            let captured = fixture_text(format_args!(
                r#"fn f() {{ r.map_err(|e| {{ if flag {{ {name}!({args}"{{e}}"); }} Bad }}) }}"#
            ));
            let shadowed = fixture_text(format_args!(
                r#"fn f() {{ r.map_err(|e| {{ if flag {{ {name}!({args}"{{e}}", e = other); }} Bad }}) }}"#
            ));
            none(rule, &[&captured]);
            assert_eq!(found(&only, &shadowed, FILE), [(rule.name(), "e")], "{name}");
            if !args.is_empty() {
                let message = fixture_text(format_args!(
                    r#"{name}!({args}"{{}}", {{ e = other(); e }})"#
                ));
                let success = fixture_text(format_args!("fn f() {{ r.map_err(|mut e| {{ {message}; wrap(e) }}) }}"));
                let lost = fixture_text(format_args!("fn f() {{ r.map_err(|mut e| {{ {message}; Bad }}) }}"));
                none(rule, &[&success]);
                assert_eq!(found(&only, &lost, FILE), [(rule.name(), "e")], "{name}");
            }
        }
        for text in [
            r#"fn f() { r.map_err(|mut e| { assert!({ e = a; ok }, "failed"); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { assert_eq!(a, { e = b; c }, "failed"); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { assert!({ e = other(); ok }, "{e}"); Bad }) }"#,
            r#"fn f() { r.map_err(|mut e| { assert_eq!(a, { e = b; c }, "{e}"); Bad }) }"#,
            r#"fn f() { r.map_err(|mut e| { assert_ne!({ e = a; b }, c); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { debug_assert!({ e = a; ok }, "{e}"); Bad }) }"#,
            r#"fn f() { r.map_err(|mut e| write!({ e = a; dest }, "{e}")) }"#,
            r#"fn f() { r.map_err(|mut e| format!("{} {e}", { e = other(); 0 })) }"#,
            r#"fn f() { r.map_err(|mut e| { assert!(ok, "{} {e}", { e = other(); 0 }); Bad }) }"#,
            r#"fn f() { r.map_err(|mut e| { format!("{}", { e = a; e }); wrap(e) }) }"#,
        ] {
            assert_eq!(found(&only, text, FILE), [(rule.name(), "e")], "{text}");
        }
        none(rule, &[
            r#"fn f() { r.map_err(|mut e| { assert!(ok, "{e}"); Bad }) }"#,
            r#"fn f() { r.map_err(|mut e| { assert!(ok, "{}", { e = other(); 0 }); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| format!("{} {e}", { log(e); e = other(); 0 })) }"#,
            r#"fn f() { r.map_err(|mut e| format!("{} {e}", format!("{e}", e = other))) }"#,
            r#"fn f() { r.map_err(|mut e| { debug_assert!({ e = a; ok }); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { debug_assert_eq!(a, { e = b; c }, "failed"); wrap(e) }) }"#,
            r#"fn f() { r.map_err(|mut e| { debug_assert_ne!({ e = a; b }, c); wrap(e) }) }"#,
        ]);
    }
}

#[test]
fn swallowed_error_cause_tracks_modified_bindings_and_raw_constructors() {
    let rule = Rule::SwallowedErrorCause;
    let only = RuleSet::only(&[rule]);
    for (text, pattern) in [
        ("fn f() { match r { Err(ref cause) => Err(Bad), Ok(v) => Ok(v) } }", "Err(ref cause)"),
        ("fn f() { match r { Err(ref cause,) => Err(Bad), Ok(v) => Ok(v) } }", "Err(ref cause,)"),
        ("fn f() { match r { Err(cause,) => Err(Bad), Ok(v) => Ok(v) } }", "Err(cause,)"),
        ("fn f() { match r { Err(mut cause) => Err(Bad), Ok(v) => Ok(v) } }", "Err(mut cause)"),
        ("fn f() { match r { Err(ref mut cause) => Err(Bad), Ok(v) => Ok(v) } }", "Err(ref mut cause)"),
        ("fn f() { match r { Err(cause) => r#Err(Bad), Ok(v) => Ok(v) } }", "Err(cause)"),
    ] {
        assert_eq!(found(&only, text, FILE), [(rule.name(), pattern)], "{text}");
    }
    none(rule, &[
        "fn f() { match r { Err(ref cause) => Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(ref cause,) => Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(cause,) => Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(mut cause) => Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(ref mut cause) => Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(cause) => r#Err(wrap(cause)), Ok(v) => Ok(v) } }",
        "fn f() { match r { Err(ref cause) => Ok(0), Ok(v) => Ok(v) } }",
    ]);
}

#[test]
fn nested_map_err_bindings_are_visited_in_one_walk() {
    let depth = 128usize;
    let mut text = FixedString::<4096>::new();
    assert_eq!(text.write_str("fn f() { "), Ok(()));
    for _ in 0..depth {
        assert_eq!(text.write_str("r.map_err(|_e| "), Ok(()));
    }
    assert_eq!(text.write_str("wrap(_e)"), Ok(()));
    for _ in 0..depth {
        assert_eq!(text.write_str(")"), Ok(()));
    }
    assert_eq!(text.write_str(" }"), Ok(()));
    let rules = RuleSet::only(&[Rule::LossyMapErr]);
    let alloc = blaze_own::testing::heap().alloc();
    let mut scratch = crate::Scratch::new_in(alloc);
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text: &text, holes: &[], scope: FILE };
    let variants = Variants::new_in(alloc);
    let Ok(item) = crate::lint_in_scratch(&rules, &unit, &variants, 0, &mut scratch, &mut out) else { panic!("lint failed") };
    assert_eq!(item.walk_visits, crate::index(item.tokens));
    assert_eq!(out.list.len(), depth - 1);
}

#[test]
fn lossy_map_err_skips_preserved_causes_and_tests() {
    let rule = Rule::LossyMapErr;
    none(rule, &[
        "fn f() { read().map_err(|e| MyErr::Io(e)) }",
        "fn f() { r |> map_err(|_e| _e |> wrap()) }",
        "fn f() { r |> helper::map_err(|_| Bad) }",
        "fn f() { xs.binary_search(key) |> map_err(|_| Missing) }",
        "fn f() { quote! { r |> map_err(|_| Bad) } }",
        "fn f() { r |> map_err(|_e| _e.match { E(x) => x }) }",
        "fn f() { read().map_err(MyErr::from) }",
        "fn f() { read().map_err(move |_e: Foo| MyErr::Io { source: _e }) }",
        "fn f() { read().map_err(|_e| format!(\"read failed: {_e:?}\")) }",
        "fn f() { read().map_err(|_e| { let _e = wrap(_e); _e }) }",
        "fn f() { read().map_err(|_e| { other.map(|_e| wrap(_e)); wrap(_e) }) }",
        "fn f() { read().map_err(|r#_e| wrap(_e)) }",
        "fn f() { read().map_err(|_e| wrap(r#_e)) }",
        "fn f() { read().map_err(|_e| format!(r#\"{_e}\"#)) }",
        "fn f() { a..map_err(|_| E::Bad) }",
        "fn f() { xs.binary_search(key).map_err(|_| E::Bad) }",
        "fn f() { read().map_err(|_| panic!(\"failed\")) }",
        "fn f() { map_err(|_| MyErr::Bad) }",
        "fn f() { let s = \"x.map_err(|_| E::Bad)\"; // x.map_err(|_| E::Bad)\n}",
        "fn f() { let s = r#\"x.map_err(|_| E::Bad)\"#; /* x.map_err(|_| E::Bad) */ }",
        "#[test] fn t() { read().map_err(|_| E::Bad) }",
        "mod tests { #[test] fn t() where const { true } { read().map_err(|_| E::Bad) } }",
        "#[cfg ( test )] fn helper() { read().map_err(|_e| E::Bad) }",
        "#[test]\nfn t() { read().map_err(|_| MyErr::Bad) }",
        "#[cfg(test)]\nfn helper() { read().map_err(|_e| MyErr::Bad) }",
        "#[cfg(test)]\nmod t { fn helper() { read().map_err(|_| MyErr::Bad) } }",
    ]);
    let only = RuleSet::only(&[rule]);
    let test_file = Scope::file(TestBits::CFG, false, false);
    assert!(found(&only, "fn f() { read().map_err(|_| E::Bad) }", test_file).is_empty());
    let mixed = "#[cfg(test)]\nmod t { fn t() { a.map_err(|_| E::Bad) } }\nfn f() { b.map_err(|_e| E::Bad) }";
    assert_eq!(found(&only, mixed, FILE), [("lossy-map-err", "_e")]);
    let inner = "mod m { #![cfg(test)] fn t() { a.map_err(|_| E::Bad) } } fn f() { b.map_err(|_e| E::Bad) }";
    assert_eq!(found(&only, inner, FILE), [("lossy-map-err", "_e")]);
}

#[test]
fn store_and_key_levels_follow_root_marks_and_render_module_messages() {
    let store = Rule::SilentStoreErrorDrop;
    let key = Rule::IncompleteKeyHashDestructure;
    assert_eq!(store.id(), 113);
    assert_eq!(Template::SilentStoreErrorDrop.rule(), store);
    assert_eq!(Rule::from_name("silent-store-error-drop"), Some(store));
    assert_eq!(Rule::from_lint("silent_store_error_drop"), Some(store));
    for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
        assert_eq!(step.rules().runs(store), matches!(step, Step::Edition | Step::Strict));
        assert_eq!(step.levels().of(store), Level::Advice);
    }
    let marks = RootMarks::read(
        "#![deny(blaze::silent_store_error_drop)]\n#![warn(blaze::incomplete_key_hash_destructure)]",
    );
    let rules = marks.rules(Step::Rust.rules());
    let levels = marks.levels(Step::Rust.levels());
    assert_eq!(levels.of(store), Level::Error);
    assert_eq!(levels.of(key), Level::Advice);
    let text = "fn f() -> ContentId { let Inputs { x, .. } = i; let _ = store.put(x); digest(x) }";
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&rules, &unit, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 2);
    for (rule, phrase) in [(store, "store result"), (key, "cache key")] {
        let Some(finding) = out.list.iter().find(|f| f.template.rule() == rule) else { panic!("module finding") };
        assert!(message(&rules, text, &out, finding).as_str().contains(phrase));
    }
}

#[test]
fn duplicate_container_is_registered_and_opt_in() {
    let rule = Rule::DuplicateContainer;
    let template = Template::DuplicateContainer;
    assert_eq!(rule.id(), 107);
    assert_eq!(template.id(), 1107);
    assert_eq!(template.rule(), rule);
    assert_eq!(rule.name(), "duplicate-container");
    assert_eq!(rule.lint(), Some("duplicate_container"));
    assert_eq!(Rule::from_name("duplicate-container"), Some(rule));
    assert_eq!(Rule::from_lint("duplicate_container"), Some(rule));

    let marks = RootMarks::read("#![deny(blaze::duplicate_container)]\n");
    for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
        assert!(!step.rules().runs(rule));
        assert!(step.rules().with(rule).runs(rule));
        assert!(marks.rules(step.rules()).runs(rule));
        assert_eq!(marks.levels(step.levels()).of(rule), Level::Error);
    }
}

#[test]
fn chained_str_match_is_registered_and_strict_enabled() {
    let rule = Rule::ChainedStrMatch;
    let template = Template::ChainedStrMatch;
    assert_eq!(rule.id(), 108);
    assert_eq!(template.id(), 1108);
    assert_eq!(template.rule(), rule);
    assert_eq!(rule.name(), "chained-str-match");
    assert_eq!(rule.lint(), Some("chained_str_match"));
    assert_eq!(Rule::from_name("chained-str-match"), Some(rule));
    assert_eq!(Rule::from_lint("chained_str_match"), Some(rule));
    assert!(Step::Strict.rules().runs(rule));
    assert_eq!(Step::Strict.levels().of(rule), Level::Advice);

    let marks = RootMarks::read("#![deny(blaze::chained_str_match)]\n");
    assert!(marks.rules(Step::Rust.rules()).runs(rule));
    assert_eq!(marks.levels(Step::Rust.levels()).of(rule), Level::Error);
}

#[test]
fn process_static() {
    let rule = Rule::ProcessStatic;
    let only = RuleSet::only(&[rule]);
    assert_eq!(found(&only, "thread_local! { static K: u8 = 0; }", FILE), [("thread-local", "thread_local!")]);
    assert_eq!(found(&only, "static mut N: u32 = 0;", FILE), [("static-mut", "static mut")]);
    assert_eq!(found(&only, "static N: AtomicU64 = AtomicU64::new(0);", FILE), [("static-state", "static N: AtomicU64")]);
    assert_eq!(found(&only, "pub static T: std::sync::Mutex<u8> = Mutex::new(0);", FILE), [(
        "static-state",
        "static T: std::sync::Mutex"
    )]);
    assert_eq!(kinds(rule, "static S: OnceLock<u8> = OnceLock::new();"), ["static-state"]);
    assert_eq!(kinds(rule, "static C: [RefCell<u8>; 2] = [RefCell::new(0), RefCell::new(0)];"), ["static-state"]);
    none(rule, &[
        "static NAME: &str = \"x\";",
        "fn f(x: &'static str) -> &'static str { x }",
        "const C: AtomicU8 = AtomicU8::new(0);",
        "static N: u64 = AtomicU64::new(0).into_inner();",
        // A type of the crate's own whose name says no state: text cannot see its state (the
        // rule says less). This case was `SpinLock`, written when engine.rs's
        // `global_allocator_above` exempted any static under the attribute; D173 deleted that
        // exemption for the `ALLOWED_STATICS` table (engine.rs `process_static`'s doc, and
        // `allowed_statics_by_crate_and_name`: "the allocator's attribute alone allows nothing"),
        // and a `..Lock` name is state as `stateful` reads it, so `SpinLock` fires by the rule's
        // doc and the two cases contradicted each other; this one was the stale one.
        "#[global_allocator]\nstatic A: Spin = Spin::new();",
        "fn f() { let s = \"static mut x; thread_local!\"; }",
        "fn f() {\n    // static mut N: u8 = 0;\n}",
        "#[test]\nfn t() { static N: AtomicU8 = AtomicU8::new(0); }",
        "#[cfg(test)]\nmod t {\n    thread_local! { static K: u8 = 0; }\n}",
    ]);
    // The message names the type that holds the state.
    let alloc = blaze_own::testing::heap().alloc();
    let text = "static N: AtomicU64 = AtomicU64::new(0);";
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&only, &unit, alloc, &mut out).is_ok());
    let mut said = Rows::new();
    for finding in out.list.iter() {
        let mut line = FixedString::<2048>::new();
        show_message(&only, text, &out, finding, &mut line);
        said.push(line);
    }
    assert!(said.len() == 1 && said[0].contains("holds `AtomicU64`") && said[0].contains("C3"), "{said:?}");
}

/// Expected: "test tests::allowed_statics_by_crate_and_name ... ok".
#[test]
fn allowed_statics_by_crate_and_name() {
    let only = RuleSet::only(&[Rule::ProcessStatic]);
    // The table is sorted by crate then name, one row per (crate, name).
    assert!(ALLOWED_STATICS.windows(2).all(|w| (w[0].krate, w[0].name) < (w[1].krate, w[1].name)));
    let core = FILE.with_file_facts(OwnHeads::NONE, statics_of_path("crates/blaze-core/src/run_signals.rs"));
    let trace = FILE.with_file_facts(OwnHeads::NONE, statics_of_path("crates/blaze-trace/src/record.rs"));
    let cli = FILE.with_file_facts(OwnHeads::NONE, statics_of_path("crates/blaze-cli/src/main.rs"));
    let none = [];
    // One of the three, in its crate: no finding.
    assert_eq!(found(&only, "static ASKED: Requests = Requests::new();\nstatic HELD: AtomicBool = AtomicBool::new(false);", core), none);
    assert_eq!(found(&only, "pub static PROFILE: Profile = Profile::new();", trace), none);
    assert_eq!(found(&only, "#[global_allocator]\nstatic HEAP: Counted<AtomicU64> = Counted::new();", cli), none);
    // A `thread_local!` whose every static is a row is none either (the rule reads names).
    assert_eq!(found(&only, "std::thread_local! {\n    static HEAP: Cell<u8> = const { Cell::new(0) };\n}", cli), none);
    // A fourth in the same crate, or a row's name in another crate, is refused.
    assert_eq!(found(&only, "static SPARE: AtomicU64 = AtomicU64::new(0);", core), [("static-state", "static SPARE: AtomicU64")]);
    assert_eq!(found(&only, "static HELD: AtomicBool = AtomicBool::new(false);", trace), [("static-state", "static HELD: AtomicBool")]);
    assert_eq!(
        found(&only, "thread_local! {\n    static HEAP: Cell<u8> = Cell::new(0);\n    static MORE: Cell<u8> = Cell::new(0);\n}", cli),
        [("thread-local", "thread_local!"), ("static-state", "static MORE: Cell")]
    );
    // The allocator's attribute alone allows nothing: the table decides (the foreign heap is
    // blaze-cli's alone, D173).
    assert_eq!(found(&only, "#[global_allocator]\nstatic HEAP: Counted<AtomicU64> = Counted::new();", FILE).len(), 1);
    // A path outside `crates/`, or a crate whose name only starts like a row's, has no rows.
    assert_eq!(statics_of_path("scripts/src/x.rs"), 0);
    assert_eq!(statics_of_path("crates/blaze-core-x/src/lib.rs"), 0);
    // The rows are in the key: a file of a crate with rows is not one without.
    assert_ne!(core.key(), FILE.key());
}

/// Expected: "test tests::own_module_heads_are_not_std ... ok".
#[test]
fn own_module_heads_are_not_std() {
    let only = RuleSet::only(&[Rule::SansIoCore]);
    let in_file = |text: &'static str| found(&only, text, CORE.with_file_facts(OwnHeads::read(text), 0));
    let none = [];
    // Declared or imported from the crate: the head is the crate's module.
    assert_eq!(in_file("mod io;\nfn f() { let p = io::Plan::new(); }"), none);
    assert_eq!(in_file("use crate::machine::{fs, other};\nfn f() { fs::step(); }"), none);
    assert_eq!(in_file("use super::process as process;\nfn f() { process::next(); }"), none);
    // Imported from std, or not named at all: std's, reported.
    assert_eq!(in_file("use std::io;\nfn f() { io::stdout(); }"), [("io", "io"), ("io", "io")]);
    assert_eq!(in_file("fn f() { io::stdout(); }"), [("io", "io")]);
    // Making `io` its own does not make `fs` its own, nor `std::io` the crate's.
    assert_eq!(in_file("mod io;\nfn f() { fs::read(p); std::io::stdout(); }"), [("io", "fs"), ("io", "io")]);
    assert_eq!(OwnHeads::read("mod io;\nuse crate::fs;\nuse std::env;\n").0, 0b1001);
    // The heads are in the key.
    assert_ne!(CORE.with_file_facts(OwnHeads(1), 0).key(), CORE.key());
}

/// A file of a sans-IO core: what the driver gives it when its crate root says
/// `#![blaze::sans_io]`.
const CORE: Scope = FILE.in_core();

#[test]
fn sans_io_core() {
    let rule = Rule::SansIoCore;
    let only = RuleSet::only(&[rule]);
    let core = |text| found(&only, text, CORE);
    assert_eq!(core("use std::fs;"), [("io", "fs")]);
    assert_eq!(core("fn f(p: &P) { let b = fs::read(p); }"), [("io", "fs")]);
    assert_eq!(core("fn f() { std::thread::sleep(d); }"), [("io", "thread")]);
    assert_eq!(core("fn f() { process::exit(1) }"), [("io", "process")]);
    assert_eq!(core("fn f() { let v = env::var(\"X\"); }"), [("io", "env")]);
    assert_eq!(core("fn f(p: &P) { let f = File::open(p); }"), [("io", "File::open")]);
    assert_eq!(core("fn f() { unsafe { libc::write(1, p, n) }; }"), [("io", "libc")]);
    assert_eq!(core("fn f() { let s = TcpStream::connect(a); }"), [("io", "TcpStream")]);
    assert_eq!(core("fn f() { let t = Instant::now(); let w = SystemTime::now(); }"), [
        ("clock", "Instant::now"),
        ("clock", "SystemTime::now")
    ]);
    assert_eq!(core("fn f() { rx.recv(); h.join(); m.lock(); c.wait(g); block_on(fut); }"), [
        ("blocking", "recv"),
        ("blocking", "join"),
        ("blocking", "lock"),
        ("blocking", "wait"),
        ("blocking", "block_on")
    ]);
    assert_eq!(core("fn f() { println!(\"x\"); dbg!(y); }"), [("print", "println!"), ("print", "dbg!")]);
    // Look-alikes in a core: none is IO.
    for text in [
        "fn f() { let s = parts.join(\",\"); }",
        "fn f() { let p = crate::io::Plan::new(); }",
        "fn f() { let p = blaze_fs::Path::new(); }",
        "fn recv(&mut self) {}",
        "fn f(file: File) -> u8 { file.len() }",
        "fn f() { let n = self.io.len(); }",
        "fn f() { let s = \"fs::read(p) Instant::now()\"; }",
        "fn f() {\n    // println!(\"x\");\n}",
        "fn f(clock: &C) { let t = clock.now(); }",
        "#[test]\nfn t() { std::fs::read(p); }",
        "#[cfg(test)]\nmod t {\n    fn t() { println!(\"x\"); }\n}",
    ] {
        assert_eq!(core(text), [], "sans-io-core fired on {text:?}");
    }
    // Outside a core the same code is no finding: the rule reads the scope's mark.
    for text in ["use std::fs;", "fn f() { rx.recv(); println!(\"x\"); let t = Instant::now(); }"] {
        assert_eq!(found(&only, text, FILE), [], "fired outside a core on {text:?}");
    }
    // A child item of a core is in the core too.
    let text = "mod m {\n    fn g() {}\n}";
    let start = text.find("fn g").map_or(0, crate::low_u32);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let holes = [Span::new(start, start + crate::low_u32("fn g() {}".len()))];
    let unit = Unit { text, holes: &holes, scope: CORE };
    match lint(&only, &unit, alloc, &mut out) {
        Ok(linted) => {
            assert_eq!(linted.children.len(), 1);
            assert!(linted.children.iter().all(|child| child.sans_io), "a child left the core");
        }
        Err(error) => panic!("lint refused {text:?}: {error:?}"),
    }
    assert_ne!(CORE.key(), FILE.key());
}

/// An entry of a `use` group takes the whole tree's head (engine.rs `Pass::use_group_root`, the
/// one resolver `ambient` uses too): `core::{.., net::X}` is `core::net`, never std's.
/// Expected: "test tests::sans_io_use_groups ... ok".
#[test]
fn sans_io_use_groups() {
    let only = RuleSet::only(&[Rule::SansIoCore]);
    let core = |text| found(&only, text, CORE);
    let none = [];
    // Rooted in `core`, at any depth: no finding.
    assert_eq!(core("use core::{fmt, net::IpAddr};"), none);
    assert_eq!(core("use core::{alloc::Layout, net::{IpAddr, SocketAddr}};"), none);
    assert_eq!(core("use ::core::{fmt, net::SocketAddr};"), none);
    // blaze-http's three shapes before f06d85a56f and 7cc34f9169, in a `#![blaze::sans_io]` file.
    assert_eq!(core("#![no_std]\n#![blaze::sans_io]\nuse core::{fmt, net::IpAddr};\n"), none);
    assert_eq!(core("use core::{fmt, net::SocketAddr, time::Duration};"), none);
    assert_eq!(core("use core::{\n    fmt::{self, Write as _},\n    net::SocketAddr,\n    time::Duration,\n};"), none);
    // Rooted in `std`: each IO module entry is std's, with or without a path after it.
    assert_eq!(core("use std::{fs, net::TcpStream};"), [("io", "fs"), ("io", "net"), ("io", "TcpStream")]);
    assert_eq!(core("use ::std::{fmt, io::Read};"), [("io", "io")]);
    assert_eq!(core("use std::{self, io::{self, Read}};"), [("io", "io")]);
    assert_eq!(core("use std::{fmt::{self, Write}, os::{fd::RawFd}};"), [("io", "os")]);
    // Two levels down, under a two-segment prefix: still the tree's `std`.
    assert_eq!(core("use std::{fmt, os::unix::{net::UnixStream}};"), [("io", "os"), ("io", "net")]);
    assert_eq!(core("use core::{fmt, ops::{net::Fake}};"), none);
    // An unprefixed group's entry is a root itself: `std::net` there is still std's.
    assert_eq!(core("use {core::fmt, std::net::UdpSocket};"), [("io", "net"), ("io", "UdpSocket")]);
    // A bare head after `,` or `{` outside a `use` is still a head.
    assert_eq!(core("fn f() { g(a, net::connect(b)); }"), [("io", "net")]);
    assert_eq!(core("fn f() { net::connect(b) }"), [("io", "net")]);
}

/// A bare head whose `use` roots it in `core` or `alloc` is that crate's module, not std's IO:
/// the engine has no import table, so this reads the file fact `OwnHeads::read` (marks.rs).
/// Expected: "test tests::sans_io_core_rooted_bare_heads ... ok".
#[test]
fn sans_io_core_rooted_bare_heads() {
    let only = RuleSet::only(&[Rule::SansIoCore]);
    let in_file = |text: &'static str| found(&only, text, CORE.with_file_facts(OwnHeads::read(text), 0));
    let none = [];
    assert_eq!(in_file("use core::net;\nfn f() { let a = net::IpAddr::V4(x); }"), none);
    assert_eq!(in_file("use core::{fmt, net};\nfn f() { let a = net::Ipv4Addr::LOCALHOST; }"), none);
    // From std, by a group too: reported at the import and at the head.
    assert_eq!(in_file("use std::net;\nfn f() { net::lookup(a); }"), [("io", "net"), ("io", "net")]);
    assert_eq!(in_file("use std::{fmt, net};\nfn f() { net::lookup(a); }"), [("io", "net"), ("io", "net")]);
    assert_eq!(OwnHeads::read("use core::net;\nuse ::core::{fmt, io};\nuse std::fs;\n").0, 0b1010);
}

#[test]
fn sans_io_core_os_ffi_exemption_and_blaze_sys_detection() {
    let only = RuleSet::only(&[Rule::SansIoCore]);
    let core = |text| found(&only, text, CORE);
    let empty = [];

    // Regression: `crates/blaze-data/src/std_types.rs:52` imports `os::unix::ffi::OsStrExt`
    // inside `use super::std::{ .. }` for pure byte-slice conversion (zero syscalls / zero IO).
    assert_eq!(
        core(
            "use super::std::{\n    ffi::OsStr,\n    os::unix::ffi::OsStrExt,\n    path::{Path, PathBuf},\n};"
        ),
        empty
    );
    for pure_case in [
        "use std::os::unix::ffi::OsStrExt;",
        "use std::os::unix::ffi::{OsStrExt, OsStringExt};",
        "use std::os::wasi::ffi::OsStrExt;",
        "use std::os::windows::ffi::OsStrExt;",
        "use std::os::raw::c_int;",
        "use crate::platform::{os::Target, io::Plan};",
        "fn f(os: u32) -> u32 { os }",
        "fn f(x: S) -> u32 { x.os }",
        "fn f() { let blaze_sys = 1; }",
        "fn f(x: S) { x.blaze_sys(); }",
    ] {
        assert_eq!(core(pure_case), empty, "sans-io-core false-positived on {pure_case:?}");
    }

    // Genuine OS IO paths under `std::os::*` and `bstd::os::*` ARE flagged.
    assert_eq!(core("use std::os::unix::net::UnixStream;"), [("io", "os")]);
    assert_eq!(core("use std::os::unix::fs::OpenOptionsExt;"), [("io", "os")]);
    assert_eq!(core("use std::os::fd::OwnedFd;"), [("io", "os")]);
    assert_eq!(core("use super::std::{ ffi::OsStr, os::unix::net::UnixStream };"), [("io", "os")]);
    assert_eq!(core("fn f() { bstd::os::open(); }"), [("io", "os")]);
    assert_eq!(core("use bstd::os::Fd;"), [("io", "os")]);
    assert_eq!(core("use bstd::{ os::Fd };"), [("io", "os")]);

    // Direct `blaze_sys::*` syscall invocations & imports inside `#![blaze::sans_io]` ARE flagged.
    assert_eq!(core("fn f() { unsafe { blaze_sys::linux::openat(fd, p, flags, mode) }; }"), [("io", "blaze_sys")]);
    assert_eq!(core("fn f() { unsafe { blaze_sys::macos::kqueue() }; }"), [("io", "blaze_sys")]);
    assert_eq!(core("use blaze_sys::linux::openat;"), [("io", "blaze_sys")]);
    assert_eq!(core("use blaze_sys;"), [("io", "blaze_sys")]);
    assert_eq!(core("extern crate blaze_sys;"), [("io", "blaze_sys")]);

    // Outside a sans-IO core, `blaze_sys::*` is allowed (driver / runtime code).
    assert_eq!(
        found(&only, "fn f() { unsafe { blaze_sys::linux::openat(fd, p, flags, mode) }; }", FILE),
        empty
    );
}

#[test]
fn root_marks_and_lint_names() {
    let text = "//! A core.\n#![no_std]\n#![blaze::sans_io]\n// a comment between\n#![deny(blaze::std_use, blaze::process_static, unused, reason = \"C7\")]\n#![forbid(blaze::implicit_allocator)]\n\nuse a::b;\n#![blaze::driver]\n";
    let marks = RootMarks::read(text);
    assert!(marks.no_std && marks.sans_io && !marks.driver, "{marks:?}");
    for rule in [Rule::Ambient, Rule::ProcessStatic, Rule::AmbientHeap] {
        assert!(marks.denies(rule), "{} not denied", rule.name());
    }
    assert!(!marks.denies(Rule::SansIoCore) && !marks.denies(Rule::Casts));
    let rules = marks.rules(Step::Strict.rules());
    for rule in [Rule::Ambient, Rule::ProcessStatic, Rule::AmbientHeap, Rule::SansIoCore] {
        assert!(rules.runs(rule), "{} does not run", rule.name());
    }
    assert!(!rules.runs(Rule::NoAsync));
    let levels = marks.levels(Step::Strict.levels());
    assert_eq!(levels.of(Rule::Ambient), Level::Error);
    assert_eq!(levels.of(Rule::Casts), Level::Advice);
    assert!(marks.scope(FILE).sans_io && !RootMarks::NONE.scope(FILE).sans_io);
    let driver = RootMarks::read("#![blaze::driver]\nfn main() {}");
    assert!(driver.driver && !driver.sans_io);
    // Only the top: a mark after an item is none.
    assert_eq!(RootMarks::read("fn f() {}\n#![no_std]"), RootMarks::NONE);
    // An attribute this does not know, or a bare `blaze`, marks nothing and stops nothing.
    assert!(RootMarks::read("#![feature(x)]\n#![blaze]\n#![no_std]").no_std);
    assert!(!RootMarks::read("#![blaze::sans_io_extra]").sans_io);
    // A module file's own mark joins its crate's.
    assert!(CrateMarks::NONE.under(RootMarks::read("#![blaze::sans_io]")).sans_io);
    assert!(!CrateMarks::NONE.under(RootMarks::read("#![no_std]")).no_std);
    for (lint, rule) in [
        ("std_use", Rule::Ambient),
        ("implicit_allocator", Rule::AmbientHeap),
        ("process_static", Rule::ProcessStatic),
        ("sans_io_core", Rule::SansIoCore),
        ("lock_without_reason", Rule::LockWithoutReason),
    ] {
        assert_eq!(Rule::from_lint(lint), Some(rule));
        assert_eq!(rule.lint(), Some(lint));
    }
    assert_eq!(Rule::from_lint("sans-io-core"), None);
    assert_eq!(Rule::from_name("sans-io-core"), Some(Rule::SansIoCore));
    assert_eq!(Template::SansIoPrint.rule(), Rule::SansIoCore);
    assert_eq!(Template::StaticState.rule(), Rule::ProcessStatic);
    assert_eq!(Template::VariantCountMany.rule(), Rule::VariantCount);
    assert_eq!(Template::LockNoReason.rule(), Rule::LockWithoutReason);
    assert_eq!(Template::LockBadReason.rule(), Rule::LockWithoutReason);
    assert_eq!(Rule::from_name("lock-without-reason"), Some(Rule::LockWithoutReason));
    let denies = RootMarks::read("#![deny(blaze::lock_without_reason)]\n");
    assert!(denies.denies(Rule::LockWithoutReason) && denies.rules(Step::Rust.rules()).runs(Rule::LockWithoutReason));
}

/// A crate root's lint levels reach every file of its crate, as Rust's inner lint attributes do:
/// a module file of a crate whose root denies `blaze::std_use` reports its `std::` path as an
/// error. Removing `levels: self.levels.under(file.levels)` from `RootMarks::join` (taking the
/// file's levels alone) flips the first two asserts; removing the `forbid` arm of
/// `LintLevels::set` (`lowered`) flips the forbid case; dropping `file_marks: FileMarks::NONE`
/// from `RootMarks::inherited` together with `join`'s `file.file_marks` flips the hatch case.
#[test]
fn crate_levels_reach_every_file() {
    let root = "//! A crate.\n#![no_std]\n#![deny(blaze::std_use)]\n\nmod fs_glue;\n";
    let module = "use std::fs;\npub fn f() {}\n";
    let in_crate = |root: &str, file: &str| RootMarks::read(root).inherited().under(RootMarks::read(file));
    let linted = |marks: RootMarks, text: &'static str, test: TestBits| found(&marks.rules(Step::Rust.rules()), text, marks.scope(Scope::file(test, false, false)));
    let ambient = |marks: RootMarks| marks.levels(Step::Strict.levels()).of(Rule::Ambient);
    let marks = in_crate(root, module);
    assert_eq!(linted(marks, module, TestBits::NONE), [("std", "std")]);
    assert_eq!(ambient(marks), Level::Error);
    assert!(marks.no_std, "no_std is the crate root's");
    // Control: no deny at the root, the file is the step's (strict: advice; rust: not run).
    let plain = in_crate("#![no_std]\n\nmod fs_glue;\n", module);
    assert_eq!(linted(plain, module, TestBits::NONE), []);
    assert_ne!(ambient(plain), Level::Error);
    // Test code is exempt under the deny: a `#![cfg(test)]` file, a file the driver scopes as
    // test (`tests/`, `tests.rs`, or declared by `#[cfg(test)] mod x;`), a `#[cfg(test)]` module.
    assert_eq!(linted(marks, "#![cfg(test)]\nuse std::fs;\n", TestBits::NONE), []);
    assert_eq!(linted(marks, module, TestBits::CFG), []);
    assert_eq!(linted(marks, "#[cfg(test)]\nmod t {\n    use std::fs;\n}\n", TestBits::NONE), []);
    // A file its parent declares by `#[cfg(test)] mod x;` is test code with no attribute of its
    // own, and so is every file under it (removing `declared_test`'s arm of `RootMarks::scope`
    // flips both).
    let declared = RootMarks::read(root).inherited().in_test().under(RootMarks::read(module));
    assert_eq!(linted(declared, module, TestBits::NONE), []);
    let below = declared.inherited().under(RootMarks::read(module));
    assert_eq!(linted(below, module, TestBits::NONE), []);
    assert_ne!(declared.key(), marks.key());
    // An integration test (`tests/it.rs`) is its own crate root: its marks are its own top's
    // (`RootMarks::read`), never the library's, so the library's deny does not reach it.
    let it = RootMarks::read(module);
    assert_eq!(linted(it, module, TestBits::NONE), []);
    assert_ne!(ambient(it), Level::Error);
    // The file's own level overrides the root's...
    let allowed = in_crate(root, "#![allow(blaze::std_use)]\nuse std::fs;\n");
    assert_eq!(allowed.levels.of(Rule::Ambient), Some(LevelSet::Allow));
    assert_eq!(ambient(allowed), Level::Off);
    assert!(!allowed.denies(Rule::Ambient));
    // A module's own level reaches the modules it declares, as Rust's lint scopes do.
    assert_eq!(allowed.inherited().under(RootMarks::read(module)).levels.of(Rule::Ambient), Some(LevelSet::Allow));
    let warned = in_crate(root, "#![warn(blaze::std_use)]\n");
    assert_eq!(ambient(warned), Level::Advice);
    assert!(warned.rules(Step::Rust.rules()).runs(Rule::Ambient));
    // ...but over a `forbid`: the forbid stands and the lowering is kept as refused (E0453).
    let forbidden = in_crate("#![no_std]\n#![forbid(blaze::std_use)]\n", "#![allow(blaze::std_use)]\nuse std::fs;\n");
    assert_eq!(forbidden.levels.of(Rule::Ambient), Some(LevelSet::Forbid));
    assert!(forbidden.levels.refused(Rule::Ambient));
    assert_eq!(ambient(forbidden), Level::Error);
    assert!(!marks.levels.refused(Rule::Ambient));
    // In one file the last attribute wins, as in Rust; a forbid in the same file stands too.
    assert_eq!(RootMarks::read("#![deny(blaze::std_use)]\n#![allow(blaze::std_use)]\n").levels.of(Rule::Ambient), Some(LevelSet::Allow));
    assert_eq!(RootMarks::read("#![allow(blaze::std_use)]\n#![deny(blaze::std_use)]\n").levels.of(Rule::Ambient), Some(LevelSet::Deny));
    assert_eq!(RootMarks::read("#![expect(blaze::std_use, reason = \"x\")]\n").levels.of(Rule::Ambient), Some(LevelSet::Allow));
    assert!(RootMarks::read("#![forbid(blaze::std_use)]\n#![allow(blaze::std_use)]\n").levels.refused(Rule::Ambient));
    // A file mark (an escape hatch) at the root does not spread; the root's levels do.
    let hatch = in_crate("#![blaze::host_glue]\n#![deny(blaze::std_use)]\n", module);
    assert_eq!(hatch.file_marks, FileMarks::NONE);
    assert!(hatch.denies(Rule::Ambient));
    assert_ne!(RootMarks::read("#![blaze::host_glue]\n").file_marks, FileMarks::NONE);
    // What a root gives is its levels and crate-wide marks, never the rest of its text: an
    // item more leaves the key, the deny line moves it.
    let key = |root: &str| RootMarks::read(root).inherited().key();
    assert_eq!(key(root), key("//! Another doc.\n#![no_std]\n#![deny(blaze::std_use)]\n\nmod fs_glue;\npub fn g() {}\n"));
    assert_ne!(key(root), key("#![no_std]\n\nmod fs_glue;\n"));
    assert_ne!(key(root), key("#![no_std]\n#![forbid(blaze::std_use)]\n"));
    assert_eq!(key("#![blaze::host_glue]\n"), CrateMarks::NONE.key());
}

/// Expected: "test tests::lock_without_reason ... ok".
#[test]
fn lock_without_reason() {
    let rule = Rule::LockWithoutReason;
    let only = RuleSet::only(&[rule]);
    let nothing = [];
    // Each of D179's constructors, with no reason, is one finding over its path.
    assert_eq!(found(&only, "fn f() { let l = Lock::new(\"jobs\", 0); }", FILE), [("no-reason", "Lock::new")]);
    assert_eq!(kinds(rule, "fn f() { let a = Lock::unrecorded(0); let b = Lock::probed(p, 0); }"), ["no-reason", "no-reason"]);
    assert_eq!(kinds(rule, "fn f() { let a = ReadLock::new(n, 0); let b = ReadLock::unrecorded(0); }"), ["no-reason", "no-reason"]);
    assert_eq!(kinds(rule, "fn f() { let a = RwLock::new(0); let b = RankedLock::new(r, 0); }"), ["no-reason", "no-reason"]);
    assert_eq!(found(&only, "fn f(a: A) { let m = SharedMap::new_in(a); }", FILE), [("no-reason", "SharedMap::new_in")]);
    assert_eq!(found(&only, "fn f() { let l = bstd::sync::Lock::<u8>::new(0); }", FILE), [("no-reason", "Lock::<u8>::new")]);
    assert_eq!(found(&only, "static L: Lock<u8> = Lock::new(\"l\", 0);", FILE), [("no-reason", "Lock::new")]);
    assert_eq!(kinds(rule, "fn f() { let v = xs.map(RwLock::new); }"), ["no-reason"]);
    // Not a constructor of D179's list, not the type, a method, a `use`, a type's own path, a
    // string, a comment, test code: none.
    none(rule, &[
        "fn f() { let l = Lock::default(); let m = SharedMap::new(); let r = ReadLock::probed(p); }",
        "fn f() { let l = Mutex::new(0); let o = OnceLock::new(); }",
        "fn f() { let g = l.lock(); let n = x.Lock::new(); }",
        "use bstd::sync::Lock::new;",
        "fn f() { let l = Outer::Lock::new(0); }",
        "fn f(l: &Lock<u8>) -> &Lock<u8> { l }",
        "fn f() { let s = \"Lock::new(0)\"; }",
        "fn f() {\n    // Lock::new(0)\n}",
        "#[test]\nfn t() { let l = Lock::new(\"t\", 0); }",
        "#[cfg(test)]\nmod t {\n    fn t() { let l = RwLock::new(0); }\n}",
    ]);
    // The reason on the statement, the `static`, a struct literal's field, or the expression
    // statement: that construction has it, and the next one does not.
    let reason = "#[blaze::lock_exception(tried = \"published\", why = \"the queue is written by every worker\")]";
    let stmt = fixture_text(format_args!("fn f() {{\n    {reason}\n    let l = Lock::new(\"q\", 0);\n    let m = Lock::new(\"m\", 0);\n}}"));
    assert_eq!(found(&only, &stmt, FILE), [("no-reason", "Lock::new")]);
    assert_eq!(found(&only, &stmt, FILE).len(), 1);
    let stat = fixture_text(format_args!("{reason}\nstatic L: Lock<u8> = Lock::new(\"l\", 0);"));
    assert_eq!(found(&only, &stat, FILE), nothing);
    let field = fixture_text(format_args!("fn f() -> S {{\n    S {{\n        {reason}\n        jobs: RwLock::new(0),\n        done: RwLock::new(0),\n    }}\n}}"));
    assert_eq!(kinds(rule, &field), ["no-reason"]);
    let branch = fixture_text(format_args!("fn f() {{\n    {reason}\n    if c {{ a = Lock::new(\"a\", 0); }} else {{ a = Lock::new(\"b\", 0); }}\n    b = Lock::new(\"c\", 0);\n}}"));
    assert_eq!(kinds(rule, &branch), ["no-reason"]);
    // Each shape, either order, a trailing comma, a raw string: well formed.
    for attr in [
        "#[blaze::lock_exception(tried = \"gathered\", why = \"x\")]",
        "#[blaze::lock_exception(why = \"x\", tried = \"claimed\",)]",
        "#[blaze::lock_exception(tried = \"published\", why = r#\"the \"why\"\"#)]",
    ] {
        let text = fixture_text(format_args!("fn f() {{\n    {attr}\n    let l = Lock::new(\"l\", 0);\n}}"));
        assert_eq!(found(&only, &text, FILE), nothing, "{attr}");
    }
    // A shape that is not one of the three, a `why` missing or empty, a key twice or another
    // key, no arguments: one finding over the attribute, and the construction is covered.
    for attr in [
        "#[blaze::lock_exception(tried = \"locked\", why = \"x\")]",
        "#[blaze::lock_exception(tried = \"published\")]",
        "#[blaze::lock_exception(tried = \"published\", why = \"  \")]",
        "#[blaze::lock_exception(tried = \"published\", tried = \"claimed\", why = \"x\")]",
        "#[blaze::lock_exception(tried = \"published\", why = \"x\", owner = \"me\")]",
        "#[blaze::lock_exception(tried = published, why = \"x\")]",
        "#[blaze::lock_exception]",
    ] {
        let text = fixture_text(format_args!("fn f() {{\n    {attr}\n    let l = Lock::new(\"l\", 0);\n}}"));
        assert_eq!(found(&only, &text, FILE), [("bad-reason", attr)], "{attr}");
    }
    // Another `blaze::` attribute, or the same name under another tool, is no reason.
    let other = "fn f() {\n    #[blaze::lock_checked]\n    let l = Lock::new(\"l\", 0);\n}";
    assert_eq!(kinds(rule, other), ["no-reason"]);
    // On an item: its child items have the reason too (the scope's `lock_reason`, in the key),
    // and a sibling after it does not.
    let text = fixture_text(format_args!("{reason}\nfn new() {{}}\nfn other() {{}}"));
    let first = text.find("fn new").map_or(0, crate::low_u32);
    let second = text.find("fn other").map_or(0, crate::low_u32);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let holes = [Span::new(first, first + crate::low_u32("fn new() {}".len())), Span::new(second, second + crate::low_u32("fn other() {}".len()))];
    let unit = Unit { text: &text, holes: &holes, scope: FILE };
    match lint(&only, &unit, alloc, &mut out) {
        Ok(linted) => {
            assert_eq!(linted.children.len(), 2);
            assert!(linted.children[0].lock_reason && !linted.children[1].lock_reason, "the reason's reach");
        }
        Err(error) => panic!("lint refused {text:?}: {error:?}"),
    }
    let covered = Scope { lock_reason: true, ..FILE };
    assert_eq!(found(&only, "fn new() { let l = Lock::new(\"l\", 0); }", covered), nothing);
    assert_ne!(covered.key(), FILE.key());
    // The message names the lock by its first argument's string, else by the path, and D179.
    let text = "fn f() { let l = Lock::new(\"jobs\", 0); let m = RwLock::new(0); }";
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&only, &unit, alloc, &mut out).is_ok());
    let mut said = Rows::new();
    for finding in out.list.iter() {
        let mut line = FixedString::<2048>::new();
        show_message(&only, text, &out, finding, &mut line);
        said.push(line);
    }
    assert!(
        said.len() == 2
            && said[0].starts_with("`jobs`: a lock with no reason: say which D179 shape it could not be")
            && said[1].starts_with("`RwLock::new`: a lock with no reason"),
        "{said:?}"
    );
}

/// What `rules` finds in `text` with `holes` left out, as kinds and range texts.
fn found_holed<'t>(rules: &RuleSet, text: &'t str, holes: &[Span]) -> Rows<(&'static str, &'t str)> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes, scope: FILE };
    match lint(rules, &unit, alloc, &mut out) {
        Ok(_) => Rows::from_iter(out.list.iter().map(|f| (f.template.kind(), f.range.of(text)))),
        Err(error) => panic!("lint refused {text:?}: {error:?}"),
    }
}

#[test]
fn sequences_skip_comments_but_not_holes() {
    let read = RuleSet::only(&[Rule::AmbientRead]);
    // Comments and whitespace are not tokens: a sequence matches across them.
    let split = "fn f() {\n    let t = Instant /* the clock */ :: // now\n        now();\n}";
    assert_eq!(found(&read, split, FILE), [("clock", "Instant /* the clock */ :: // now\n        now")]);
    // A child item is a token no sequence has: `todo` and `!` on either side of one are not
    // `todo !`. With the same bytes as spaces instead of a hole, they are.
    let undone = RuleSet::only(&[Rule::LeftUndone]);
    let text = "fn f() {\n    todo\n    fn g() {}\n    !()\n}";
    let start = text.find("fn g").map_or(0, crate::low_u32);
    let hole = Span::new(start, start + crate::low_u32("fn g() {}".len()));
    assert_eq!(found_holed(&undone, text, &[hole]), []);
    let blank = "fn f() {\n    todo\n             \n    !()\n}";
    assert_eq!(found(&undone, blank, FILE).len(), 1);
}

// ---- the matcher against a scan per sequence ----------------------------------------------

/// Overlapping sequences over the symbols 0 to 3 (4 is in none, so it ends every match): one a
/// prefix of another, one starting inside another, two equal, a run of one symbol, one as long
/// as a sequence may be.
const TEST_PATTERNS: [TokenPattern; 8] = [
    TokenPattern::of(&[0, 1]),
    TokenPattern::of(&[0, 0, 1]),
    TokenPattern::of(&[0, 1, 2]),
    TokenPattern::of(&[1, 0]),
    TokenPattern::of(&[2]),
    TokenPattern::of(&[0, 1]),
    TokenPattern::of(&[3, 3, 3]),
    TokenPattern::of(&[0, 1, 2, 0, 1, 2, 0, 1]),
];
const TEST_DIMS: TokenDfaDims = token_dfa_dims::<5>(&TEST_PATTERNS);
const TEST_CLASSES: usize = TEST_DIMS.classes;
const TEST_STATES: usize = TEST_DIMS.states;
const TEST_INTERIOR: usize = TEST_DIMS.interior;
const TEST_COMB: usize = TEST_DIMS.comb;
static TEST_DFA: TokenDfa<5, TEST_CLASSES, TEST_STATES, TEST_INTERIOR, TEST_COMB, 8> =
    compile_token_dfa(&TEST_PATTERNS);

/// A bug the matcher's control plants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MatchPlant {
    None,
    /// State reset to root before each symbol: only one-symbol sequences are found.
    RootOnly,
}

/// Every (sequence, first symbol, last symbol) the DFA finds in `syms`, sorted.
fn matched<
    const A: usize,
    const C: usize,
    const S: usize,
    const I: usize,
    const B: usize,
    const P: usize,
>(
    dfa: &TokenDfa<A, C, S, I, B, P>,
    patterns: &[TokenPattern],
    syms: &[u8],
    plant: MatchPlant,
) -> Vec<(u16, u32, u32)> using alloc: Alloc<'_> {
    let mut state = 0u16;
    let mut got = Vec::new();
    for (at, sym) in syms.iter().enumerate() {
        if plant == MatchPlant::RootOnly {
            state = 0;
        }
        state = dfa.step(state, *sym);
        if dfa.has_match(state) {
            dfa.for_each_match(state, |seq| {
                let len = usize::from(patterns[usize::from(seq)].len);
                got.push((seq, crate::low_u32(at + 1 - len), crate::low_u32(at)));
            });
        }
    }
    got.sort_unstable();
    got
}

/// The oracle: each sequence compared at each position on its own.
fn scanned(patterns: &[TokenPattern], syms: &[u8]) -> Vec<(u16, u32, u32)> using alloc: Alloc<'_> {
    let mut got = Vec::new();
    for (row, pattern) in patterns.iter().enumerate() {
        let pattern = pattern.as_slice();
        for start in 0..syms.len() {
            if syms[start..].starts_with(pattern) {
                let Ok(id) = u16::try_from(row) else { panic!("sequence ID out of range") };
                got.push((id, crate::low_u32(start), crate::low_u32(start + pattern.len() - 1)));
            }
        }
    }
    got.sort_unstable();
    got
}

fn match_case(tape: &Tape, plant: MatchPlant) -> Result<(), Broke> {
    let syms = tape.vec(0..=48, "symbols", |t| t.int_in(0u8..=4, "symbol"));
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let want = scanned(&TEST_PATTERNS, &syms);
        let got = matched(&TEST_DFA, &TEST_PATTERNS, &syms, plant);
        let result = if want.as_slice() != got.as_slice() {
            Err(blaze_sim::broke!(oracle: format_args!("the matcher differs from the scan over {syms:?}:\nscan    {:?}\nmatcher {:?}", want.as_slice(), got.as_slice())))
        } else {
            Ok(())
        };
        want.free();
        got.free();
        result
    }
}

/// Passes printing nothing; a failure prints the symbols and both lists.
#[test]
fn matcher_equals_a_scan_per_sequence() {
    blaze_sim::check(Config::cases(500), |tape| match_case(tape, MatchPlant::None));
}

/// Passes when the scan catches a matcher that keeps no live state ("plant RootOnly: caught at
/// case k of n" on standard error).
#[test]
fn control_matcher_root_only() {
    blaze_sim::control(Config::cases(500), MatchPlant::None, MatchPlant::RootOnly, "the matcher differs", match_case);
}

/// The rules' own table: streams made of whole sequences, their prefixes and `OTHER`, so the
/// long ones and the shared prefixes are reached.
#[test]
fn rule_trie_equals_a_scan_per_sequence() {
    blaze_sim::check(Config::cases(500), |tape| {
        let pieces = tape.vec(0..=12, "pieces", |t| {
            let Ok(count) = u64::try_from(PATTERNS.len()) else { panic!("too many patterns") };
            let Ok(live) = u64::try_from(LIVE) else { panic!("sequence too long") };
            let Ok(pattern) = usize::try_from(t.below(count, "pattern")) else { panic!("invalid pattern") };
            let Ok(cut) = usize::try_from(t.below(live + 1, "cut")) else { panic!("invalid cut") };
            (pattern, cut, t.coin("other"))
        });
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
        let mut syms = Vec::new();
        for (row, cut, other) in pieces {
            let pattern = PATTERNS[row].as_slice();
            syms.extend_from_slice(&pattern[..cut.min(pattern.len())]);
            if other {
                syms.push(OTHER);
            }
        }
        let want = scanned(&PATTERNS, &syms);
        let got = matched(&SEQ_DFA, &PATTERNS, &syms, MatchPlant::None);
        let result = if want.as_slice() != got.as_slice() {
            Err(blaze_sim::broke!(oracle: format_args!("the rules' DFA differs from the scan over {:?}:\nscan    {:?}\ndfa     {:?}", syms.as_slice(), want.as_slice(), got.as_slice())))
        } else {
            Ok(())
        };
        want.free();
        got.free();
        syms.free();
        result
        }
    });
}

/// The fixes of `text`'s findings applied.
fn fixed(text: &str) -> FixedString<4096> {
    fixed_rules(&RuleSet::ALL, text)
}

fn fixed_rules(rules: &RuleSet, text: &str) -> FixedString<4096> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(rules, &unit, alloc, &mut out).is_ok());
    match apply_all(text, &out, alloc) {
        Ok(new) => copy_fixed_text(new, alloc),
        Err(error) => panic!("fixes refused on {text:?}: {error:?}"),
    }
}

fn copy_fixed_text(text: String, alloc: Alloc<'_>) -> FixedString<4096> {
    let copy = fixture_text(format_args!("{}", text.as_str()));
    text.drop_with(alloc);
    copy
}

#[test]
fn renamed() {
    let rule = Rule::Renamed;
    let only = RuleSet::only(&[rule]);
    let typed = "fn f() using alloc: Alloc<'_> {\n    let mut v: blaze_own::cap::Vec<u8> = blaze_own::cap::Vec::new();\n    v.insert(0, 1);\n}";
    assert_eq!(kinds(rule, typed), ["fixed"]);
    assert_eq!(fixed(typed).as_str(), "fn f() using alloc: Alloc<'_> {\n    let mut v: blaze_own::cap::Vec<u8> = blaze_own::cap::Vec::new();\n    v.insert_shift(0, 1);\n}");
    let param = "fn f(v: &mut blaze_own::cap::Vec<u8>) -> u8 {\n    v.remove(0)\n}";
    assert_eq!(fixed_rules(&only, param).as_str(), "fn f(v: &mut blaze_own::cap::Vec<u8>) -> u8 {\n    v.remove_shift(0)\n}");
    assert_eq!(fixed(param).as_str(), "fn f(v: &uniq blaze_own::cap::Vec<u8>) -> u8 {\n    v.remove_shift(0)\n}");
    let init = "fn f(al: A) {\n    let mut d = bstd::cap::Vec::new();\n    d.remove(0);\n}";
    assert_eq!(fixed(init).as_str(), "fn f(al: A) {\n    let mut d = bstd::cap::Vec::new();\n    d.remove_shift(0);\n}");
    assert_eq!(fixed_rules(&only, "fn f() { blaze_own::cap::Vec::swap_remove(&mut v, 0); }").as_str(), "fn f() { blaze_own::cap::Vec::remove_swap(&mut v, 0); }");
    assert_eq!(fixed("fn f() { blaze_own::cap::Vec::swap_remove(&mut v, 0); }").as_str(), "fn f() { blaze_own::cap::Vec::remove_swap(&uniq v, 0); }");
    assert_eq!(kinds(rule, "fn f(x: &mut X) {\n    x.insert_many(0, &[1]);\n}"), ["for-a-person"]);
    let scan = "fn f(al: A) { let v = vec_in![al; 1]; v.contains(&1); }";
    assert_eq!(fixed_rules(&only, scan).as_str(), "fn f(al: A) { let v = vec_in![al; 1]; v.scan_for(&1).is_some(); }");
    none(rule, &[
        "fn f(v: &mut Vec<u8>) { v.remove(0); }",
        "fn f(v: &blaze_own::cap::Vec<u8>) { v.contains(&1); }",
        "fn f(m: &mut HashMap<u8, u8>) {\n    m.insert(1, 2);\n}",
        "fn f() using alloc: Alloc<'_> {\n    let v = blaze_own::cap::Vec::new();\n    let v = HashMap::new();\n    v.insert(1, 2);\n}",
        "fn f(v: &mut blaze_own::cap::Vec<u8>) {\n    v.items.insert(1);\n}",
        "fn f(v: &mut blaze_own::cap::Vec<u8>) {\n    let s = \"v.insert(0)\";\n}",
        "fn f(v: &mut blaze_own::cap::Vec<u8>) {\n    v.insert_shift(0, 1);\n}",
    ]);
}

#[test]
fn apply_refuses_overlaps() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "abcdef";
    let first = Span::new(1, 3);
    let second = Span::new(2, 4);
    assert_eq!(apply(text, &[(second, "y"), (first, "x")], alloc).map(|s| copy_fixed_text(s, alloc)), Err(FixError::Overlap {
        first,
        second
    }));
    let point = Span::new(3, 3);
    assert_eq!(apply(text, &[(point, "x"), (point, "y")], alloc).map(|s| with alloc = alloc { s.free() }), Err(FixError::Overlap {
        first: point,
        second: point
    }));
    assert_eq!(apply(text, &[(Span::new(4, 9), "x")], alloc).map(|s| with alloc = alloc { s.free() }), Err(FixError::OutOfRange {
        range: Span::new(4, 9)
    }));
    assert_eq!(apply("é", &[(Span::new(1, 2), "x")], alloc).map(|s| with alloc = alloc { s.free() }), Err(FixError::NotCharBoundary { at: 1 }));
    let made = apply(text, &[(Span::new(3, 3), "-"), (Span::new(0, 1), "A"), (Span::new(5, 6), "")], alloc);
    let Ok(made) = made else { panic!("failed to apply edits") };
    let made = copy_fixed_text(made, alloc);
    assert_eq!(made.as_str(), "Abc-de");
}

#[test]
fn rule_set_identity() {
    assert_eq!(RuleSet::ALL.id(), RuleSet::ALL.id());
    assert_ne!(RuleSet::ALL.id(), RuleSet::only(&[Rule::Casts]).id());
    assert_ne!(RuleSet::only(&[Rule::Casts]).id(), RuleSet::only(&[Rule::Clones]).id());
    let mut scope = FILE;
    let key = scope.key();
    scope.context.recursion_above = 2;
    assert_ne!(scope.key(), key);
    // The core bit is its own: no other field's bits reach it (recursion_above's top bit is 34).
    let mut deep = FILE;
    deep.context.recursion_above = u8::MAX;
    assert_ne!(deep.in_core().key(), deep.key());
    assert_eq!(deep.in_core().key().base_bits() ^ deep.key().base_bits(), 1 << 35);
}

#[test]
fn messages() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "fn f(al: A) -> u32 {\n    std::vec::Vec::new(); let v = vec_in![al; 1]; v.contains(&1) as u32\n}";
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    assert!(lint(&RuleSet::ALL, &unit, alloc, &mut out).is_ok());
    let mut said = Rows::new();
    for finding in out.list.iter() {
        let mut line = FixedString::<2048>::new();
        show_message(&RuleSet::ALL, text, &out, finding, &mut line);
        said.push(line);
    }
    assert!(said.iter().any(|s| s.contains("`contains` was renamed `scan_for` (then `.is_some()`)")), "{said:?}");
    assert!(said.iter().any(|s| s.contains("a bare cast to `u32`")), "{said:?}");
    assert!(said.iter().any(|s| s.contains("blaze_own::cap::{Vec, String, Box}") && s.contains("using alloc: Alloc<'_>")), "{said:?}");
}

// ---- the item-alone property ------------------------------------------------------------

/// A finding at a file-absolute range.
type Abs = (Template, u32, u32);

/// The file linted as one unit.
fn whole(text: &str, scope: Scope) -> Vec<Abs> using alloc: Alloc<'_> {
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope };
    match lint(&RuleSet::ALL, &unit, alloc, &mut out) {
        Ok(_) => {
            let mut rows = Vec::with_capacity(out.list.len());
            rows.extend_from_iter(out.list.iter().map(|f| (f.template, f.range.start, f.range.end)));
            rows
        }
        Err(error) => panic!("lint refused the file: {error:?}"),
    }
}

pub(super) fn parsed_zir<'a>(text: &str, alloc: Alloc<'a>) -> LinearGuard<ZirFile, impl FnOnce(ZirFile) + 'a> {
    let zir = with alloc = alloc {
        lower_file(text.as_bytes(), Edition::Edition2024, detect_blaze_extensions(text))
    };
    let Ok(zir) = zir else { panic!("failed to lower ZIR fixture") };
    LinearGuard::new(zir, move |zir| zir.drop_with(alloc))
}

#[test]
fn zir_rejects_an_identifier_ending_inside_a_code_point() {
    let alloc = blaze_own::testing::heap().alloc();
    let zir = parsed_zir("fn μ() {}", alloc);
    let mut view = zir.view();
    let Ok(units) = Units::plan_zir(view, alloc) else { panic!("plan ZIR fixture") };
    let mut copy = [view.token_ranges[0]; 16];
    let ranges = &mut copy[..view.token_ranges.len()];
    ranges.copy_from_slice(view.token_ranges);
    let Some(ident) = ranges.iter_mut().find(|range| range.start == 3) else { panic!("identifier") };
    assert_eq!(ident.end, 5);
    ident.end = 4;
    view.token_ranges = ranges;
    let rules = RuleSet::only(&[Rule::Stops]);
    let mut out = Findings::new_in(alloc);
    let mut scratch = Vec::new();
    let result = units.lint_all_zir(&rules, view, FILE, alloc, &mut out, &mut scratch, |_| {});
    with alloc = alloc { scratch.free(); }
    assert_eq!(result, Err(crate::LintError::BadZirUnit { unit: 1 }));
}

#[test]
fn zir_tokens_match_text_lint_around_item_holes() {
    let text = concat!(
        "#![no_std]\nmod μ {\n    enum ReadErr { Bad([u8; 128]) }\n    /// A documented item.\n",
        "    fn f(inputs: Inputs) -> ids::ContentId {\n",
        "        let crate::keys::Inputs { tag, n, .. } = inputs;\n",
        "        let parsed = parse(n).map_err(move |_e: Foo| MyErr::Bad);\n",
        "        let eager = parsed.ok_or::<ReadErr>(make_err(n));\n",
        "        let named = match parse(n) { Err(cause) => Err(MyErr::Bad), Ok(x) => Ok(x) };\n",
        "        let kept = parse(n).map_err(|_e| format!(\"{_e}\"));\n",
        "        let value = match store.read(n) { Err(_) => None, Ok(x) => x };\n",
        "        match tag { ZirTag::Bind if n != 0 => digest(0..=n, value), _ => todo /* trivia */ !() }\n",
        "    }\n",
        "    fn search() -> Result<(), E> { loop { if fuel == 0 { break; } } Ok(()) }\n",
        "    impl Db { fn commit(&mut self) -> Result<(), E> { self.busy = true; self.flush()?; self.busy = false; Ok(()) } }\n",
        "    fn scan() { for e in fs::read_dir(p)?.flatten() { Vec::contains(&seen, &e); } }\n",
        "    fn round(x: usize) -> usize { (x + 15) & !15 }\n",
        "    fn make() { BrandedAlloc::new(a, brand); }\n",
        "    fn emit(m: HashMap<K, V>) { v.reserve(read_usize(r)?); x.div_ceil(n); for k in m.keys() { write(k); } }\n",
        "    fn lookup() { sym.trim_start_matches('_'); }\n",
        "    fn sort(xs: &mut [f32]) { xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }\n",
        "    fn extend() { unsafe { mem::transmute::<_, &'static str>(s) } }\n",
        "    fn read<T: Copy>(b: &[u8]) -> &[T] { unsafe { slice::from_raw_parts(b.as_ptr().cast(), 1) } }\n",
        "    use blake3::Hasher;\n",
        "    // alloc: after the child\n}\n",
    );
    let alloc = blaze_own::testing::heap().alloc();
    let zir = parsed_zir(text, alloc);
    let view = zir.view();
    let Ok(units) = Units::plan_zir(view, alloc) else { panic!("plan ZIR fixture") };
    let rules = RuleSet::only(&[
        Rule::Allocs, Rule::LeftUndone, Rule::IncompleteKeyHashDestructure, Rule::SilentStoreErrorDrop,
        Rule::LossyMapErr, Rule::SwallowedErrorCause,
        Rule::EagerOkOrConstruct, Rule::LargeResultErr,
        Rule::FailOpenBudgetBreak, Rule::BoolStateAcrossTry, Rule::LossyIoInDigest, Rule::NestedLinearScan,
        Rule::UncheckedAlignRound, Rule::BrandedAllocNew, Rule::UncheckedSliceCopyCast,
        Rule::UncheckedSymbolUnderscoreStrip, Rule::TransmuteLifetimeExtend, Rule::UncheckedNanPartialCmpSort,
        Rule::UnboundedWithCapacity, Rule::Stage0UnsupportedStd, Rule::UnorderedMapIterInCodegen,
    ]);
    let mut scratch = Vec::new();
    let mut expected = Findings::new_in(alloc);
    let mut actual = Findings::new_in(alloc);
    let text_run = units.lint_all(&rules, text, FILE, alloc, &mut expected, &mut scratch, |_| {});
    let zir_run = units.lint_all_zir(&rules, view, FILE, alloc, &mut actual, &mut scratch, |_| {});
    with alloc = alloc { scratch.free(); }
    let Ok(_) = text_run else { panic!("lint fixture failed") };
    let Ok(_) = zir_run else { panic!("lint fixture failed") };
    assert!(expected.list.iter().any(|finding| finding.template == Template::UndoneTodo));
    assert!(expected.list.iter().any(|finding| finding.template == Template::AllocComment));
    for template in [
        Template::IncompleteKeyHashDestructure, Template::SilentStoreErrorDrop,
        Template::LossyMapErr, Template::SwallowedErrorCause,
        Template::EagerOkOrConstruct, Template::LargeResultErr,
        Template::FailOpenBudgetBreak, Template::BoolStateAcrossTry, Template::LossyIoInDigest, Template::NestedLinearScan,
        Template::UncheckedAlignRound, Template::BrandedAllocNew, Template::UncheckedSliceCopyCast,
        Template::UncheckedSymbolUnderscoreStrip, Template::TransmuteLifetimeExtend, Template::UncheckedNanPartialCmpSort,
        Template::UnboundedWithCapacity, Template::Stage0UnsupportedStd, Template::UnorderedMapIterInCodegen,
    ] {
        assert_eq!(expected.list.iter().filter(|finding| finding.template == template).count(), 1, "{template:?}");
    }
    assert_eq!(&*actual.list, &*expected.list);
}

/// The file linted item by item, as a driver does: the root with its items as holes, then each
/// item in its parent's scope for it, its own children as holes. Ranges made absolute.
fn split(text: &str, scope: Scope, prelexed: bool) -> Vec<Abs> using alloc: Alloc<'_> {
    let zir = parsed_zir(text, alloc);
    let Ok(units) = Units::plan_zir(zir.view(), alloc) else { panic!("plan ZIR fixture") };
    let mut scopes = Vec::new();
    let mut runs = Vec::with_capacity(units.list.len());
    let mut out = Findings::new_in(alloc);
    let record = |done: crate::UnitLinted| {
        runs.push((units.list[done.unit].base, done.findings));
    };
    let result = if prelexed {
        units.lint_all_zir(&RuleSet::ALL, zir.view(), scope, alloc, &mut out, &mut scopes, record)
    } else {
        units.lint_all(&RuleSet::ALL, text, scope, alloc, &mut out, &mut scopes, record)
    };
    scopes.free();
    if let Err(error) = result {
        runs.free();
        panic!("lint item fixture: {error:?}");
    }
    let mut got = Vec::new();
    for (base, run) in runs.iter() {
        got.extend_from_iter(out.list[run.range()].iter().map(|f| (f.template, base + f.range.start, base + f.range.end)));
    }
    runs.free();
    got
}

const STATEMENTS: [&str; 40] = [
    "let r = [0u8; 3];",
    "for i in 0..3 {\n    g(i);\n}",
    "let d = dbg!(g(a));",
    "dbg!(x);",
    "let t = Instant /* now */ ::now(); let v = Vec::new();",
    "loop {\n    rx.recv();\n}",
    "let a = x.clone();",
    "// clone: a refcount\nlet b = h.clone();",
    "let c = y.clone(); // clone: deep copy",
    "let n = y as u32;",
    "let m = u32::MAX;",
    "let k = a.len() as usize;",
    "let s = v[i];",
    "let t = v[0];",
    "let u = v[1..2];",
    "let o = x.unwrap();",
    "let p = x.expect(\"why\");",
    "if a != b {\n    panic!(\"no\");\n}",
    "let q = \"x.clone() as u32 panic!() v[i]\";",
    "// x.unwrap() as u8 v[i] format!()",
    "let r = r#\"todo!() format!() unsafe {}\"#;",
    "unsafe { g() };",
    "// SAFETY: g is sound here\nunsafe { g() };",
    "let f = format!(\"{}\", 1);",
    "write!(out, \"x\");",
    "let w = Global;",
    "let x = 1; // alloc: the root's",
    "let z = std::mem::take(&mut a);",
    "let b: std::vec::Vec<u8> = make();",
    "let mut v: blaze_own::cap::Vec<u8> = blaze_own::cap::Vec::new();\nv.insert(0, 1);",
    "let mut d = bstd::cap::Vec::new();\nd.remove(0);",
    "let mut e: blaze_own::cap::Vec<u8> = blaze_own::cap::Vec::from_slice(&[1]);\nlet has = e.contains(&1);",
    "items.insert_many(0, &[1]);",
    "map.insert(1, 2);",
    "NAME(1);",
    "self.NAME();",
    "Self::NAME();",
    "let unwrapped = my_clone;",
    "let g = Clone::clone(&a);",
    "let mut w = g(\n    h.clone(),\n);",
];
const SIGNATURES: [&str; 8] = [
    "(x: u32) -> u32",
    "(&self) -> Result<u8, String>",
    "(a: &str) -> Result<(), &'static str>",
    "() -> Vec<u8>",
    "(v: Vec<u8, Global>)",
    "() -> anyhow::Result<u8>",
    "<T>(t: T) -> Box<dyn std::error::Error>",
    "(&mut self, al: A)",
];
const BEFORE: [&str; 5] = ["", "", "// clone: arc", "// SAFETY: x", "// recursion: calls another impl"];
const ATTRS: [&str; 5] = ["", "", "#[test]", "#[cfg(test)]", "#[inline]"];

fn put_lines(out: &mut String, indent: &str, text: &str) using alloc: Alloc<'_> {
    for line in text.split('\n') {
        out.push_str(indent);
        out.push_str(line);
        out.push('\n');
    }
}

fn gen_fn(tape: &Tape, indent: &str, names: &mut u32, out: &mut String) using alloc: Alloc<'_> {
    let name = fixture_text(format_args!("f{names}"));
    *names += 1;
    let before = *tape.one_of(&BEFORE, "before");
    if !before.is_empty() {
        put_lines(out, indent, before);
    }
    let attr = *tape.one_of(&ATTRS, "attr");
    if !attr.is_empty() {
        put_lines(out, indent, attr);
    }
    let signature = *tape.one_of(&SIGNATURES, "signature");
    put_lines(out, indent, &fixture_text(format_args!("fn {name}{signature} {{")));
    let body = fixture_text(format_args!("{indent}    "));
    let statements = tape.vec(0..=4, "statements", |t| *t.one_of(&STATEMENTS, "statement"));
    for statement in statements {
        for line in statement.split('\n') {
            out.push_str(&body);
            for (at, piece) in line.split("NAME").enumerate() {
                if at != 0 {
                    out.push_str(&name);
                }
                out.push_str(piece);
            }
            out.push('\n');
        }
    }
    put_lines(out, indent, "}");
}

fn gen_fns(tape: &Tape, indent: &str, names: &mut u32, out: &mut String) using alloc: Alloc<'_> {
    let count = tape.below(3, "fns") + 1;
    for _ in 0..count {
        gen_fn(tape, indent, names, out);
    }
}

/// A file of items, each starting its own line, two or three levels deep.
fn gen_file(tape: &Tape) -> String using alloc: Alloc<'_> {
    let mut out = String::new();
    let mut names = 0u32;
    let count = tape.below(4, "items") + 1;
    for _ in 0..count {
        match tape.below(11, "item") {
            9 => put_lines(&mut out, "", "enum E3 {\n    A,\n    B(u8),\n    C { x: u8 },\n}"),
            10 => put_lines(&mut out, "", "const N: usize = 3;"),
            0 => gen_fn(tape, "", &mut names, &mut out),
            1 | 2 => {
                let before = *tape.one_of(&BEFORE, "before");
                if !before.is_empty() {
                    put_lines(&mut out, "", before);
                }
                put_lines(&mut out, "", if tape.coin("trait") { "impl Tr for S {" } else { "impl S {" });
                gen_fns(tape, "    ", &mut names, &mut out);
                put_lines(&mut out, "", "}");
            }
            3 => {
                put_lines(&mut out, "", "mod m {");
                gen_fns(tape, "    ", &mut names, &mut out);
                if tape.coin("nested impl") {
                    put_lines(&mut out, "    ", "impl S {");
                    gen_fns(tape, "        ", &mut names, &mut out);
                    put_lines(&mut out, "    ", "}");
                }
                put_lines(&mut out, "", "}");
            }
            4 => {
                put_lines(&mut out, "", "#[cfg(test)]\nmod tests {");
                gen_fns(tape, "    ", &mut names, &mut out);
                put_lines(&mut out, "", "}");
            }
            5 => put_lines(&mut out, "", "type R = Result<u8, String>;"),
            6 => put_lines(&mut out, "", "use std::collections::HashMap;"),
            7 => put_lines(&mut out, "", "struct S {\n    a: u32,\n    b: std::vec::Vec<u8>,\n}"),
            _ => put_lines(&mut out, "", "const C: u32 = 1 as u32;"),
        }
    }
    out
}

/// A bug a control plants where the checks must see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Plant {
    None,
    /// Every finding's range one byte later.
    RangeOffByOne,
    /// Every edit's range one byte longer: it eats the next token's first byte.
    FixEatsNeighbour,
    /// Keep the last unused mut in place while earlier edits shift its range.
    FixRecurs,
}

/// The token boundaries of `text`: every token's start and end.
fn boundaries(text: &str) -> BTreeSet<u32> using alloc: Alloc<'_> {
    let mut at = 0u32;
    let mut set = BTreeSet::new();
    set.insert(0);
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        at += token.len;
        set.insert(at);
    }
    set
}

/// The significant tokens of `text` (no whitespace or comment): ranges, and whether any is an
/// error token.
fn significant(text: &str) -> (Vec<(u32, u32)>, bool) using alloc: Alloc<'_> {
    let mut at = 0u32;
    let mut out = Vec::new();
    let mut bad = false;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let (start, end) = (at, at + token.len);
        at = end;
        match token.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::Eof => {}
            TokenKind::BlockComment { terminated, .. } => bad |= !terminated,
            TokenKind::Literal { kind, .. } => {
                bad |= match kind {
                    LiteralKind::Int { empty_int, .. } => empty_int,
                    LiteralKind::Float { empty_exponent, .. } => empty_exponent,
                    LiteralKind::Byte { terminated } | LiteralKind::Char { terminated }
                    | LiteralKind::Str { terminated } | LiteralKind::ByteStr { terminated }
                    | LiteralKind::CStr { terminated } => !terminated,
                    LiteralKind::RawStr { n_hashes } | LiteralKind::RawByteStr { n_hashes }
                    | LiteralKind::RawCStr { n_hashes } => n_hashes.is_none(),
                };
                out.push((start, end));
            }
            TokenKind::Unknown | TokenKind::InvalidIdent | TokenKind::UnknownPrefix | TokenKind::UnknownPrefixLifetime => {
                bad = true;
                out.push((start, end));
            }
            TokenKind::Frontmatter { .. } | TokenKind::Ident | TokenKind::RawIdent | TokenKind::ForcedKeywordIdent
            | TokenKind::RawLifetime | TokenKind::GuardedStrPrefix | TokenKind::Lifetime { .. }
            | TokenKind::Semi | TokenKind::Comma | TokenKind::Dot | TokenKind::OpenParen | TokenKind::CloseParen
            | TokenKind::OpenBrace | TokenKind::CloseBrace | TokenKind::OpenBracket | TokenKind::CloseBracket
            | TokenKind::At | TokenKind::Pound | TokenKind::Tilde | TokenKind::Question | TokenKind::Colon
            | TokenKind::Dollar | TokenKind::Eq | TokenKind::Bang | TokenKind::Lt | TokenKind::Gt | TokenKind::Minus
            | TokenKind::And | TokenKind::Or | TokenKind::Plus | TokenKind::Star | TokenKind::Slash | TokenKind::Caret
            | TokenKind::Percent => out.push((start, end)),
        }
    }
    (out, bad)
}

#[test]
fn fix_oracle_rejects_malformed_literals_and_trivia() {
    with alloc = blaze_own::testing::heap().alloc() {
        for text in ["/*", "\"", "b\"", "c\"", "b'", "r#\"x\"", "br\"", "cr\"", "0x", "1e+"] {
            let (tokens, bad) = significant(text);
            tokens.free();
            assert!(bad, "{text}");
        }
        let (tokens, bad) = significant("/* ok */ 'x' b'x' r#\"x\"# 0xff 1e+3");
        tokens.free();
        assert!(!bad);
    }
}

/// The oracle over one generated file.
fn check_file(text: &str, scope: Scope, plant: Plant) -> Result<(), Broke> using alloc: Alloc<'_> {
    let shift = |mut list: Vec<Abs>| {
        if plant == Plant::RangeOffByOne {
            for f in list.iter_mut() {
                f.1 += 1;
                f.2 += 1;
            }
        }
        list.sort_unstable();
        list
    };
    let all = LinearGuard::new(shift(whole(text, scope)), move |rows| rows.drop_with(alloc));
    let parts = LinearGuard::new(shift(split(text, scope, true)), move |rows| rows.drop_with(alloc));
    let cut = LinearGuard::new(boundaries(text), move |cut| with alloc = alloc { cut.free() });
    for (template, start, end) in all.iter() {
        if !cut.contains(start) || !cut.contains(end) {
            return Err(blaze_sim::broke!(oracle: format_args!(
                "a {template:?} range {start}..{end} is off a token boundary in\n{text}"
            )));
        }
    }
    if all.as_slice() != parts.as_slice() {
        return Err(blaze_sim::broke!(oracle: format_args!("the items alone differ from their file:\nfile  {:?}\nitems {:?}\nin\n{text}", all.as_slice(), parts.as_slice())));
    }
    check_fixes(text, scope, plant)
}

/// Every first fix applied: each edit respects token boundaries, the result's tokens are the
/// old ones with those replaced, it lexes, and the corrected sites stay fixed.
fn check_fixes(text: &str, scope: Scope, plant: Plant) -> Result<(), Broke> using alloc: Alloc<'_> {
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope };
    if let Err(error) = lint(&RuleSet::ALL, &unit, alloc, &mut out) {
        return Err(blaze_sim::broke!(harness: format_args!("lint refused: {error:?}")));
    }
    let mut edits = LinearGuard::new(Vec::new(), move |edits: Vec<(Span, &str)>| edits.drop_with(alloc));
    for finding in out.list.iter() {
        if let Some(fix) = out.fixes_of(finding).first() {
            for edit in out.edits_of(fix) {
                let mut range = edit.range;
                if plant == Plant::FixEatsNeighbour && crate::index(range.end) < text.len() {
                    range.end += 1;
                }
                let put = if plant == Plant::FixRecurs && finding.rule() == Rule::UnusedMut
                    && text.rfind("mut") == Some(crate::index(range.start))
                {
                    range.of(text)
                } else {
                    out.text_of(edit)
                };
                edits.push((range, put));
            }
        }
    }
    let new = match apply(text, &edits, alloc) {
        Ok(new) => LinearGuard::new(new, move |new| new.drop_with(alloc)),
        Err(error) => return Err(blaze_sim::broke!(oracle: format_args!("the fixes were refused: {error:?} in\n{text}"))),
    };
    let (old_tokens, _) = significant(text);
    let old_tokens = LinearGuard::new(old_tokens, move |tokens| tokens.drop_with(alloc));
    let mut expected = LinearGuard::new(Vec::new(), move |tokens: Vec<&str>| tokens.drop_with(alloc));
    let mut used = LinearGuard::new(Vec::from_elem(false, edits.len()), move |used| used.drop_with(alloc));
    // Every non-empty edit must cover one or more whole significant tokens without splitting
    // any neighbouring token (trailing/leading whitespace inside the edit is allowed so fixes
    // like removing `mut ` or a whole `use` line leave clean formatting).
    for (at, (r, _)) in edits.iter().enumerate() {
        if r.is_empty() {
            continue;
        }
        for &(ts, te) in old_tokens.iter() {
            let splits_start = r.start > ts && r.start < te;
            let splits_end = r.end > ts && r.end < te;
            if splits_start || splits_end {
                return Err(blaze_sim::broke!(oracle: format_args!(
                    "a fix changes a neighbouring token: edit {:?} splits token {ts}..{te} in\n{text}",
                    edits[at].0
                )));
            }
        }
        // Also ensure the edit covers at least one token and ends no further than the start of
        // the next token (so eating into a 1-byte neighbour like `(` is rejected).
        if let Some(first_covered) = old_tokens.iter().position(|&(ts, te)| ts >= r.start && te <= r.end) {
            let last_covered = old_tokens
                .iter()
                .rposition(|&(ts, te)| ts >= r.start && te <= r.end)
                .unwrap_or(first_covered);
            let covered = last_covered - first_covered + 1;
            // Single-token rename/strip edits must cover exactly 1 token; multi-token fixes
            // (unused-import line/brace rewrites) start on `use`, `::`, or `{`.
            let multi_ok = matches!(
                text.get(crate::index(old_tokens[first_covered].0)..crate::index(old_tokens[first_covered].1)),
                Some("use" | "{" | ":")
            );
            if covered > 1 && !multi_ok {
                return Err(blaze_sim::broke!(oracle: format_args!(
                    "a fix changes a neighbouring token: edit {:?} covers {covered} tokens in\n{text}",
                    edits[at].0
                )));
            }
        }
    }
    let mut tok_idx = 0usize;
    while tok_idx < old_tokens.len() {
        let (start, end) = old_tokens[tok_idx];
        match edits.iter().position(|(r, _)| !r.is_empty() && r.start <= start && end <= r.end) {
            Some(at) => {
                if !used[at] {
                    used[at] = true;
                    let (put, _) = significant(edits[at].1);
                    expected.extend_from_iter(put.iter().map(|(a, b)| &edits[at].1[crate::index(*a)..crate::index(*b)]));
                    put.free();
                }
            }
            None => expected.push(&text[crate::index(start)..crate::index(end)]),
        }
        for (at, (r, put)) in edits.iter().enumerate() {
            if r.is_empty() && r.start == end {
                used[at] = true;
                let (tokens, _) = significant(put);
                expected.extend_from_iter(tokens.iter().map(|(a, b)| &put[crate::index(*a)..crate::index(*b)]));
                tokens.free();
            }
        }
        tok_idx += 1;
    }
    if let Some(at) = used.iter().position(|u| !u) {
        return Err(blaze_sim::broke!(oracle: format_args!(
            "a fix changes a neighbouring token: edit {:?} is not one whole token in\n{text}",
            edits[at].0
        )));
    }
    let new = new.as_str();
    let (new_tokens, bad) = significant(new);
    let matches = new_tokens.iter().map(|(a, b)| &new[crate::index(*a)..crate::index(*b)]).eq(expected.iter().copied());
    new_tokens.free();
    if bad {
        return Err(blaze_sim::broke!(oracle: format_args!("the fixed text does not lex:\n{new}")));
    }
    if !matches {
        return Err(blaze_sim::broke!(oracle: format_args!("a fix changes a neighbouring token:\n{text}\nbecame\n{new}")));
    }
    // Project the original span through all disjoint edits, including insertions at either
    // boundary. A deletion leaves a point. An unrelated site of this template may lack a fix.
    let project = |at: u32, right: bool| {
        let mut retained = crate::index(at);
        let mut added = 0usize;
        for &(range, put) in edits.iter() {
            retained -= crate::index(at.min(range.end).saturating_sub(range.start));
            if (right && (range.start < at || (range.is_empty() && range.start == at)))
                || (!right && range.end <= at && range.start < at)
            {
                added += put.len();
            }
        }
        retained + added
    };
    let again = LinearGuard::new(whole(new, scope), move |rows| rows.drop_with(alloc));
    for finding in out.list.iter() {
        let Some(fix) = out.fixes_of(finding).first() else { continue };
        let recurs = |site: Span| {
            let lo = project(site.start, false);
            let hi = project(site.end, true);
            again.iter().any(|&(template, start, end)| {
                template == finding.template && (crate::index(start) == lo
                    || (crate::index(start) < hi && crate::index(end) > lo))
            })
        };
        if recurs(finding.range) || out.edits_of(fix).iter().any(|edit| recurs(edit.range)) {
            return Err(blaze_sim::broke!(oracle: format_args!(
                "{:?} still reports after its fix at {:?}:\n{new}", finding.template, finding.range
            )));
        }
    }
    Ok(())
}

#[test]
fn fix_oracle_catches_a_recurring_non_rename_after_an_earlier_deletion() {
    let text = "fn f(mut x: u32, mut y: u32) -> u32 { x + y }";
    with alloc = blaze_own::testing::heap().alloc() {
        assert!(check_fixes(text, FILE, Plant::None).is_ok());
        assert!(check_fixes(text, FILE, Plant::FixRecurs).is_err());
    }
}

fn run_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let text = gen_file(tape);
        let scope = Scope::file(TestBits::NONE, tape.coin("bin root"), false);
        let result = check_file(&text, scope, plant);
        text.free();
        result
    }
}

#[test]
fn item_alone_equals_item_in_file() {
    blaze_sim::check(Config::cases(300), |tape| run_case(tape, Plant::None));
}

/// Which place map the own-text property plants (rule 23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OwnPlant {
    None,
    /// An own range taken as the unit's: no child before it given its length back.
    Unshifted,
}

/// The file linted unit by unit over each unit's OWN text (each child one `HOLE_MARK`), as the
/// Lints stage does (blaze-cli lints.rs), each range given its children's lengths back by
/// `real_range`; and every place of each unit outside its children through `own_place` and
/// `real_place` and back to itself.
fn split_own(text: &str, scope: Scope, plant: OwnPlant) -> Result<Vec<Abs>, Broke> using alloc: Alloc<'_> {
    let zir = parsed_zir(text, alloc);
    let units = Units::plan_zir(zir.view(), alloc).map_err(|e| blaze_sim::broke!(harness: format_args!("the units were refused: {e:?}")))?;
    let variants = Variants::gather(text, alloc).map_err(|e| blaze_sim::broke!(harness: format_args!("the file's variants were refused: {e:?}")))?;
    let mut scopes = LinearGuard::new(Vec::from_elem(scope, units.list.len()), move |scopes| scopes.drop_with(alloc));
    let mut got = LinearGuard::new(Vec::new(), move |rows: Vec<Abs>| rows.drop_with(alloc));
    let mut out = Findings::new_in(alloc);
    for at in 0..units.list.len() {
        let plan = units.list[at];
        let holes = units.holes_of(at);
        for real in 0..=(plan.end - plan.base) {
            if holes.iter().any(|hole| real > hole.start && real < hole.end) {
                continue;
            }
            let back = crate::real_place(holes.iter().copied(), crate::own_place(holes, real));
            if back != Some(real) {
                return Err(blaze_sim::broke!(oracle: format_args!("unit {at}: place {real} came back as {back:?} through its own text\n{text}")));
            }
        }
        let own = units.own(at, text, alloc).map_err(|e| blaze_sim::broke!(harness: format_args!("unit {at}'s own text was refused: {e:?}")))?;
        out.clear();
        let geometry = crate::Geometry { base: plan.base, len: plan.end - plan.base, holes };
        // Import items are holes. Supply their bindings before walking this unit, as in lint_all_zir.
        let mut here = scopes[at];
        let view = zir.view();
        if here.test == TestBits::NONE && (at == 0 || view.item_kind.get(at - 1) == Some(&blaze_zir::ItemKind::Mod.byte())) {
            here = here.with_module_bindings(crate::module_bindings_zir(view, at), at != 0);
        }
        let linted = crate::lint_own_in(&RuleSet::ALL, &own, here, geometry, Some(variants.view()), alloc, &mut out)
            .map_err(|e| blaze_sim::broke!(harness: format_args!("lint refused unit {at}'s own text: {e:?}")))?;
        for (child, given) in units.children_of(at).iter().zip(linted.children.iter()) {
            scopes[crate::index(*child)] = *given;
        }
        for finding in out.list.iter() {
            let range = match plant {
                OwnPlant::None => crate::real_range(holes, finding.range)
                    .ok_or_else(|| blaze_sim::broke!(oracle: format_args!("unit {at}: own range {:?} has no place in the unit\n{text}", finding.range)))?,
                OwnPlant::Unshifted => finding.range,
            };
            got.push((finding.template, plan.base + range.start, plan.base + range.end));
        }
    }
    got.sort_unstable();
    Ok(LinearGuard::dismiss(got))
}

/// Check just this rule because whole-file import diagnostics need not be item-local.
fn assert_partitioned_findings(text: &str, scope: Scope, template: Template, expected: &[Abs]) using alloc: Alloc<'_> {
    let check = |mode: &str, rows: Vec<Abs>| {
        let matches = rows.iter().filter(|row| row.0 == template).eq(expected.iter());
        rows.free();
        assert!(matches, "{mode} expected {expected:?} in {text}");
    };
    check("whole", whole(text, scope));
    check("text items", split(text, scope, false));
    check("ZIR items", split(text, scope, true));
    let Ok(own) = split_own(text, scope, OwnPlant::None) else { panic!("lint own fixture failed") };
    check("own", own);
}

#[test]
fn local_scan_helper_and_ufcs_survive_item_holes() {
    let text = "fn f() { let lookup = |k| xs.iter().position(|x| x == k); for x in items { lookup(x); Vec::contains(&xs, &x); } }";
    let template = Template::NestedLinearScan;
    let expected = ["lookup(x)", "Vec::contains(&xs, &x)"].map(|call| {
        let Some(start) = text.find(call).map(crate::low_u32) else { panic!("missing fixture item") };
        (template, start, start + crate::low_u32(call.len()))
    });
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        assert_partitioned_findings(text, FILE, template, &expected);
    }
}

#[test]
fn symbol_context_survives_item_holes_and_stops_at_branch_boundaries() {
    let alloc = blaze_own::testing::heap().alloc();
    let template = Template::UncheckedSymbolUnderscoreStrip;
    for text in [
        "fn lookup_name(name: &str) -> &str {
            if let Some(verbatim) = name.strip_prefix('\\x01') {
                return verbatim.strip_prefix('_').unwrap_or(verbatim);
            }
            name
        }",
        "fn outer() {
            fn resolve_symbol(name: &str, path: &str) {
                path.trim_start_matches('_');
                name.strip_prefix('_');
            }
            fn parse(name: &str) { name.trim_start_matches('_'); }
        }",
        "fn f(sym: &str) {
            if sym.strip_prefix('_').is_some() && is_macho {
                sym.trim_start_matches('_');
            }
        }",
        "fn f() {
            if is_macho {
                fn guarded(sym: &str) { sym.trim_start_matches('_'); }
            }
            if !is_macho && enabled { return; } else {
                fn lookup(sym: &str) { sym.strip_prefix('_'); }
            }
        }",
        "fn f(sym: &str) {
            match fmt {
                MachO if enabled => if ready {
                    sym.trim_start_matches('_');
                } else {
                    sym.trim_start_matches('_');
                },
                Elf | MachO => { sym.strip_prefix('_'); }
            }
        }",
        "fn f(sym: &str) {
            stringify!(MachO => value);
            sym.strip_prefix('_');
        }",
    ] {
        let method = "strip_prefix";
        let Some(start) = text.rfind(method).map(crate::low_u32) else { panic!("missing fixture item") };
        with alloc = alloc {
            assert_partitioned_findings(text, FILE, template, &[(template, start, start + crate::low_u32(method.len()))]);
        }
    }
}

#[test]
fn inherited_rule_context_has_distinct_scope_key_bits() {
    for (flag, shift) in [
        (crate::allowed::ALLOW_UNORDERED, 51),
        (crate::allowed::ALLOW_STAGE0, 52),
        (crate::allowed::ALLOW_CAPACITY, 53),
        (crate::allowed::ALLOW_PARTIAL_SORT, 54),
        (crate::allowed::SYMBOL_CONTEXT, 55),
        (crate::allowed::ALLOW_SYMBOL_STRIP, 56),
        (crate::allowed::ALLOW_TRANSMUTE, 57),
        (crate::allowed::BLAZE_OWN, 58),
    ] {
        let scope = FILE.with_file_facts(OwnHeads::NONE, flag);
        assert_eq!(scope.key().base_bits() ^ FILE.key().base_bits(), 1u128 << shift);
    }
}

#[test]
fn inherited_rule_exemptions_stop_at_item_boundaries() {
    let alloc = blaze_own::testing::heap().alloc();
    for (template, text, method) in [
        (Template::UnboundedWithCapacity,
            "mod a { #![allow(blaze::unbounded_with_capacity)] fn f() { v.reserve(read_usize(r)?); } }
             fn g() { v.reserve(read_usize(r)?); }", "reserve"),
        (Template::Stage0UnsupportedStd,
            "mod a { #![allow(blaze::stage0_unsupported_std)] fn f() { x.div_ceil(n); } }
             fn g() { x.div_ceil(n); }", "div_ceil"),
        (Template::UnorderedMapIterInCodegen,
            "mod a { #![allow(blaze::unordered_map_iter_in_codegen)] fn emit(m: HashSet<K>) { for k in m {} } }
             fn emit(m: HashSet<K>) { for k in m {} }", "m"),
        (Template::UncheckedSymbolUnderscoreStrip,
            "mod a { #![allow(blaze::unchecked_symbol_underscore_strip)] fn f() { sym.strip_prefix('_'); } }
             #[cfg(target_os = \"macos\")] mod b { fn f() { sym.strip_prefix('_'); } }
             fn g() { sym.strip_prefix('_'); }", "strip_prefix"),
        (Template::UncheckedNanPartialCmpSort,
            "mod a { #![allow(blaze::unchecked_nan_partial_cmp_sort)] fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); } }
             fn g() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }", "sort_by"),
        (Template::TransmuteLifetimeExtend,
            "mod a { #![expect(blaze::transmute_lifetime_extend)] fn f() { transmute::<_, &'static T>(x); } }
             fn g() { transmute::<_, &'static T>(x); }", "transmute"),
    ] {
        let Some(start) = text.rfind(method).map(crate::low_u32) else { panic!("missing fixture item") };
        with alloc = alloc {
            assert_partitioned_findings(text, FILE, template, &[(template, start, start + crate::low_u32(method.len()))]);
        }
    }
}

#[test]
fn file_marks_have_distinct_root_and_scope_key_bits() {
    assert_eq!(crate::ScopeKey::BYTES, 34);
    for bit in 0..32 {
        let marks = FileMarks(1u32 << bit);
        let root = RootMarks { file_marks: marks, ..RootMarks::NONE };
        assert_eq!(&root.key().0[crate::LintLevels::KEY_BYTES + 1..], &marks.0.to_le_bytes());
        let mut expected = FILE.key().0;
        let [a, b, c, d] = marks.0.to_le_bytes();
        expected[8..10].copy_from_slice(&[a, b]);
        expected[32..34].copy_from_slice(&[c, d]);
        assert_eq!(FILE.with_marks(marks).key().0, expected);
    }
}

#[test]
fn impl_copy_params_have_distinct_scope_key_bits() {
    assert_eq!(FILE.impl_copy_params, 0);
    for bit in 0..26 {
        let scope = Scope { impl_copy_params: 1u32 << bit, ..FILE };
        assert_eq!(scope.key().base_bits() ^ FILE.key().base_bits(), 1u128 << (101 + bit));
    }
}

#[test]
fn method_scope_carries_unproven_copy_params_even_without_parent_rules() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "impl<A: Copy, Z: Copy, T: Copy + Pod> Buffer<A, Z, T> { fn read(&self) {} }";
    let Some(start) = text.find("fn read").map(crate::low_u32) else { panic!("missing fixture item") };
    let holes = [Span::new(start, start + crate::low_u32("fn read(&self) {}".len()))];
    let unit = Unit { text, holes: &holes, scope: FILE };
    let mut out = Findings::new_in(alloc);
    let Ok(parent) = lint(&RuleSet::only(&[]), &unit, alloc, &mut out) else { panic!("lint impl") };
    assert_eq!(parent.children.len(), 1);
    assert_eq!(parent.children[0].impl_copy_params, 1 | (1 << 25));
}

#[test]
fn impl_copy_bounds_survive_method_holes_and_stop_at_nested_functions() {
    let alloc = blaze_own::testing::heap().alloc();
    let template = Template::UncheckedSliceCopyCast;
    for (text, expected) in [
        (
            "impl<T: Copy> Buffer<T> {
                fn read(&self) -> &[T] { unsafe { core::mem::transmute(self.bytes()) } }
            }",
            true,
        ),
        (
            "impl<T: Copy + Pod> Buffer<T> {
                fn read(&self) -> &[T] { unsafe { core::mem::transmute(self.bytes()) } }
            }",
            false,
        ),
        (
            "impl<T: Copy> Buffer<T> {
                fn read(&self) -> &[T] where T: Pod { unsafe { core::mem::transmute(self.bytes()) } }
            }",
            false,
        ),
        (
            "impl<T: Copy> Buffer<T> {
                fn read(&self) {
                    fn inner<T>(bytes: &[u8]) -> &[T] { unsafe { core::mem::transmute(bytes) } }
                }
            }",
            false,
        ),
    ] {
        let Some(start) = text.find("transmute").map(crate::low_u32) else { panic!("missing fixture item") };
        let hit = (template, start, start + crate::low_u32("transmute".len()));
        with alloc = alloc {
            assert_partitioned_findings(text, FILE, template, expected.then_some(hit).as_slice());
        }
    }
}

#[test]
fn digest_context_is_local_and_survives_item_holes() {
    let mut digest = FILE;
    assert!(!digest.has_digest_context);
    digest.has_digest_context = true;
    assert_eq!(digest.key().base_bits() ^ FILE.key().base_bits(), 1u128 << 100);
    let alloc = blaze_own::testing::heap().alloc();
    for (text, expected) in [
        ("use blake3::Hasher; fn scan() { read_dir(p)?.flatten(); }", true),
        ("fn scan() { read_dir(p)?.flatten(); } use blake3::Hasher;", true),
        ("fn scan() { read_dir(p)?.flatten(); } extern crate blaze_blake3;", true),
        ("#[cfg(all(unix, test))] extern crate blake3; fn scan() { read_dir(p)?.flatten(); }", false),
        ("use blake3::Hasher; mod other { fn scan() { read_dir(p)?.flatten(); } }", false),
        ("use blake3::Hasher; mod other { use super::*; fn scan() { read_dir(p)?.flatten(); } }", true),
        ("fn a() { Hasher::new(); } fn b() { read_dir(p)?.flatten(); }", false),
        ("fn scan() { read_dir(p)?.flatten(); } fn a() { use blake3::Hasher; }", false),
        ("fn listing_digest() { read_dir(p)?.flatten(); }", true),
        (
            "mod a { fn scan() { read_dir(p)?.flatten(); } use keys::ContentId; }
             mod b { fn scan() { read_dir(q)?.flatten(); } }",
            true,
        ),
    ] {
        with alloc = alloc {
            let Some(start) = text.find("flatten").map(crate::low_u32) else { panic!("missing fixture item") };
            let hit = (Template::LossyIoInDigest, start, start + 7);
            assert_partitioned_findings(text, FILE, hit.0, expected.then_some(hit).as_slice());
        }
    }
}

/// An impl whose own text has a finding AFTER a child: the `// alloc:` hatch (allocs' `comment`,
/// a plain comment, so no item's) behind a method's hole. `gen_file`'s findings are nearly all in
/// leaf units (bodies, consts), where no hole is before them, so without this the own-text
/// property seldom sees a child given its length back, and its control's plant (a range not
/// shifted) was missed in 300 cases (c111, 2026-11-21).
const HATCH_AFTER_CHILD: &str = "impl S {\n    fn hatch(&self) -> u8 {\n        1\n    }\n    // alloc: after a child\n}";

fn run_own_case(tape: &Tape, plant: OwnPlant) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut text = LinearGuard::new(gen_file(tape), move |text| text.drop_with(alloc));
        if tape.coin("a finding after a child") {
            put_lines(&mut text, "", HATCH_AFTER_CHILD);
        }
        let text = text.as_str();
        let scope = Scope::file(TestBits::NONE, tape.coin("bin root"), false);
        let mut all = LinearGuard::new(whole(text, scope), move |rows| rows.drop_with(alloc));
        all.sort_unstable();
        let own = split_own(text, scope, plant)?;
        let equal = all.as_slice() == own.as_slice();
        let result = if equal {
            Ok(())
        } else {
            Err(blaze_sim::broke!(oracle: format_args!("the units' own texts differ from their file:\nfile {:?}\nown  {:?}\nin\n{text}", all.as_slice(), own.as_slice())))
        };
        own.free();
        result
    }
}

/// Each unit linted over its own text, each child one mark, finds what the file finds, at the
/// same places once each child before a finding is given its length back (blaze-cli lints.rs
/// keys a unit by that text alone, so a child that grows moves no other unit's key).
#[test]
fn own_texts_find_what_the_file_finds() {
    blaze_sim::check(Config::cases(300), |tape| run_own_case(tape, OwnPlant::None));
}

#[test]
fn control_own_range_unshifted() {
    blaze_sim::control(Config::cases(300), OwnPlant::None, OwnPlant::Unshifted, "own texts differ from their file", run_own_case);
}

/// The balanced-parenthesis walk agrees with the independent item-parent column.
#[test]
fn units_plan_matches_zir_item_parents() {
    blaze_sim::check(Config::cases(200), |tape| {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
        let text = LinearGuard::new(gen_file(tape), move |text| text.drop_with(alloc));
        let zir = parsed_zir(&text, alloc);
        let view = zir.view();
        let units = Units::plan_zir(view, alloc).map_err(|e| blaze_sim::broke!(oracle: format_args!("{e:?}")))?;
        for unit in 0..units.list.len() {
            let parent = unit.checked_sub(1).map_or(blaze_zir::NONE, crate::low_u32);
            let base = units.list[unit].base;
            let want = Rows::from_iter(view.item_parent.iter().enumerate()
                .filter(|&(_, &p)| p == parent)
                .map(|(index, _)| {
                    let start = view.item_file_starts[index];
                    let end = view.token_ranges[crate::index(view.item_tokens[index].end) - 1].end;
                    (Span::new(start - base, end - base), crate::low_u32(index) + 1)
                }));
            let got = Rows::from_iter(units.holes_of(unit).iter().copied().zip(units.children_of(unit).iter().copied()));
            if &*got != &*want {
                return Err(blaze_sim::broke!(oracle: format_args!("unit {unit}: planned {got:?}, the ZIR parent column says {want:?}\n{}", text.as_str())));
            }
        }
        Ok(())
        }
    });
}

#[test]
fn control_range_off_by_one() {
    blaze_sim::control(Config::cases(100), Plant::None, Plant::RangeOffByOne, "off a token boundary", run_case);
}

#[test]
fn control_fix_eats_neighbour() {
    blaze_sim::control(Config::cases(200), Plant::None, Plant::FixEatsNeighbour, "neighbouring token", run_case);
}

#[test]
fn sota_new_rules_and_wired_lints() {
    // 1. Newly wired Rule::lint() names opt in via `#![deny(blaze::..)]`.
    for (rule, name) in [
        (Rule::AmbientHasher, "default_hasher"),
        (Rule::NoAsync, "async_fn"),
        (Rule::Casts, "as_cast"),
        (Rule::Untyped, "untyped_error"),
        (Rule::UnboundedWait, "unbounded_wait"),
        (Rule::WorkspaceUnsafe, "workspace_unsafe"),
        (Rule::SeqCstUnexplained, "seqcst_unexplained"),
        (Rule::RawSync, "raw_sync"),
        (Rule::BlockingOnPool, "blocking_on_pool"),
        (Rule::Transmute, "transmute"),
    ] {
        assert_eq!(rule.lint(), Some(name), "rule {:?} lint name", rule);
        let root = fixture_text(format_args!("#![deny(blaze::{name})]\n"));
        let marks = RootMarks::read(&root);
        assert!(marks.denies(rule), "RootMarks did not enable {name}");
    }

    // 2. WorkspaceUnsafe: refused without trust attr, allowed with `#![blaze::trust(unsafe, reason = "...")]`.
    let wu = RuleSet::only(&[Rule::WorkspaceUnsafe]);
    assert!(!found(&wu, "fn f() { unsafe { foo() } }", FILE).is_empty());
    assert!(!found(&wu, "unsafe fn g() {}", FILE).is_empty());
    let trusted_marks = RootMarks::read("#![blaze::trust(unsafe, reason = \"FFI syscall wrapper\")]\n");
    let trusted_scope = trusted_marks.scope(FILE);
    assert!(found(&wu, "fn f() { unsafe { foo() } }", trusted_scope).is_empty());
    let empty_reason = RootMarks::read("#![blaze::trust(unsafe, reason = \"\")]\n");
    assert!(!found(&wu, "fn f() { unsafe { foo() } }", empty_reason.scope(FILE)).is_empty());

    // 3. SeqCstUnexplained: refused bare, accepted with `// seqcst: ...`.
    let sc = RuleSet::only(&[Rule::SeqCstUnexplained]);
    assert!(!found(&sc, "fn f(a: &AtomicU64) { a.load(Ordering::SeqCst); }", FILE).is_empty());
    assert!(found(&sc, "fn f(a: &AtomicU64) {\n    // seqcst: total order across producer and consumer\n    a.load(Ordering::SeqCst);\n}", FILE).is_empty());

    // 4. RawSync, BlockingOnPool, Transmute.
    none(Rule::RawSync, &["use bstd::sync::Barrier; use bstd::sync::RwLock;"]);
    assert_eq!(kinds(Rule::RawSync, "use std::sync::Barrier; use std::sync::RwLock;"), ["raw-sync", "raw-sync"]);
    assert!(!kinds(Rule::RawSync, "fn f() { let _ = sync::Mutex::new(0); }").is_empty());
    assert!(!kinds(Rule::RawSync, "fn f() { let _ = mpsc::channel(); }").is_empty());
    assert!(!kinds(Rule::BlockingOnPool, "fn f() { thread::sleep(d); }").is_empty());
    assert!(!kinds(Rule::BlockingOnPool, "fn f() { hint::spin_loop(); }").is_empty());
    assert!(!kinds(Rule::Transmute, "fn f(x: u32) -> f32 { unsafe { mem::transmute(x) } }").is_empty());

    // 5. Strengthened AmbientHasher & AmbientHeap.
    assert!(!kinds(Rule::AmbientHasher, "fn f() { let _ = HashMap::new(); }").is_empty());
    assert!(!kinds(Rule::AmbientHasher, "fn f() { let _ = rustc_hash::FxHashMap::default(); }").is_empty());
    assert!(!kinds(Rule::AmbientHeap, "fn f() { let _ = BTreeMap::new(); }").is_empty());
    assert!(!kinds(Rule::AmbientHeap, "fn f() { let _ = VecDeque::new(); }").is_empty());
}

#[test]
fn newtype_discipline_rules() {
    for (rule, name) in [
        (Rule::BoolParam, "bool_param"),
        (Rule::SwappableParameters, "swappable_parameters"),
        (Rule::PrimitiveMeaning, "primitive_meaning"),
    ] {
        assert_eq!(rule.lint(), Some(name));
        let root = fixture_text(format_args!("#![deny(blaze::{name})]\n"));
        assert!(RootMarks::read(&root).denies(rule));
    }

    // BoolParam: catches `pub fn` bool flags, ignores private fns and trivial `set_*` setters.
    assert_eq!(kinds(Rule::BoolParam, "pub fn open(path: &Path, create: bool) {}"), ["bool-param"]);
    assert!(kinds(Rule::BoolParam, "fn helper(create: bool) {}").is_empty());
    assert!(kinds(Rule::BoolParam, "pub fn set_enabled(&mut self, enabled: bool) {}").is_empty());

    // SwappableParameters: catches adjacent same-primitive params, ignores symmetric `(x, y)` / `(min, max)`.
    assert_eq!(
        kinds(Rule::SwappableParameters, "pub fn connect(host: &str, user: &str) {}"),
        ["swappable-parameters"]
    );
    assert_eq!(
        kinds(Rule::SwappableParameters, "pub fn copy_range(src: u32, dst: u32) {}"),
        ["swappable-parameters"]
    );
    assert!(kinds(Rule::SwappableParameters, "pub fn point(x: f32, y: f32, z: f32) {}").is_empty());
    assert!(kinds(Rule::SwappableParameters, "pub fn clamp(min: u64, max: u64) {}").is_empty());
    assert!(kinds(Rule::SwappableParameters, "pub fn typed(src: SrcId, dst: DstId) {}").is_empty());

    // PrimitiveMeaning: catches bare numeric unit/ID params, ignores newtypes and generic counts.
    assert_eq!(
        kinds(Rule::PrimitiveMeaning, "pub fn wait_for(timeout_ms: u64, node_id: u32) {}"),
        ["primitive-meaning", "primitive-meaning"]
    );
    assert_eq!(
        kinds(Rule::PrimitiveMeaning, "pub fn bind(port: u16) {}"),
        ["primitive-meaning"]
    );
    assert!(kinds(Rule::PrimitiveMeaning, "pub fn wait_for(timeout: Duration, node: NodeId) {}").is_empty());
    assert!(kinds(Rule::PrimitiveMeaning, "pub fn reserve(count: usize) {}").is_empty());

    // AnonTupleReturn: denies `(Option<T>, bool)`, `(T, bool)`, `Option<(A, B, C)>`, `Result<(T, bool), E>`,
    // while allowing `()`, `(u32, u32)`, and named structs.
    assert_eq!(Rule::AnonTupleReturn.lint(), Some("anon_tuple_return"));
    assert!(RootMarks::read("#![deny(blaze::anon_tuple_return)]\n").denies(Rule::AnonTupleReturn));
    assert_eq!(
        kinds(Rule::AnonTupleReturn, "fn classify(s: &str) -> (Option<PrimKind>, bool) { todo!() }"),
        ["anon-tuple-return"]
    );
    assert_eq!(
        kinds(Rule::AnonTupleReturn, "fn parse(x: usize) -> Option<(Span, Span, Option<PrimKind>, bool)> { None }"),
        ["anon-tuple-return"]
    );
    assert_eq!(
        kinds(Rule::AnonTupleReturn, "pub fn step() -> Result<(u32, bool), Err> { todo!() }"),
        ["anon-tuple-return"]
    );
    assert_eq!(
        kinds(Rule::AnonTupleReturn, "fn triple() -> (u32, u32, u32) { (1, 2, 3) }"),
        ["anon-tuple-return"]
    );
    assert!(kinds(Rule::AnonTupleReturn, "fn ok() -> () {}").is_empty());
    assert!(kinds(Rule::AnonTupleReturn, "fn pair() -> (u32, u32) { (1, 2) }").is_empty());
    assert!(kinds(Rule::AnonTupleReturn, "fn named() -> PrimClass { todo!() }").is_empty());
}

#[test]
fn profile_guided_linting_and_advisor() {
    let src = concat!(
        "fn cold_fn() { let _ = x.clone(); }\n",
        "fn hot_fn() {\n",
        "    let v = Vec::new();\n",
        "    for _ in 0..10 { map.clear(); }\n",
        "    let _ = slice.binary_search(&k);\n",
        "    let _ = y.clone();\n",
        "}\n",
        "struct Bad { count: AtomicU64 }\n",
        "struct Good { count: CachePadded<AtomicU64> }\n",
    );

    let Some(cold_start) = src.find("fn cold_fn").map(crate::low_u32) else { panic!("missing fixture item") };
    let Some(hot_start) = src.find("fn hot_fn").map(crate::low_u32) else { panic!("missing fixture item") };
    let Some(struct_start) = src.find("struct Bad").map(crate::low_u32) else { panic!("missing fixture item") };
    let fn_spans = [
        FnSpan::for_symbol(Span::new(cold_start, hot_start), "cold_fn"),
        FnSpan::for_symbol(Span::new(hot_start, struct_start), "hot_fn"),
    ];
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
    let hints = PgoHints::from_sites(&[
            HotSite::for_symbol("hot_fn", 90_000, 90_000),
            HotSite::for_symbol("cold_fn", 10, 100),
    ]);

    let rules = RuleSet::only(&[Rule::Clones]);
    let mut findings = Findings::new_in(alloc);
    let Ok(_) = lint(&rules, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut findings) else { panic!("lint fixture failed") };
    assert_eq!(findings.list.len(), 2);

    // Default policy: hot_fn's clone is promoted to Error and ranked first; cold_fn stays Advice.
    let ranked = rank_findings(&findings, &Levels::ADVICE, &fn_spans, &hints, PgoPolicy::DEFAULT);
    assert_eq!(ranked.len(), 2);
    assert_eq!(ranked[0].heat, Heat::Critical);
    assert_eq!(ranked[0].level, EffectiveLevel::Error);
    assert_eq!(ranked[1].heat, Heat::Cold);
    assert_eq!(ranked[1].level, EffectiveLevel::Advice);

    // HOT_ONLY policy suppresses cold perf noise while keeping hot errors.
    ranked.free();
    let hot_only = rank_findings(&findings, &Levels::ADVICE, &fn_spans, &hints, PgoPolicy::HOT_ONLY);
    assert_eq!(hot_only.len(), 1);
    assert_eq!(hot_only[0].heat, Heat::Critical);

    // PGO-guided advisor fires on hot Vec::new, loop .clear(), .binary_search, and bare AtomicU64 —
    // and does NOT fire on CachePadded<AtomicU64>.
    hot_only.free();
    let advice = suggest_from_pgo(src, &fn_spans, &hints, Heat::Hot);
    let mut kinds_found = Vec::new();
    kinds_found.extend_from_iter(advice.iter().map(|a| a.kind));
    kinds_found.sort_unstable();
    assert_eq!(
        kinds_found.as_slice(),
        [
            AdviceKind::UseGenMapForHotClear,
            AdviceKind::UseSmallVecForHotLocal,
            AdviceKind::UseCachePadded,
            AdviceKind::UseInterpSearch,
        ]
    );
    assert!(AdviceKind::UseSmallVecForHotLocal.message().contains("bstd::vec::FixedVec"));
    assert!(AdviceKind::UseGenMapForHotClear.message().contains("generation tags"));
    kinds_found.free();
    advice.free();
    hints.free();
    }
}

#[test]
fn dup_and_health_scanner() {
    // Two alpha-equivalent functions with renamed variables -> ExactClone!
    let src = concat!(
        "fn compute_alpha(a: u64, b: u64) -> u64 {\n",
        "    let mut acc = a.wrapping_add(b);\n",
        "    for i in 0..16 {\n",
        "        acc = acc.wrapping_mul(31).wrapping_add(i);\n",
        "        if acc > 1000 { acc ^= b; }\n",
        "    }\n",
        "    acc\n",
        "}\n",
        "fn compute_beta(x: u64, y: u64) -> u64 {\n",
        "    let mut sum = x.wrapping_add(y);\n",
        "    for k in 0..16 {\n",
        "        sum = sum.wrapping_mul(31).wrapping_add(k);\n",
        "        if sum > 1000 { sum ^= y; }\n",
        "    }\n",
        "    sum\n",
        "}\n",
        "fn nested_mess(flag: bool) -> bool {\n",
        "    if flag { if flag { if flag { if flag { if flag { return true; } } } } }\n",
        "    if flag { true } else { false }\n",
        "}\n",
    );

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
    let fps = fingerprint_file(0, src, 12, alloc);
    assert_eq!(fps.len(), 3);
    assert_eq!((fps[0].token_count, fps[1].token_count, fps[2].token_count), (46, 46, 32));
    assert_eq!(fps[0].exact_hash, fps[1].exact_hash);
    assert_eq!(fps[0].minhash, fps[1].minhash);
    let dups = find_duplicates(&fps, alloc);
    assert_eq!(dups.len(), 1);
    assert_eq!(dups[0].kind, CloneKind::ExactClone);
    assert_eq!(dups[0].similarity_pct, 100);
    assert_eq!((dups[0].first_range, dups[0].second_range), (fps[0].range, fps[1].range));

    let health = analyze_health(src, HealthLimits::DEFAULT);
    assert!(health.iter().any(|h| h.kind == HealthKind::DeepNesting));
    assert!(health.iter().any(|h| h.kind == HealthKind::RedundantBoolIf));
    health.free();
    }

    // HandWrittenDerivable catches >= 8-arm integer discriminant tables; ProcMacroDef catches #[proc_macro*].
    let hand_table = concat!(
        "fn tag(k: K) -> u8 { match k {\n",
        "    K::A => 1, K::B => 2, K::C => 3, K::D => 4,\n",
        "    K::E => 5, K::F => 6, K::G => 7, K::H => 8, _ => 9,\n",
        "} }\n",
    );
    assert_eq!(kinds(Rule::HandWrittenDerivable, hand_table), ["hand-written-discriminant"]);
    assert_eq!(
        kinds(Rule::ProcMacroDef, "#[proc_macro_derive(Foo)] pub fn foo(ts: TokenStream) -> TokenStream { ts }"),
        ["proc-macro-def"]
    );
}

#[test]
fn reference_patterns_match_across_files_at_the_driver_threshold() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = "fn f(xs: &[u64], cap: u64) { let mut sum = 0; for &x in xs { sum = sum.wrapping_add(x.min(cap)); } }";
    let renamed = "fn g(vals: &[u64], limit: u64) { let mut total = 0; for &v in vals { total = total.wrapping_add(v.min(limit)); } }";
    let min = HealthLimits::DEFAULT.min_dup_tokens;
    let a = fingerprint_file(1, src, min, alloc);
    let b = fingerprint_file(2, renamed, min, alloc);
    assert_eq!((a.len(), b.len()), (1, 1));
    assert_eq!(a[0].exact_hash, b[0].exact_hash);
    let pairs = find_duplicates(&[b[0], a[0]], alloc);
    assert_eq!(pairs.len(), 1);
    assert_eq!((pairs[0].kind, pairs[0].first_file, pairs[0].second_file), (CloneKind::ExactClone, 1, 2));
}

#[test]
fn scanners_handle_truncated_tokens_and_bodies() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for src in ["", ".", "::", "fn", "fn f(", "fn f();", "fn f() { x.", "fn f() { x::", "fn f() { fn"] {
            assert!(fingerprint_file(0, src, 0, alloc).is_empty());
            let findings = analyze_health(src, HealthLimits::DEFAULT);
            assert!(findings.is_empty());
            findings.free();
        }
        for src in ["fn f() {}", "fn f() { x. }", "fn f() { x:: }", "fn f() { x! }", "fn f() { fn }"] {
            assert_eq!(fingerprint_file(0, src, 0, alloc).len(), 1);
        }
    }
}

#[test]
fn exact_clones_bill_later_files_after_binding_renames() {
    let alloc = blaze_own::testing::heap().alloc();
    // The caller maps file IDs to crates. Files 1 and 2 share a crate, file 3 belongs to another.
    let first = fingerprint_file(1, "fn r#type(a: u32, b: u32) { let v = a.wrapping_mul(31).wrapping_add(b); use_it(v); }", 1, alloc);
    let same = fingerprint_file(2, "fn g(x: u32, y: u32) { let sum = x.wrapping_mul(31).wrapping_add(y); use_it(sum); }", 1, alloc);
    let other = fingerprint_file(3, "fn h(m: u32, n: u32) { let z = m.wrapping_mul(31).wrapping_add(n); use_it(z); }", 1, alloc);
    let pairs = find_duplicates(&[other[0], same[0], first[0]], alloc);
    assert_eq!(pairs.len(), 2);
    for (pair, later) in pairs.iter().zip([same[0], other[0]]) {
        assert_eq!((pair.kind, pair.similarity_pct), (CloneKind::ExactClone, 100));
        assert_eq!((pair.first_file, pair.first_range), (1, first[0].range));
        assert_eq!((pair.second_file, pair.second_range), (later.file_id, later.range));
    }
}

#[test]
fn fingerprints_distinguish_values_names_and_operand_order() {
    let alloc = blaze_own::testing::heap().alloc();
    // Keep each body short enough that every 5-gram fits in the sample.
    for (left, right) in [
        ("31", "32"),
        ("\"cat\"", "\"dog\""),
        ("'a'", "'b'"),
        ("b'a'", "b'b'"),
        ("b\"cat\"", "b\"dog\""),
        ("a.wrapping_mul(31)", "a.wrapping_sub(31)"),
        ("a.left", "a.right"),
        ("read(a)", "write(a)"),
        ("foo::bar(a)", "baz::bar(a)"),
        ("foo::bar(a)", "foo::qux(a)"),
        ("foo!(a)", "bar!(a)"),
        ("LIMIT", "OFFSET"),
        ("a - b", "b - a"),
    ] {
        let src = fixture_text(format_args!(
            "fn f(a: i32, b: i32) {{ let _ = {left}; }} fn g(a: i32, b: i32) {{ let _ = {right}; }}"
        ));
        let fps = fingerprint_file(0, &src, 1, alloc);
        assert_eq!(fps.len(), 2);
        assert_ne!(fps[0].exact_hash, fps[1].exact_hash, "{left} vs {right}");
        assert_ne!(fps[0].minhash, fps[1].minhash, "{left} vs {right}");
        assert!(find_duplicates(&fps, alloc).is_empty(), "{left} vs {right}");
    }

    let src = "fn sub(a: i32, b: i32) { a - b } fn diff(x: i32, y: i32) { x - y }";
    let fps = fingerprint_file(0, src, 1, alloc);
    let pairs = find_duplicates(&[fps[1], fps[0]], alloc);
    assert_eq!(pairs.len(), 1);
    assert_eq!(pairs[0].kind, CloneKind::ExactClone);
    assert_eq!((pairs[0].first_range, pairs[0].second_range), (fps[0].range, fps[1].range));
}

#[test]
fn bound_names_keep_their_spelling_outside_value_positions() {
    let alloc = blaze_own::testing::heap().alloc();
    // Swap the parameter names so accidental normalization gives both spellings the same ID.
    for (left, right) in [
        ("a.a", "b.b"),
        ("a.a()", "b.b()"),
        ("a(a)", "b(b)"),
        ("a::item", "b::item"),
        ("path::a", "path::b"),
        ("a!()", "b!()"),
    ] {
        let src = fixture_text(format_args!(
            "fn f(a: T, b: T) {{ let _ = {left}; }} fn g(b: T, a: T) {{ let _ = {right}; }}"
        ));
        let fps = fingerprint_file(0, &src, 1, alloc);
        assert_ne!(fps[0].exact_hash, fps[1].exact_hash, "{left} vs {right}");
        assert_ne!(fps[0].minhash, fps[1].minhash, "{left} vs {right}");
    }
}

#[test]
fn shadowing_initializer_uses_the_parameter_after_nested_types() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = concat!(
        "fn f<T>(p: Pair<T, T>, cb: fn(T, T) -> T, a: usize) { let a = [a; 2][a]; consume(p, cb, a); }",
        "fn g<T>(q: Pair<T, T>, op: fn(T, T) -> T, x: usize) { let y = [x; 2][x]; consume(q, op, y); }",
    );
    let fps = fingerprint_file(0, src, 1, alloc);
    assert_eq!(fps.len(), 2);
    assert_eq!(fps[0].exact_hash, fps[1].exact_hash);
    assert_eq!(fps[0].minhash, fps[1].minhash);
}

#[test]
fn near_clone_recall_when_the_first_window_changes_the_minimum() {
    let alloc = blaze_own::testing::heap().alloc();
    // Twelve tokens give exactly eight windows. Only the first contains the edited literal.
    let left = fingerprint_file(1, "fn f() { 9 + 2 + 3 + 4 + 5 + 6; }", 12, alloc);
    let right = fingerprint_file(2, "fn g() { 1 + 2 + 3 + 4 + 5 + 6; }", 12, alloc);
    assert_eq!((left.len(), right.len()), (1, 1));
    let (a, b) = (left[0], right[0]);
    assert_eq!((a.token_count, b.token_count), (12, 12));
    assert_eq!((a.shingle_count, b.shingle_count), (8, 8));
    assert_ne!(a.exact_hash, b.exact_hash);
    assert_ne!(a.minhash[0], b.minhash[0]);
    assert_eq!(a.minhash[1], b.minhash[0]);
    assert_eq!(a.minhash.iter().filter(|h| b.minhash.contains(*h)).count(), 7);
    let pairs = find_duplicates(&[b, a], alloc);
    assert_eq!(pairs.len(), 1);
    assert_eq!((pairs[0].kind, pairs[0].similarity_pct), (CloneKind::NearClone, 87));
    assert_eq!((pairs[0].first_file, pairs[0].second_file), (1, 2));
}

#[test]
fn near_clones_use_both_minima_and_emit_each_pair_once() {
    let alloc = blaze_own::testing::heap().alloc();
    let first = FnFingerprint {
        file_id: 1,
        range: Span::new(20, 120),
        name_span: Span::new(23, 24),
        token_count: 40,
        exact_hash: [1; 16],
        minhash: [1, 2, 3, 4, 5, 6, 7, 8],
        shingle_count: 8,
    };
    for minhash in [
        [2, 3, 4, 5, 6, 7, 8, 9], // Only the second minimum of the first file is indexed by both.
        [1, 2, 3, 4, 5, 6, 7, 9], // Both index entries match.
    ] {
        let too_short = FnFingerprint { file_id: 2, exact_hash: [2; 16], minhash, token_count: 31, ..first };
        assert!(find_duplicates(&[first, too_short], alloc).is_empty());
        for token_count in [32, 36, 40] {
            let later = FnFingerprint { file_id: 2, exact_hash: [2; 16], minhash, token_count, ..first };
            let pairs = find_duplicates(&[later, first], alloc);
            assert_eq!(pairs.len(), 1);
            assert_eq!((pairs[0].kind, pairs[0].similarity_pct), (CloneKind::NearClone, 87));
            assert_eq!((pairs[0].first_file, pairs[0].second_file), (1, 2));
            assert_eq!(pairs[0].wasted_tokens, token_count);
            assert_eq!(&pairs[..], &find_duplicates(&[first, later], alloc)[..]);
        }
    }
    let six = FnFingerprint { file_id: 2, exact_hash: [2; 16], minhash: [1, 2, 3, 4, 5, 6, 9, 10], ..first };
    assert!(find_duplicates(&[first, six], alloc).is_empty());

    // Force a tie on file, start and token count so only the range end decides billing.
    let longer = FnFingerprint { range: Span::new(20, 121), exact_hash: [3; 16], ..first };
    let pairs = find_duplicates(&[longer, first], alloc);
    assert_eq!(pairs.len(), 1);
    assert_eq!((pairs[0].first_range, pairs[0].second_range), (first.range, longer.range));
}

#[test]
fn health_distinguishes_closures_pointers_and_logical_or() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let src = concat!(
            "const CALLBACK: fn() = || { if ready() { work(); } };",
            "fn closures() { let f = || 1; run(|| 2, || 3); let a = [|| 4]; let g = { || 5 }; let r = &&a; }",
            "tokens!({ true } else { false });",
            "fn r#match(a: bool, b: bool) -> bool { a || b && a }",
        );
        let health = analyze_health(src, HealthLimits { max_branches: 1, ..HealthLimits::DEFAULT });
        assert_eq!(health.len(), 1);
        assert_eq!(health[0].kind, HealthKind::HighComplexity);
        assert_eq!(health[0].range.of(src), "fn r#match");
        assert_eq!(health[0].metric, 2);
        health.free();
    }
}

#[test]
fn double_indirection_arc() {
    let rule = Rule::DoubleIndirectionArc;
    let only = RuleSet::only(&[rule]);

    assert_eq!(rule.name(), "double-indirection-arc");
    assert_eq!(Rule::from_name("double-indirection-arc"), Some(rule));
    assert_eq!(rule.lint(), Some("double_indirection_arc"));
    assert_eq!(Rule::from_lint("double_indirection_arc"), Some(rule));
    assert_eq!(Template::DoubleIndirectionArc.rule(), rule);
    assert!(crate::pgo::is_perf_rule(rule));

    let marks = RootMarks::read("#![deny(blaze::double_indirection_arc)]\n");
    assert!(marks.denies(rule));
    assert!(marks.rules(Step::Rust.rules()).runs(rule));
    assert_ne!(marks.key(), RootMarks::read("#![blaze::driver]\n").key());

    // Positive detections: bare, path-qualified, allocator-parameterized, nested types.
    assert_eq!(
        found(&only, "struct S { data: Arc<Vec<u8>> }", FILE),
        [("double-indirection-arc", "Arc<Vec<u8>>")]
    );
    assert_eq!(
        found(&only, "struct S { name: Arc<String> }", FILE),
        [("double-indirection-arc", "Arc<String>")]
    );
    assert_eq!(
        found(&only, "type T = Arc<Vec<Held>, Global>;", FILE),
        [("double-indirection-arc", "Arc<Vec<Held>, Global>")]
    );
    assert_eq!(
        found(&only, "type T = Arc<Vec<(String, Vec<u8>), Global>, Global>;", FILE),
        [("double-indirection-arc", "Arc<Vec<(String, Vec<u8>), Global>, Global>")]
    );
    assert_eq!(
        found(&only, "fn f(x: &std::sync::Arc<std::vec::Vec<u32>>) -> alloc::sync::Arc<alloc::string::String> { todo!() }", FILE),
        [
            ("double-indirection-arc", "Arc<std::vec::Vec<u32>>"),
            ("double-indirection-arc", "Arc<alloc::string::String>"),
        ]
    );
    assert_eq!(
        found(&only, "fn f() -> Option<Arc<String, A>> { None }", FILE),
        [("double-indirection-arc", "Arc<String, A>")]
    );
    assert_eq!(
        found(&only, "fn f(v: Arc<blaze_own::String<A>, A>) {}", FILE),
        [("double-indirection-arc", "Arc<blaze_own::String<A>, A>")]
    );
    assert_eq!(
        found(&only, "fn f(v: Arc<Vec<fn() -> u8>>) {}", FILE),
        [("double-indirection-arc", "Arc<Vec<fn() -> u8>>")]
    );
    assert_eq!(
        found(&only, "fn f(v: Arc<Vec<[u8; 4]>>) {}", FILE),
        [("double-indirection-arc", "Arc<Vec<[u8; 4]>>")]
    );

    // Messages advise ThinArc for Arc<Vec<...>> and ThinStr for Arc<String>.
    let alloc = blaze_own::testing::heap().alloc();
    let msg_src = "struct S { a: Arc<Vec<u8>>, b: Arc<String> }";
    let mut out = Findings::new_in(alloc);
    assert!(lint(&only, &Unit { text: msg_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    let mut said = Rows::new();
    for f in out.list.iter() {
        let mut line = FixedString::<2048>::new();
        show_message(&only, msg_src, &out, f, &mut line);
        said.push(line);
    }
    assert_eq!(said.len(), 2);
    assert!(said[0].contains("bstd::cap::ThinArcSlice") && said[0].contains("thin pointer"), "{said:?}");
    assert!(said[1].contains("bstd::cap::ThinStr") && said[1].contains("thin pointer"), "{said:?}");

    // Negative clean controls.
    none(rule, &[
        "struct S { data: Arc<[u8]>, name: Arc<str> }",
        "struct S { data: bstd::cap::ThinArcSlice<u8>, name: bstd::cap::ThinStr }",
        "struct S { inner: Arc<Mutex<Vec<u8>>>, lock: Arc<RwLock<String>> }",
        "struct S { item: Arc<MyStruct>, list: Arc<MyVec<u8>> }",
        "struct Arc<T>(T);",
        "use std::sync::Arc;",
        "fn f() { let a = Arc::new(vec![1]); let b = Arc::new(String::new()); }",
        "fn f(it: Arc<String::IntoIter>) {}",
        "fn f() { let s = \"Arc<Vec<u8>> Arc<String>\"; }",
        "fn f() {\n    // Arc<Vec<u8>> Arc<String>\n}",
        "#[test]\nfn t() { let x: Arc<Vec<u8>> = g(); }",
        "#[cfg(test)]\nmod t {\n    type X = Arc<String>;\n}",
    ]);
}

#[test]
fn raw_sandbox_exec() {
    let rule = Rule::RawSandboxExec;
    let only = RuleSet::only(&[rule]);

    assert_eq!(rule.name(), "raw-sandbox-exec");
    assert_eq!(Rule::from_name("raw-sandbox-exec"), Some(rule));
    assert_eq!(rule.lint(), Some("raw_sandbox_exec"));
    assert_eq!(Rule::from_lint("raw_sandbox_exec"), Some(rule));
    assert_eq!(Template::RawSandboxExec.rule(), rule);
    assert!(!crate::pgo::is_perf_rule(rule));

    let marks = RootMarks::read("#![deny(blaze::raw_sandbox_exec)]\n");
    assert!(marks.denies(rule));
    assert!(marks.rules(Step::Rust.rules()).runs(rule));
    assert_ne!(marks.key(), RootMarks::read("#![blaze::trust(unsafe, reason = \"x\")]\n").key());

    // Positive detections outside bstd::procs::hermetic.
    assert_eq!(
        found(&only, "fn f() { Command::new(\"sandbox-exec\"); }", FILE),
        [("raw-sandbox-exec", "\"sandbox-exec\"")]
    );
    assert_eq!(
        found(&only, "fn f() { Command::new(\"/usr/bin/sandbox-exec\"); }", FILE),
        [("raw-sandbox-exec", "\"/usr/bin/sandbox-exec\"")]
    );
    assert_eq!(
        found(&only, "const SANDBOX_EXEC: &str = \"/usr/bin/sandbox-exec\";", FILE),
        [("raw-sandbox-exec", "\"/usr/bin/sandbox-exec\"")]
    );
    assert_eq!(
        kinds(rule, "fn f() { let _ = r#\"/usr/bin/sandbox-exec\"#; let _ = b\"sandbox-exec\"; let _ = c\"/usr/bin/sandbox-exec\"; }"),
        ["raw-sandbox-exec", "raw-sandbox-exec", "raw-sandbox-exec"]
    );

    // Message advises bstd::procs::hermetic::Hermetic and Plan.
    let alloc = blaze_own::testing::heap().alloc();
    let msg_src = "fn f() { Command::new(\"/usr/bin/sandbox-exec\"); }";
    let mut out = Findings::new_in(alloc);
    assert!(lint(&only, &Unit { text: msg_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    let mut line = FixedString::<2048>::new();
    show_message(&only, msg_src, &out, &out.list[0], &mut line);
    assert!(
        line.as_str().contains("bstd::procs::hermetic::Hermetic") && line.as_str().contains("Plan"),
        "{}",
        line.as_str()
    );

    // Inside bstd::procs::hermetic: allowed, and child items inherit the scope.
    let hermetic = FILE.in_hermetic();
    assert_ne!(hermetic.key(), FILE.key());
    assert!(found(&only, "const SANDBOX_EXEC: &str = \"/usr/bin/sandbox-exec\";", hermetic).is_empty());
    assert!(found(&only, "fn f() { Command::new(\"sandbox-exec\"); }", hermetic).is_empty());

    let mod_text = "mod m {\n    fn g() {}\n}";
    let Some(start) = mod_text.find("fn g").map(crate::low_u32) else { panic!("missing fixture item") };
    let holes = [Span::new(start, start + crate::low_u32("fn g() {}".len()))];
    out.clear();
    let Ok(linted) = lint(&only, &Unit { text: mod_text, holes: &holes, scope: hermetic }, alloc, &mut out) else { panic!("lint failed") };
    assert_eq!(linted.children.len(), 1);
    assert!(linted.children[0].in_hermetic);

    // Path helper recognizes bstd::procs::hermetic and rejects other paths.
    assert!(is_hermetic_path("crates/blaze-std/src/procs/hermetic.rs"));
    assert!(is_hermetic_path("crates/blaze-std/src/procs/hermetic/seatbelt.rs"));
    assert!(is_hermetic_path("crates/bstd/src/procs/hermetic/native.rs"));
    assert!(!is_hermetic_path("crates/blaze-std/src/procs/hermetic_extra.rs"));
    assert!(!is_hermetic_path("crates/blaze-cli/src/test_drive.rs"));
    assert!(!is_hermetic_path("crates/other/src/procs/hermetic/seatbelt.rs"));

    // Negative clean controls outside hermetic.
    none(rule, &[
        "fn f() { bstd::procs::hermetic::Hermetic::run(plan); }",
        "fn f() { Command::new(\"/usr/bin/env\"); }",
        "fn f() { let msg = \"failed to run sandbox-exec\"; }",
        "fn f() { let bin = \"sandbox-exec-helper\"; }",
        "fn f() {\n    // /usr/bin/sandbox-exec\n    /* sandbox-exec */\n}",
        "#[test]\nfn t() { Command::new(\"/usr/bin/sandbox-exec\"); }",
        "#[cfg(test)]\nmod t {\n    const S: &str = \"sandbox-exec\";\n}",
    ]);
}

#[test]
fn mut_ref_deprecated_with_autofix() {
    let rule = Rule::MutRef;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("mut-ref"), Some(rule));
    assert_eq!(Rule::from_lint("mut_ref"), Some(rule));
    assert_eq!(Template::MutRef.rule(), rule);
    assert_eq!(Template::RefMut.rule(), rule);
    assert!(Step::Edition.rules().runs(rule), "Step::Edition runs mut-ref deprecation");
    assert!(!Step::Rust.rules().runs(rule));

    // RootMarks turns on mut-ref via `#![blaze::uniq]` or `#![deny(blaze::mut_ref)]`.
    let uniq_marks = RootMarks::read("#![blaze::uniq]\nfn f() {}");
    assert!(uniq_marks.uniq);
    assert!(uniq_marks.rules(Step::Rust.rules()).runs(rule));
    assert_ne!(uniq_marks.key(), RootMarks::NONE.key());

    let deny_marks = RootMarks::read("#![deny(blaze::mut_ref)]\nfn f() {}");
    assert!(deny_marks.denies(rule));
    assert!(deny_marks.rules(Step::Rust.rules()).runs(rule));
    assert_eq!(deny_marks.levels(Step::Rust.levels()).of(rule), Level::Error);

    // Detection across `&mut`, `&'a mut`, `&&mut`, and `ref mut`.
    let src = "fn obj_row<'a>(&'a mut self, ui: &mut UiWorld, x: &&mut i32) { let mut n = 0; let r = &mut n; let ref mut y = n; let &mut z = r; }";
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    let matched = Rows::from_iter(out.list.iter().map(|f| (f.template.kind(), f.range.of(src))));
    assert_eq!(
        matched,
        [
            ("mut-ref", "&'a mut"),
            ("mut-ref", "&mut"),
            ("mut-ref", "&mut"),
            ("mut-ref", "&mut"),
            ("ref-mut", "ref mut"),
            ("mut-ref", "&mut"),
        ]
    );

    // Mechanical auto-fix converts every `&mut` / `ref mut` to `&uniq` / `ref uniq`,
    // leaving `let mut n = 0;` untouched.
    let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(
        fixed.as_str(),
        "fn obj_row<'a>(&'a uniq self, ui: &uniq UiWorld, x: &&uniq i32) { let mut n = 0; let r = &uniq n; let ref uniq y = n; let &uniq z = r; }"
    );

    // Re-linting the fixed output produces zero findings!
    out.clear();
    assert!(lint(&only, &Unit { text: fixed.as_str(), holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    with alloc = alloc { fixed.free(); }
    assert!(out.list.is_empty(), "fixed code must have zero mut-ref findings");

    // Deprecation message mentions `&uniq`.
    out.clear();
    let msg_src = "fn f(x: &mut i32) {}";
    assert!(lint(&only, &Unit { text: msg_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    let mut msg = FixedString::<2048>::new();
    show_message(&only, msg_src, &out, &out.list[0], &mut msg);
    assert!(msg.as_str().contains("deprecated") && msg.as_str().contains("&uniq"), "{}", msg.as_str());

    // Negative controls: `let mut`, `*mut`, `&raw mut`, `mut` bindings, raw idents, strings, comments.
    none(rule, &[
        "fn f(mut x: i32) { let mut y = x; y += 1; }",
        "fn f(p: *mut u8) -> *mut u8 { p }",
        "fn f(mut x: i32) { let _ = &raw mut x; }",
        "fn f(ui: &uniq UiWorld) { let ref uniq y = *ui; }",
        "fn f() { let s = \"&mut ref mut\"; /* &mut */ // ref mut\n }",
        "fn f(r#mut: i32) { let _ = &r#mut; }",
    ]);
}

#[test]
fn clone_handle_autofixes_only_capability_handles() {
    let alloc = blaze_own::testing::heap().alloc();
    let only = RuleSet::only(&[Rule::Clones]);
    let src = "use blaze_own::cap::{Arc, Rc};\nfn f(a: &Arc<u8>, r: &Rc<u8>) using alloc: Alloc<'_> {\n    let a2 = a.clone();\n    let r2 = r.clone();\n    let r3 = Rc::new(1);\n    let r4 = r3.clone();\n}\n";
    let mut out = Findings::new_in(alloc);
    assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 3);
    let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(
        fixed.as_str(),
        "use blaze_own::cap::{Arc, Rc};\nfn f(a: &Arc<u8>, r: &Rc<u8>) using alloc: Alloc<'_> {\n    let a2 = a.share();\n    let r2 = r.share();\n    let r3 = Rc::new(1);\n    let r4 = r3.share();\n}\n"
    );
    for source in [
        "fn f(a: &std::sync::Arc<u8>) { a.clone(); }",
        "fn f(r: &blaze_own::Rc<u8, A>) { r.clone(); }",
        "use bstd::boxed::Rc; fn f(r: &Rc<u8, A>) { r.clone(); }",
    ] {
        assert_eq!(fixed_rules(&only, source).as_str(), source);
    }
    // Re-linting the fixed code produces zero CloneHandle findings!
    out.clear();
    assert!(lint(&only, &Unit { text: fixed.as_str(), holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    with alloc = alloc { fixed.free(); }
    assert!(out.list.is_empty(), "fixed code must have zero clone findings");
}

#[test]
fn magic_slice_len_detects_and_autofixes() {
    let rule = Rule::MagicSliceLen;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("magic-slice-len"), Some(rule));
    assert_eq!(Rule::from_lint("magic_slice_len"), Some(rule));
    assert_eq!(Template::MagicSlicePrefix.rule(), rule);
    assert_eq!(Template::MagicSlicePrefixMismatch.rule(), rule);
    assert_eq!(Template::MagicSliceAdvance.rule(), rule);
    assert_eq!(Template::MagicSliceBytes.rule(), rule);
    assert_eq!(Template::MagicSliceRange.rule(), rule);
    assert!(Step::Edition.rules().runs(rule), "Step::Edition runs magic-slice-len");
    assert!(!Step::Rust.rules().runs(rule));

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);

    // 1. Auto-fixable prefix comparisons (`0..3`, `..4`, `&x[..7] == b".."`, `.get(..4).is_some_and`).
    let autofix_src = "fn f(bytes: &[u8], sect: &[u8]) -> bool { bytes.get(0..3) == Some(&[0xEF, 0xBB, 0xBF]) && bytes.get(..4) == Some(b\"RIFF\") && &sect[..7] == b\"__text\\0\" && bytes.get(..4).is_some_and(|m| m == b\"WEBP\") }";
    assert!(lint(&only, &Unit { text: autofix_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 4, "expected 4 prefix findings");
    assert!(out.list.iter().all(|f| f.template == Template::MagicSlicePrefix));
    let mut msg = FixedString::<2048>::new();
    show_message(&only, autofix_src, &out, &out.list[0], &mut msg);
    assert!(msg.as_str().contains("strip_prefix(&[0xEF, 0xBB, 0xBF])"), "{}", msg.as_str());
    let Ok(fixed) = apply_all(autofix_src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(
        fixed.as_str(),
        "fn f(bytes: &[u8], sect: &[u8]) -> bool { bytes.starts_with(&[0xEF, 0xBB, 0xBF]) && bytes.starts_with(b\"RIFF\") && sect.starts_with(b\"__text\\0\") && bytes.starts_with(b\"WEBP\") }"
    );
    // Re-linting fixed output produces zero findings!
    out.clear();
    assert!(lint(&only, &Unit { text: fixed.as_str(), holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    with alloc = alloc { fixed.free(); }
    assert!(out.list.is_empty(), "fixed code must have zero magic-slice-len findings");

    // 2. Cursor prefix (`at..at + 2 == Some(b"//")`), `&sect[..7] == b"__text\0"`, and `.is_some_and`.
    let cursor_src = r#"fn f(bytes: &[u8], at: usize, entry: &[u8]) -> bool {
        if bytes.get(at..at + 2) == Some(b"//") { return true; }
        if &bytes[..7] == b"__text\0" { return true; }
        entry.get(..8).is_some_and(|m| m == MAGIC)
    }"#;
    out.clear();
    assert!(lint(&only, &Unit { text: cursor_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 3, "expected 3 prefix findings");
    assert!(out.list.iter().all(|f| f.template == Template::MagicSlicePrefix));

    // 3. Bug detector: hardcoded length mismatches literal length (`0..4` vs `b"//"`).
    let mismatch_src = "fn f(bytes: &[u8]) -> bool { bytes.get(0..4) == Some(b\"//\") }";
    out.clear();
    assert!(lint(&only, &Unit { text: mismatch_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    assert_eq!(out.list[0].template, Template::MagicSlicePrefixMismatch);
    assert!(out.list[0].fixes.is_empty(), "mismatched length bug must not silently autofix");

    // 4. `starts_with` followed by hardcoded `[N..]` or `+= N` advance.
    let adv_src = r#"fn f(s: &str, mut at: usize) -> &str {
        if s.starts_with("0x") { return &s[2..]; }
        if s.starts_with("//") { at += 2; }
        let _ = at;
        s
    }"#;
    out.clear();
    assert!(lint(&only, &Unit { text: adv_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 2);
    assert!(out.list.iter().all(|f| f.template == Template::MagicSliceAdvance));

    // 5. Standalone byte-width `.get(at..at + 4)?.try_into()` vs general `.get(0..3)`.
    let standalone_src = r#"fn f(bytes: &[u8], at: usize) -> Option<&[u8]> {
        let _w: [u8; 4] = bytes.get(at..at + 4)?.try_into().ok()?;
        bytes.get(0..3)
    }"#;
    out.clear();
    assert!(lint(&only, &Unit { text: standalone_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 2);
    assert_eq!(out.list[0].template, Template::MagicSliceBytes);
    assert_eq!(out.list[1].template, Template::MagicSliceRange);

    // 6. Negative controls: clean derived code & tests must produce zero findings.
    none(rule, &[
        "fn f(text: &str) -> Option<&str> { text.strip_prefix(\"//\") }",
        "fn f(bytes: &[u8]) -> bool { bytes.starts_with(&[0xEF, 0xBB, 0xBF]) }",
        "fn f(bytes: &[u8]) -> Option<&[u8]> { bytes.get(..MAGIC.len()) }",
        "fn f(bytes: &[u8], at: usize) -> Option<&[u8]> { bytes.get(at..at + HEADER_LEN) }",
        "fn f(bytes: &[u8], at: usize) -> Option<&[u8]> { bytes.get(at..at + size_of::<u32>()) }",
        "fn f(bytes: &[u8], start: usize, end: usize) -> Option<&[u8]> { bytes.get(start..end) }",
        "fn f(bytes: &[u8]) -> Option<&u8> { bytes.get(0) }",
        "#[test]\nfn t() { let b = b\"abc\"; assert!(b.get(0..3) == Some(b\"abc\")); }",
    ]);
}

#[test]
fn bool_as_int_detects_and_autofixes() {
    let rule = Rule::BoolAsInt;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("bool-as-int"), Some(rule));
    assert_eq!(Rule::from_lint("bool_as_int"), Some(rule));
    assert_eq!(Template::BoolAsInt.rule(), rule);

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let src = "fn f(a: u32, b: u32, opt: Option<u8>) -> usize { (a == b) as usize + opt.is_some() as usize + (a < b) as usize + true as usize }";
    assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 4);
    let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(
        fixed.as_str(),
        "fn f(a: u32, b: u32, opt: Option<u8>) -> usize { usize::from(a == b) + usize::from(opt.is_some()) + usize::from(a < b) + usize::from(true) }"
    );
    out.clear();
    assert!(lint(&only, &Unit { text: fixed.as_str(), holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    with alloc = alloc { fixed.free(); }
    assert!(out.list.is_empty());

    none(rule, &[
        "fn f(x: u32) -> u64 { x as u64 }",
        "fn f(x: usize) -> u32 { (x + 1) as u32 }",
        "fn f(x: u32) -> usize { (x << 2) as usize }",
        "fn f(mask: u32) -> u64 { (!mask) as u64 }",
        "fn f() -> u32 { (size_of::<u64>() / size_of::<u32>()) as u32 }",
        "const fn f(a: u32, b: u32) -> u32 { (a == b) as u32 }",
        "fn f(b: bool) -> usize { usize::from(b) }",
    ]);
}

#[test]
fn manual_slice_idioms_detects_and_autofixes() {
    let rule = Rule::ManualSliceIdioms;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("manual-slice-idioms"), Some(rule));
    assert_eq!(Rule::from_lint("manual_slice_idioms"), Some(rule));

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);

    // 1. `.len() == 0` / `.len() > 0` / `.len() != 0` / `.len() >= 1` -> `is_empty()` / `!is_empty()`.
    let len_src = "fn f(xs: &[u8], ys: &[u8]) -> bool { xs.len() == 0 && ys.len() > 0 && xs.len() != 0 && ys.len() >= 1 }";
    assert!(lint(&only, &Unit { text: len_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 4);
    assert!(out.list.iter().all(|f| f.template == Template::LenZeroCheck));
    let Ok(fixed) = apply_all(len_src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(
        fixed.as_str(),
        "fn f(xs: &[u8], ys: &[u8]) -> bool { xs.is_empty() && !ys.is_empty() && !xs.is_empty() && !ys.is_empty() }"
    );
    out.clear();
    assert!(lint(&only, &Unit { text: fixed.as_str(), holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    with alloc = alloc { fixed.free(); }
    assert!(out.list.is_empty());

    // 2. Index loop `for i in 0..xs.len() { let _ = xs[i]; }`.
    let loop_src = "fn f(xs: &[u8]) -> u8 { let mut s = 0; for i in 0..xs.len() { s += xs[i]; } s }";
    out.clear();
    assert!(lint(&only, &Unit { text: loop_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    assert_eq!(out.list[0].template, Template::IndexLoop);

    // 3. `.find('\n')` followed by `[..pos]` / `[pos + 1..]`.
    let find_src = "fn f(s: &str) -> (&str, &str) { if let Some(pos) = s.find(':') { (&s[..pos], &s[pos + 1..]) } else { (s, \"\") } }";
    out.clear();
    assert!(lint(&only, &Unit { text: find_src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    assert_eq!(out.list[0].template, Template::ManualFindSplit);

    none(rule, &[
        "fn f(xs: &[u8], ys: &[u8]) -> bool { xs.is_empty() || xs.len() == 2 || xs.len() >= 1 << 20 || xs.len() + ys.len() >= 1 }",
        "impl S { pub fn is_empty(&self) -> bool { self.len() == 0 } }",
        "fn f(xs: &[u8]) -> u8 { let mut s = 0; for &x in xs { s += x; } s }",
        "fn f(s: &str) -> Option<(&str, &str)> { s.split_once(':') }",
    ]);
}

#[test]
fn test_ambient_leak_catches_test_global_alloc_and_extern_std() {
    let rule = Rule::TestAmbientLeak;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("test-ambient-leak"), Some(rule));
    assert_eq!(Rule::from_lint("test_ambient_leak"), Some(rule));

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let src = "#[cfg(test)]\nextern crate std;\n#[test]\nfn t() { let _a = Alloc::global(); }\n";
    assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 2);
    assert_eq!(out.list[0].template, Template::TestExternStd);
    assert_eq!(out.list[1].template, Template::TestGlobalAlloc);

    // Outside tests, `test-ambient-leak` stays silent (other rules cover production code).
    none(rule, &[
        "extern crate std;\nfn prod() { let _a = Alloc::global(); }",
        "#[test]\nfn clean() { let heap = blaze_own::testing::heap(); let _a = heap.alloc(); }",
    ]);
}

#[test]
fn mut_for_uniq_borrow_autofixes_non_rebound_let_mut_and_keeps_rebindings() {
    let rule = Rule::MutForUniqBorrow;
    let only = RuleSet::only(&[rule]);
    assert_eq!(Rule::from_name("mut-for-uniq-borrow"), Some(rule));
    assert_eq!(Rule::from_lint("mut_for_uniq_borrow"), Some(rule));

    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let src = "fn demo() -> i32 { let mut n = 41; bump(&uniq n); n }";
    assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    assert_eq!(out.list[0].template, Template::MutForUniqBorrow);
    let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
    assert_eq!(fixed.as_str(), "fn demo() -> i32 { let n = 41; bump(&uniq n); n }");
    with alloc = alloc { fixed.free(); }

    // Actual local rebinding (`n = ..`, `n += ..`) keeps `let mut`.
    none(rule, &[
        "fn rebound() -> i32 { let mut n = 0; bump(&uniq n); n = 5; n }",
        "fn compound() -> i32 { let mut n = 0; bump(&uniq n); n += 1; n }",
        "fn no_borrow() -> i32 { let mut n = 0; n }",
    ]);
}

#[test]
fn io_ref_denies_general_io_bundle() {
    let rule = Rule::IoRef;
    let only = RuleSet::only(&[rule]);
    assert_eq!(rule.name(), "io-ref");
    assert_eq!(Rule::from_name("io-ref"), Some(rule));
    assert_eq!(rule.lint(), Some("io_ref"));
    assert_eq!(Rule::from_lint("io_ref"), Some(rule));
    assert_eq!(Template::IoRef.rule(), rule);

    assert_eq!(found(&only, "fn f(io: &Io) {}", FILE), [("io-ref", "&Io")]);
    assert_eq!(found(&only, "struct S<'a> { io: &'a Io }", FILE), [("io-ref", "&'a Io")]);
    assert_eq!(found(&only, "fn f(io: &mut Io) {}", FILE), [("io-ref", "&mut Io")]);
    assert_eq!(found(&only, "fn f(io: &bstd::io::Io) {}", FILE), [("io-ref", "&bstd::io::Io")]);
    assert_eq!(found(&only, "fn f(io: &bstd::Io) {}", FILE), [("io-ref", "&bstd::Io")]);

    // Local private `struct Io` exempts unqualified `&Io`, but still flags `&bstd::io::Io`.
    assert!(found(&only, "struct Io;\nfn f(io: &Io) {}", FILE).is_empty());
    assert_eq!(
        found(&only, "struct Io;\nfn f(io: &bstd::io::Io) {}", FILE),
        [("io-ref", "&bstd::io::Io")]
    );

    // Narrow capabilities, owned `Io`, and tests are clean.
    none(rule, &[
        "fn f(out: &Out, fs: &Fs) {}",
        "fn main(io: Io) { drop(io); }",
        "fn f() { let _ = mask & Io; }",
        "#[test]\nfn t(io: &Io) {}",
        "#[cfg(test)]\nmod t { fn f(io: &Io) {} }",
    ]);
}

#[test]
fn unused_import_minimizes_and_autofixes() {
    let rule = Rule::UnusedImport;
    let only = RuleSet::only(&[rule]);
    let alloc = blaze_own::testing::heap().alloc();

    let fix = |src: &str| {
        let mut out = Findings::new_in(alloc);
        let Ok(_) = crate::lint_file_imports(src, FILE, alloc, &mut out) else { panic!("lint fixture failed") };
        let Ok(_) = lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out) else { panic!("lint fixture failed") };
        let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
        copy_fixed_text(fixed, alloc)
    };

    // Collapse braced import down to minimal single import (`{Io, Missing}` -> `Missing`).
    assert_eq!(
        fix("use bstd::io::{Io, Missing};\nfn f() -> Missing { todo!() }\n").as_str(),
        "use bstd::io::Missing;\nfn f() -> Missing { todo!() }\n"
    );

    // Collapse `{self, Io}` down to bare module import `use bstd::io;`.
    assert_eq!(
        fix("use bstd::io::{self, Io};\nfn f() { io::init(); }\n").as_str(),
        "use bstd::io;\nfn f() { io::init(); }\n"
    );

    // Prune middle entry from 3-item braced group.
    assert_eq!(
        fix("use bstd::io::{Fs, Io, Out};\nfn f(fs: &Fs, out: &Out) {}\n").as_str(),
        "use bstd::io::{Fs, Out};\nfn f(fs: &Fs, out: &Out) {}\n"
    );

    // Remove redundant braces on single-item braced import.
    assert_eq!(
        fix("use bstd::io::{Missing};\nfn f() -> Missing { todo!() }\n").as_str(),
        "use bstd::io::Missing;\nfn f() -> Missing { todo!() }\n"
    );

    // Delete completely unused single or braced `use` lines cleanly.
    assert_eq!(
        fix("use bstd::io::Io;\nuse bstd::io::Missing;\nfn f() -> Missing { todo!() }\n").as_str(),
        "use bstd::io::Missing;\nfn f() -> Missing { todo!() }\n"
    );
    assert_eq!(
        fix("use bstd::io::{Io, Foo};\nfn f() {}\n").as_str(),
        "fn f() {}\n"
    );

    // Renamed import checks alias; `as _`, `pub use`, globs, and `#[cfg]`/`#[allow]` are untouched.
    assert_eq!(
        fix("use bstd::io::{Io as Unused, Missing as M};\nfn f() -> M { todo!() }\n").as_str(),
        "use bstd::io::Missing as M;\nfn f() -> M { todo!() }\n"
    );
    for clean in [
        "pub use bstd::io::Io;\nfn f() {}\n",
        "pub(crate) use bstd::io::Io;\nfn f() {}\n",
        "use core::fmt::Write as _;\nfn f() {}\n",
        "use a::{self as module};\nfn f() { module::run(); }\n",
        "use bstd::io::*;\nfn f() {}\n",
        "#[cfg(unix)]\nuse bstd::io::Io;\nfn f() {}\n",
        "#[allow(unused_imports)]\nuse bstd::io::Io;\nfn f() {}\n",
    ] {
        assert_eq!(fix(clean).as_str(), clean, "should leave untouched: {clean}");
    }
}

#[test]
fn unused_mut_autofixes_and_preserves_mutations() {
    let rule = Rule::UnusedMut;
    let only = RuleSet::only(&[rule]);
    let alloc = blaze_own::testing::heap().alloc();

    let fix = |src: &str| {
        let mut out = Findings::new_in(alloc);
        let Ok(_) = lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out) else { panic!("lint fixture failed") };
        let Ok(fixed) = apply_all(src, &out, alloc) else { panic!("autofix failed") };
        copy_fixed_text(fixed, alloc)
    };

    // Unnecessary `mut` on `let mut` and `fn` parameter is removed cleanly.
    assert_eq!(
        fix("fn f(mut n: u32) -> u32 {\n    let mut x = n + 1;\n    let mut y: u32 = x + 2;\n    y\n}\n").as_str(),
        "fn f(n: u32) -> u32 {\n    let x = n + 1;\n    let y: u32 = x + 2;\n    y\n}\n"
    );

    // Format string read (`"{x}"`) does not mutate `x`.
    assert_eq!(
        fix("fn f() {\n    let mut x = 42;\n    println!(\"{x}\");\n}\n").as_str(),
        "fn f() {\n    let x = 42;\n    println!(\"{x}\");\n}\n"
    );

    // Every genuinely mutating pattern is preserved untouched.
    for mutated in [
        "fn f() { let mut x = 0; x = 1; }",
        "fn f() { let mut x = 0; x += 1; }",
        "fn f() { let mut x = 0; r#x += 1; }",
        "fn f() { if let mut x = 0 { x += 1; }; }",
        "fn f() { let mut x = 0; take(&mut x); }",
        "fn f() { let mut v = Vec::new(); v.push(1); }",
        "fn f() { let mut a = [0; 4]; a[0] = 1; }",
        "fn f() { let mut b = Box::new(0); *b = 1; }",
        "fn f() { let mut x = 0; inc!(x); }",
        "fn f(mut x: u32) -> u32 { x += 1; x }",
        "fn f() { let mut _x = 0; }",
        "fn f() { #[allow(unused_mut)] let mut x = 0; let _ = x; }",
        "fn f() { let mut x = 0; let x = bump(&mut x); let _ = x; }",
    ] {
        assert_eq!(fix(mutated).as_str(), mutated, "should keep mut: {mutated}");
    }
}

#[test]
fn heap_leak_flags_leak_and_allows_root_and_bump() {
    let rule = Rule::HeapLeak;
    let only = RuleSet::only(&[rule]);
    assert_eq!(rule.name(), "heap-leak");
    assert_eq!(Rule::from_name("heap-leak"), Some(rule));
    assert_eq!(rule.lint(), Some("heap_leak"));
    assert_eq!(Rule::from_lint("heap_leak"), Some(rule));
    assert_eq!(Template::HeapLeak.rule(), rule);

    assert_eq!(found(&only, "fn f() { let _ = v.leak(); }", FILE), [("heap-leak", ".leak")]);
    assert_eq!(found(&only, "fn f() { let _ = Box::leak(b); }", FILE), [("heap-leak", "Box::leak")]);
    assert_eq!(found(&only, "fn f() { let _ = Vec::leak(v); }", FILE), [("heap-leak", "Vec::leak")]);

    none(rule, &[
        "::leak(x);",
        "fn f(frame: &Frame) { let _ = v.into_bump_slice(); }",
        "fn f(frame: &Frame) { let _ = s.into_bump_str(); }",
        "fn f(root: Root) { let _ = Root::leak(root); }",
        "#[test]\nfn t() { let _ = v.leak(); }",
    ]);
}

#[test]
fn parallel_vecs_flags_adjacent_vecs_and_struct_fields() {
    let rule = Rule::ParallelVecs;
    let only = RuleSet::only(&[rule]);
    assert_eq!(rule.name(), "parallel-vecs");
    assert_eq!(Rule::from_name("parallel-vecs"), Some(rule));
    assert_eq!(rule.lint(), Some("parallel_vecs"));
    assert_eq!(Rule::from_lint("parallel_vecs"), Some(rule));
    assert_eq!(Template::ParallelVecs.rule(), rule);

    let locals = "\
fn build() using alloc: Alloc<'_> {
    let mut m_code: Vec<u64> = Vec::new();
    let mut m_outline: Vec<u64> = Vec::new();
    let mut m_name_at: Vec<u64> = Vec::new();
    let mut m_meta: Vec<u64> = Vec::new();
}";
    let hits = found(&only, locals, FILE);
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].0, "parallel-vecs");
    assert!(hits[0].1.contains("m_code") && hits[0].1.contains("m_meta"));

    let fields = "\
struct Columns {
    pub code: Vec<u64>,
    pub outline: Vec<u64>,
    pub name_at: blaze_own::cap::Vec<u64>,
}";
    let field_hits = found(&only, fields, FILE);
    assert_eq!(field_hits.len(), 1);
    assert_eq!(field_hits[0].0, "parallel-vecs");

    none(rule, &[
        "fn f() using alloc: Alloc<'_> { let mut a: Vec<u64> = Vec::new(); let mut b: Vec<u64> = Vec::new(); }",
        "struct Two { a: Vec<u64>, b: Vec<u64>, c: u64 }",
        "fn f() using alloc: Alloc<'_> { let a = Vec::new(); let x = 1; let b = Vec::new(); let y = 2; let c = Vec::new(); }",
    ]);
}

#[test]
fn jit_telemetry_driven_perf_lints_rank_soa_and_hot_paths() {
    let alloc = blaze_own::testing::heap().alloc();
    let hints = with alloc = alloc {
        PgoHints::from_sites(&[
            HotSite::for_symbol("sim::step_particles", 900_000, 120_000), // Critical (12%)
            HotSite::for_symbol("rpc::decode_frame", 200_000, 25_000),    // Hot (2.5%)
            HotSite::for_symbol("cli::rare_help", 10, 50),                // Cold (0.005%)
        ])
    };

    let obs = [
        // Critical 64B AoS loop touching only 8B (87.5% cache-line waste -> UseSoaLayout!)
        JitObservation::for_symbol(
            "sim::step_particles",
            Span::new(10, 60),
            JitTelemetryKind::AosStrideLoop { stride_bytes: 64, accessed_bytes: 8, trip_count: 500_000 },
        ),
        // Critical non-escaping heap alloc in hot loop
        JitObservation::for_symbol(
            "sim::step_particles",
            Span::new(70, 90),
            JitTelemetryKind::NonEscapingHeapAlloc { alloc_bytes: 256, executions: 100_000 },
        ),
        // Hot 99.9% skewed error branch -> UseColdErrorPath / Conv::BlazeResult
        JitObservation::for_symbol(
            "rpc::decode_frame",
            Span::new(100, 140),
            JitTelemetryKind::SkewedBranch { taken_ppm: 1_000, executions: 250_000 },
        ),
        // Hot oversized async frame (512 B -> graph-colored 128 B)
        JitObservation::for_symbol(
            "rpc::decode_frame",
            Span::new(150, 200),
            JitTelemetryKind::OversizedAsyncFrame { frame_bytes: 512, colored_bytes: 128, polls: 80_000 },
        ),
        // Hot skewed integer divisor (95% divisor == 10)
        JitObservation::for_symbol(
            "rpc::decode_frame",
            Span::new(210, 240),
            JitTelemetryKind::SkewedDivisor { dominant_divisor: 10, dominant_ppm: 950_000, executions: 100_000 },
        ),
        // Hot indirect gather loop with 25% cache miss rate
        JitObservation::for_symbol(
            "rpc::decode_frame",
            Span::new(250, 300),
            JitTelemetryKind::IndirectGatherLoop { miss_rate_ppm: 250_000, trip_count: 50_000 },
        ),
        // Negative controls: cold AoS loop (filtered by min_heat), and dense AoS (48/64 = 75% accessed)
        JitObservation::for_symbol(
            "cli::rare_help",
            Span::new(400, 440),
            JitTelemetryKind::AosStrideLoop { stride_bytes: 64, accessed_bytes: 8, trip_count: 500_000 },
        ),
        JitObservation::for_symbol(
            "sim::step_particles",
            Span::new(450, 490),
            JitTelemetryKind::AosStrideLoop { stride_bytes: 64, accessed_bytes: 48, trip_count: 500_000 },
        ),
    ];

    let adv = with alloc = alloc { suggest_from_jit(&obs, &hints, Heat::Hot) };
    assert_eq!(adv.len(), 6, "expected exactly 6 hot JIT findings, got {:?}", adv.as_slice());
    // Critical findings come strictly before Hot findings.
    assert_eq!(adv[0].heat, Heat::Critical);
    assert_eq!(adv[1].heat, Heat::Critical);
    assert!(adv[0].impact_score >= adv[1].impact_score);
    let Some(soa) = adv.iter().find(|a| a.kind == AdviceKind::UseSoaLayout) else { panic!("missing UseSoaLayout") };
    assert_eq!(soa.waste_pct, 87);
    assert_eq!(soa.est_speedup_x10, 80); // 64/8 = 8.0x capped at 80
    assert!(soa.kind.message().contains("Struct-of-Arrays"));

    assert!(adv.iter().any(|a| a.kind == AdviceKind::PromoteHotHeapAlloc));
    assert!(adv.iter().any(|a| a.kind == AdviceKind::UseColdErrorPath));
    assert!(adv.iter().any(|a| a.kind == AdviceKind::ShrinkAsyncFrame && a.waste_pct == 75));
    assert!(adv.iter().any(|a| a.kind == AdviceKind::SpecializeHotDivisor));
    assert!(adv.iter().any(|a| a.kind == AdviceKind::PrefetchHotGather));
    with alloc = alloc {
        adv.free();
        hints.free();
    }
}

#[test]
fn linear_in_loop_runs_from_suggest_up_and_registers_metadata() {
    let rule = Rule::LinearInLoop;
    assert_eq!(rule.name(), "linear-in-loop");
    assert_eq!(Rule::from_name("linear-in-loop"), Some(rule));
    assert_eq!(rule.lint(), Some("linear_in_loop"));
    assert_eq!(Rule::from_lint("linear_in_loop"), Some(rule));
    assert_eq!(Template::LinearShiftInLoop.rule(), rule);
    assert_eq!(Template::LinearScanInLoop.rule(), rule);
    assert!(!rule.typed());
    assert!(crate::pgo::is_perf_rule(rule));

    // Default-on in every active adoption step (`Suggest`, `Edition`, `Strict`), off in `Rust`.
    assert!(!Step::Rust.rules().runs(rule));
    for step in [Step::Suggest, Step::Edition, Step::Strict] {
        assert!(step.rules().runs(rule), "{} must run {}", step.name(), rule.name());
        assert_eq!(step.levels().of(rule), Level::Advice);
    }

    // `#![deny(blaze::linear_in_loop)]` enables the rule even under `Step::Rust` as Error.
    let deny = RootMarks::read("#![deny(blaze::linear_in_loop)]\nfn f() {}");
    assert!(deny.denies(rule));
    assert!(deny.rules(Step::Rust.rules()).runs(rule));
    assert_eq!(deny.levels(Step::Rust.levels()).of(rule), Level::Error);
}

#[test]
fn linear_in_loop_flags_shifts_and_scans_across_loop_kinds() {
    let rule = Rule::LinearInLoop;
    let only = RuleSet::only(&[rule]);

    // 1. O(N) shifts in `for`, `while`, and `loop`.
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>, xs: &[u32]) { for &x in xs { v.insert_shift(0, x); } }", FILE),
        [("linear-shift-in-loop", ".insert_shift")]
    );
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>) { while !v.is_empty() { v.remove_shift(0); } }", FILE),
        [("linear-shift-in-loop", ".remove_shift")]
    );
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>, s: &[u32]) { loop { v.insert_slice_shift(0, s); break; } }", FILE),
        [("linear-shift-in-loop", ".insert_slice_shift")]
    );
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>, xs: &[u32]) { for &x in xs { v.insert(0, x); } }", FILE),
        [("linear-shift-in-loop", ".insert(0,")]
    );
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>) { while !v.is_empty() { let _ = v.remove(0); } }", FILE),
        [("linear-shift-in-loop", ".remove(0)")]
    );
    assert_eq!(
        found(&only, "fn f(v: &mut Vec<u32>) { loop { if v.is_empty() { break; } let _ = v.remove(0usize); } }", FILE),
        [("linear-shift-in-loop", ".remove(0usize)")]
    );

    // 2. O(N) linear iterator scans in `for`, `while` (body and condition), and `loop`.
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().any(|y| y == x); } }", FILE),
        [("linear-scan-in-loop", ".iter().any")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().find(|y| *y == x); } }", FILE),
        [("linear-scan-in-loop", ".iter().find")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &[u32]) { while cond() { let _ = ys.iter().position(|y| *y == 1); } }", FILE),
        [("linear-scan-in-loop", ".iter().position")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &[u32]) { loop { let _ = ys.iter().rposition(|y| *y == 1); break; } }", FILE),
        [("linear-scan-in-loop", ".iter().rposition")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().rev().find(|y| *y == x); } }", FILE),
        [("linear-scan-in-loop", ".iter().rev().find")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32], ys: &mut [u32]) { for x in xs { let _ = ys.iter_mut().find(|y| **y == *x); } }", FILE),
        [("linear-scan-in-loop", ".iter_mut().find")]
    );
    // `while` condition executes on every iteration.
    assert_eq!(
        found(&only, "fn f(xs: &mut Vec<u32>) { while let Some(i) = xs.iter().position(|x| *x == 0) { xs.remove_swap(i); } }", FILE),
        [("linear-scan-in-loop", ".iter().position")]
    );
    // Explicit blaze-own `.scan_for(..)` inside loop.
    assert_eq!(
        found(&only, "fn f(xs: &[u32], seen: &Vec<u32>) { for x in xs { if seen.scan_for(x).is_none() {} } }", FILE),
        [("linear-scan-in-loop", ".scan_for")]
    );
    // `.contains(..)` on provably local slice/Vec inside loop.
    assert_eq!(
        found(&only, "fn f(xs: &[u32], haystack: &[u32]) { for x in xs { if haystack.contains(x) {} } }", FILE),
        [("linear-scan-in-loop", ".contains")]
    );
    assert_eq!(
        found(&only, "fn f(xs: &[u32]) using alloc: Alloc<'_> { let mut seen = Vec::new(); for &x in xs { if !seen.contains(&x) { seen.push(x); } } }", FILE),
        [("linear-scan-in-loop", ".contains")]
    );

    // 3. Diagnostic messages explain O(N²) risk and name concrete replacements.
    let alloc = blaze_own::testing::heap().alloc();
    for (src, expected_sub) in [
        ("fn f(v: &mut Vec<u32>, xs: &[u32]) { for &x in xs { v.insert_shift(0, x); } }", "O(N²)"),
        ("fn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().find(|y| *y == x); } }", "O(N²)"),
    ] {
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 1);
        let mut msg = FixedString::<2048>::new();
        show_message(&only, src, &out, &out.list[0], &mut msg);
        let s = msg.as_str();
        assert!(s.contains(expected_sub), "missing O(N²) in: {s}");
        assert!(s.contains("Map") && s.contains("Set"), "missing Map/Set suggestion in: {s}");
        assert!(s.contains("Id`-indexed"), "missing dense Id table suggestion in: {s}");
        assert!(s.contains("push") && s.contains("dedup"), "missing push+sort+dedup suggestion in: {s}");
        assert!(!s.contains("allow("), "suggested a suppression in: {s}");
    }
}

#[test]
fn linear_in_loop_true_negatives_and_allow_attributes() {
    let rule = Rule::LinearInLoop;
    let only = RuleSet::only(&[rule]);

    none(rule, &[
        // Outside any loop: O(N) once is fine.
        "fn f(v: &mut Vec<u32>, ys: &[u32]) { v.insert_shift(0, 1); v.remove_shift(0); v.insert(0, 1); let _ = v.remove(0); let _ = ys.iter().any(|y| *y == 1); let _ = ys.iter().find(|y| **y == 1); let _ = ys.iter().position(|y| *y == 1); let _ = ys.iter().rposition(|y| *y == 1); let _ = ys.iter().rev().find(|y| **y == 1); let _ = v.scan_for(&1); let _ = ys.contains(&1); }",
        // `for` iterator expression runs once before the loop body.
        "fn f(xs: &[Option<u32>]) { for x in xs.iter().find(|o| o.is_some()).into_iter() { let _ = x; } }",
        // `impl Trait for Type` is NOT a `for` loop.
        "impl Foo for Bar { fn f(v: &mut Vec<u32>, ys: &[u32]) { v.insert_shift(0, 1); let _ = ys.iter().find(|y| **y == 1); } }",
        // `for<'a>` HRTB lifetime binder is NOT a `for` loop.
        "fn f<F: for<'a> Fn(&'a u32)>(v: &mut Vec<u32>, ys: &[u32]) { v.insert_shift(0, 1); let _ = ys.iter().any(|y| *y == 1); }",
        // Comptime reflection `for const` loop is unrolled at compile time.
        "fn f(ys: &[u32]) { for const field in fields_of::<T>() { let _ = ys.iter().any(|y| *y == 1); } }",
        // O(1) / O(log N) Map & Set lookups inside loops must NEVER fire.
        "fn f(xs: &[u32], set: &HashSet<u32>, bset: &BTreeSet<u32>, map: &mut HashMap<u32, u32>) { for &x in xs { let _ = set.contains(&x); let _ = bset.contains(&x); let _ = map.contains_key(&x); let _ = map.get(&x); map.insert(0, x); let _ = map.remove(&0); } }",
        // Unknown receiver / field `.contains(..)` (could be a HashSet/BitSet/Span/Range/&str) must NOT fire.
        "fn f(xs: &[u32], s: &str, state: &State) { for x in xs { let _ = state.seen.contains(x); let _ = s.contains(\"abc\"); let _ = (0..10).contains(x); } }",
        // Small fixed inline array literals and fixed-size array params are O(1).
        "fn f(xs: &[u32], fixed: &[u32; 4]) { for x in xs { let _ = [1, 2, 3].iter().any(|y| y == x); let _ = fixed.contains(x); } }",
        // O(1) collection operations inside loops.
        "fn f(xs: &[u32], v: &mut Vec<u32>, d: &mut VecDeque<u32>) { for &x in xs { v.push(x); let _ = v.pop(); let _ = v.remove_swap(0); d.push_front(x); let _ = d.pop_front(); } }",
        // Nested `fn` inside a loop does not inherit the outer loop (`whole == split` invariant).
        "fn f(xs: &[u32]) { for _ in xs { fn inner(ys: &[u32]) { let _ = ys.iter().find(|y| **y == 1); } inner(xs); } }",
        // Test code is exempt.
        "#[test]\nfn t() { let mut v = Vec::new(); for i in 0..10 { v.insert(0, i); let _ = v.iter().any(|x| *x == i); } }",
        "#[cfg(test)]\nmod t { fn helper(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().find(|y| *y == x); } } }",
        // `#[allow(blaze::linear_in_loop)]` on enclosing `fn`.
        "#[allow(blaze::linear_in_loop)]\nfn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().any(|y| y == x); } }",
        // `#[expect(blaze::linear_in_loop)]` on `for` / `while` / labeled `loop`.
        "fn f(xs: &[u32], v: &mut Vec<u32>) { #[expect(blaze::linear_in_loop, reason = \"N <= 8\")] for &x in xs { v.insert_shift(0, x); } }",
        "fn f(xs: &[u32], v: &mut Vec<u32>) { #[expect(blaze::linear_in_loop, reason = \"N <= 8\")] 'outer: loop { v.remove_shift(0); break 'outer; } }",
        // `#[allow(blaze::linear_in_loop)]` on an `if` / `let` statement inside a loop.
        "fn f(xs: &[u32], ys: &[u32]) { for x in xs { #[allow(blaze::linear_in_loop)] if ys.iter().any(|y| y == x) { break; } } }",
        // Inner `#![allow(blaze::linear_in_loop)]` inside a function or at unit top.
        "fn f(xs: &[u32], ys: &[u32]) { #![allow(blaze::linear_in_loop)] for x in xs { let _ = ys.iter().position(|y| y == x); } }",
        "#![allow(blaze::linear_in_loop)]\nfn f(xs: &[u32], ys: &[u32]) { for x in xs { let _ = ys.iter().rposition(|y| y == x); } }",
    ]);

    // Statement-scoped `#[expect(blaze::linear_in_loop)]` suppresses only the annotated statement,
    // leaving a sibling linear call in the same loop flagged.
    let partial = "fn f(xs: &[u32], v: &mut Vec<u32>) { for &x in xs { #[expect(blaze::linear_in_loop, reason = \"N <= 8\")] v.insert_shift(0, x); v.remove_shift(0); } }";
    assert_eq!(found(&only, partial, FILE), [("linear-shift-in-loop", ".remove_shift")]);
}

#[test]
fn seq_dfa_fits_l1_budget_and_swar_gap_skips_cleanly() {
    // Compiled bstd::automaton::TokenDfa must stay <= 16 KB (down from legacy 103.6 KB trie).
    let dfa_bytes = core::mem::size_of_val(&SEQ_DFA);
    assert!(dfa_bytes <= 16_384, "SEQ_DFA is {dfa_bytes} bytes (> 16 KB L1 budget)");
    assert!(dfa_bytes < 8_192, "expected < 8 KB L1-resident comb DFA, got {dfa_bytes} bytes");

    // Exercise SWAR 8-byte whitespace/comment gap skipping on inter-hole spans.
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let spaced = "        \n\t\r        // gap comment 1\n                // gap comment 2\n        fn f() {}\n        ";
    let Some(start) = spaced.find("fn f()").map(crate::low_u32) else { panic!("missing hole") };
    let hole = Span::new(start, start + 9);
    let unit = Unit { text: spaced, holes: &[hole], scope: FILE };
    assert!(lint(&RuleSet::ALL, &unit, alloc, &mut out).is_ok());
    assert!(out.list.is_empty());
}

#[test]
fn word_phf_matches_every_word_and_rejects_near_misses() {
    use crate::sequences::{NO_WORD, WORDS, lookup_word_in};

    for (idx, &w) in WORDS.iter().enumerate() {
        let bytes = w.as_bytes();
        // Exact end-of-buffer (exercises `window_short` fallback for len < 8).
        let Ok(id) = u16::try_from(idx) else { panic!("word ID out of range") };
        assert_eq!(lookup_word_in(bytes, 0, bytes.len()), id, "eof lookup failed for {w}");
        // Mid-buffer with 16 trailing bytes (exercises branchless 2-word fast path).
        let mut padded = FixedVec::<u8, 128>::new();
        assert_eq!(padded.try_extend(b"____".iter().chain(bytes).chain(b"___trailing_pad!").copied()), Ok(()));
        assert_eq!(lookup_word_in(padded.as_slice(), 4, bytes.len()), id, "padded lookup failed for {w}");

        // Single-byte mutation at every position (especially middle bytes 8..16 for len > 16!)
        // must never false-match `idx`.
        for pos in 0..bytes.len() {
            let mut mutated = FixedVec::<u8, 128>::new();
            assert_eq!(mutated.try_extend(bytes.iter().copied()), Ok(()));
            let byte = &mut mutated.as_mut_slice()[pos];
            *byte = if *byte == b'z' { b'q' } else { b'z' };
            let got = lookup_word_in(mutated.as_slice(), 0, mutated.len());
            if got != NO_WORD {
                assert_eq!(WORDS[usize::from(got)].as_bytes(), mutated.as_slice(), "false match for mutated {w} at {pos}");
            }
            let mut padded_mut = FixedVec::<u8, 128>::new();
            assert_eq!(padded_mut.try_extend(b"__".iter().chain(mutated.as_slice()).chain(b"__pad_extra_bytes").copied()), Ok(()));
            let got_padded = lookup_word_in(padded_mut.as_slice(), 2, mutated.len());
            if got_padded != NO_WORD {
                assert_eq!(
                    WORDS[usize::from(got_padded)].as_bytes(),
                    mutated.as_slice(),
                    "false padded match for mutated {w} at {pos}"
                );
            }
        }
    }

    // Empty, > MAX_WORD_LEN, and common non-keyword identifiers must return NO_WORD.
    for miss in ["", "x", "use\0", "use\0\0\0\0\0", "foo", "bar_baz", "is_ascii_graphic", "try_insert_slice_shift_extra", "aaaaaaaaaa"] {
        let b = miss.as_bytes();
        assert_eq!(lookup_word_in(b, 0, b.len()), NO_WORD, "unexpected hit for {miss}");
        let mut padded = FixedVec::<u8, 128>::new();
        assert_eq!(padded.try_extend(b.iter().chain(b"________padding_").copied()), Ok(()));
        assert_eq!(lookup_word_in(padded.as_slice(), 0, b.len()), NO_WORD, "unexpected padded hit for {miss}");
    }
}

#[test]
fn constant_time_scope_and_div_lint() {
    let rule = Rule::ConstantTime;
    let only = RuleSet::only(&[rule]);
    assert_eq!(rule.name(), "constant-time");
    assert_eq!(Rule::from_name("constant-time"), Some(rule));
    assert_eq!(rule.lint(), Some("constant_time"));
    assert_eq!(Rule::from_lint("constant_time"), Some(rule));
    assert_eq!(Template::ConstantTimeDiv.rule(), rule);

    // 1. `#![blaze::constant_time]` parses in RootMarks, joins, activates the rule, and updates keys.
    let marks = RootMarks::read("// header\n#![no_std]\n#![blaze::constant_time]\n");
    assert!(marks.no_std && marks.constant_time && !marks.sans_io);
    assert_ne!(marks.key(), RootMarks::read("#![no_std]\n").key());
    assert!(marks.rules(Step::Rust.rules()).runs(Rule::ConstantTime));
    assert!(RootMarks::NONE.inherited().under(marks).constant_time);
    let ct_scope = marks.scope(FILE);
    assert!(ct_scope.constant_time);
    assert_ne!(ct_scope.key(), FILE.key());
    assert_eq!(ct_scope.key().base_bits() ^ FILE.key().base_bits(), 1 << 43);

    // 2. Flags `/`, `/=`, `%`, `%=` inside a constant-time scope.
    assert_eq!(found(&only, "fn f(a: u32, b: u32) -> u32 { a / b }", ct_scope), [("constant-time-div", "/")]);
    assert_eq!(found(&only, "fn f(a: u32, b: u32) -> u32 { a % b }", ct_scope), [("constant-time-div", "%")]);
    assert_eq!(
        found(&only, "fn f(mut a: u32, b: u32) -> u32 { a /= b; a %= b; a }", ct_scope),
        [("constant-time-div", "/="), ("constant-time-div", "%=")]
    );

    // 3. Item-level `#[blaze::constant_time]` enables the rule on that item only.
    assert_eq!(
        found(&only, "#[blaze::constant_time]\nfn f(a: u32) -> u32 { a / 3329 }\nfn g(a: u32) -> u32 { a / 3329 }", FILE),
        [("constant-time-div", "/")]
    );
    // Inline `#![blaze::constant_time]` inside a module covers that module only.
    assert_eq!(
        found(&only, "mod ct {\n    #![blaze::constant_time]\n    fn f(a: u32) -> u32 { a % 3329 }\n}\nfn pub_fn(a: u32) -> u32 { a % 3329 }", FILE),
        [("constant-time-div", "%")]
    );

    // 4. Explicit `#[expect(blaze::constant_time, reason = "..")]` suppresses, bare `#[expect]` does not.
    let none_vec = [];
    assert_eq!(
        found(&only, "fn f(n: usize) -> usize {\n    #[expect(blaze::constant_time, reason = \"public slice len\")]\n    let q = n / 8;\n    q\n}", ct_scope),
        none_vec
    );
    assert_eq!(
        found(&only, "fn f(n: usize) -> usize {\n    #[expect(blaze::constant_time)]\n    let q = n / 8;\n    q\n}", ct_scope),
        [("constant-time-div", "/")]
    );

    // 5. Branchless bitwise/mul/Barrett arithmetic, comments, string literals, and outside-CT division stay silent.
    for clean in [
        "fn barrett(a: u32) -> u32 { let t = ((a as u64).wrapping_mul(20_159) >> 26) as u32; a.wrapping_sub(t.wrapping_mul(3329)) }",
        "fn ct_select(mask: u64, a: u64, b: u64) -> u64 { (a & mask) | (b & !mask) }",
        "fn with_comment(a: u32) -> u32 {\n    // a / 3329 and a % 3329 are avoided via Barrett\n    a ^ 1\n}",
        "fn with_str() -> &'static str { \"a / b % c\" }",
    ] {
        assert_eq!(found(&only, clean, ct_scope), none_vec, "constant-time fired on {clean:?}");
    }
    assert_eq!(found(&only, "fn f(a: u32, b: u32) -> u32 { (a / b) + (a % b) }", FILE), none_vec);

    // 6. Child scopes inherit `constant_time` from `#![blaze::constant_time]` and `#[blaze::constant_time]`.
    let alloc = blaze_own::testing::heap().alloc();
    let text = "mod m {\n    fn g() {}\n}";
    let start = text.find("fn g").map_or(0, crate::low_u32);
    let holes = [Span::new(start, start + crate::low_u32("fn g() {}".len()))];
    let mut out = Findings::new_in(alloc);
    let Ok(linted) = lint(&only, &Unit { text, holes: &holes, scope: ct_scope }, alloc, &mut out)
        else { panic!("lint parent fixture failed") };
    assert_eq!(linted.children.len(), 1);
    assert!(linted.children[0].constant_time, "child scope must inherit constant_time");

    // 7. Diagnostic message mentions KyberSlash and Barrett multiplication.
    out.clear();
    let div_src = "fn f(a: u32) -> u32 { a / 3329 }";
    let Ok(_) = lint(&only, &Unit { text: div_src, holes: &[], scope: ct_scope }, alloc, &mut out)
        else { panic!("lint division fixture failed") };
    assert_eq!(out.list.len(), 1);
    let mut msg = FixedString::<2048>::new();
    show_message(&only, div_src, &out, &out.list[0], &mut msg);
    assert!(msg.as_str().contains("KyberSlash"), "unexpected message: {}", msg.as_str());
    assert!(msg.as_str().contains("Barrett"), "unexpected message: {}", msg.as_str());
}

#[test]
fn tok_size_and_word_table_invariants() {
    use crate::sequences::{
        NO_WORD, SEQ_WORD_COUNT, SYMS, W_MAP_ERR, WC_MOD_ANY, WC_MOD_SWALLOWED_ERROR,
        WC_MOD_STORE_DROP, WORD_CLASS, WORDS, WORD_TRIGGERS, SAW_KEY_BUILDER,
    };
    assert_eq!(core::mem::size_of::<crate::engine::Tok>(), 12, "Tok must stay 12 bytes with packed flags");
    assert!(WORDS.len() < usize::from(NO_WORD), "WORDS must fit in 9-bit word id");
    assert!(SYMS <= 160, "SEQ_DFA symbol alphabet stayed compact: {SYMS}");
    assert!(SEQ_WORD_COUNT < WORDS.len());
    assert_eq!(WORDS[usize::from(W_MAP_ERR)], "map_err");
    let new_classes = WC_MOD_SWALLOWED_ERROR | WC_MOD_STORE_DROP;
    assert_eq!(WC_MOD_ANY & new_classes, new_classes);
    // Every word in WORDS is unique.
    for (i, a) in WORDS.iter().enumerate() {
        let expected = match *a {
            "map_err" => WC_MOD_SWALLOWED_ERROR,
            "Err" => WC_MOD_SWALLOWED_ERROR | WC_MOD_STORE_DROP,
            "ok" | "_" | "ignored" => WC_MOD_STORE_DROP,
            _ => 0,
        };
        assert_eq!(WORD_CLASS[i] & new_classes, expected, "dispatch classes for {a}");
        assert_eq!(WORD_TRIGGERS[i] & SAW_KEY_BUILDER != 0, matches!(*a, "Source" | "Hasher" | "ContentId"));
        for (j, b) in WORDS.iter().enumerate().skip(i + 1) {
            assert_ne!(a, b, "duplicate word in WORDS at {i} and {j}: {a}");
        }
    }
}

#[test]
fn unproven_unsafe_warns_even_with_safety_comment() {
    let rule = Rule::UnprovenUnsafe;
    let only = RuleSet::only(&[rule]);
    assert_eq!(rule.name(), "unproven-unsafe");
    assert_eq!(Rule::from_name("unproven-unsafe"), Some(rule));
    assert_eq!(rule.lint(), Some("unproven_unsafe"));
    assert_eq!(Rule::from_lint("unproven_unsafe"), Some(rule));
    assert_eq!(Template::UnprovenUnsafe.rule(), rule);
    assert_eq!(Template::UnprovenUnsafe.kind(), "unproven-unsafe");

    // Default severity is warning (`Level::Advice`), never a hard error; `#![deny(blaze::unproven_unsafe)]`
    // escalates it to `Level::Error`, and `Step::Edition` enables it at warning level.
    assert!(Step::Edition.rules().runs(rule), "Step::Edition runs unproven-unsafe");
    assert!(!Step::Rust.rules().runs(rule));
    for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
        assert_eq!(step.levels().of(rule), Level::Advice, "{} must default unproven-unsafe to warning", step.name());
    }
    let denied = RootMarks::read("#![deny(blaze::unproven_unsafe)]\n");
    assert!(denied.denies(rule));
    assert!(denied.rules(Step::Rust.rules()).runs(rule));
    assert_eq!(denied.levels(Step::Rust.levels()).of(rule), Level::Error);

    // Prose `// SAFETY:` comment satisfies `UnsafeComment` but still triggers `UnprovenUnsafe`.
    let src = "fn f() {\n    // SAFETY: trust me\n    unsafe { g() }\n}";
    assert_eq!(found(&only, src, FILE), [("unproven-unsafe", "unsafe")]);
    assert_eq!(found(&RuleSet::only(&[Rule::UnsafeComment]), src, FILE), []);

    // Crate-wide `#![blaze::trust(unsafe, reason = "..")]` silences `WorkspaceUnsafe`, NOT `UnprovenUnsafe`.
    let crate_trust = "#![blaze::trust(unsafe, reason = \"low-level crate\")]\nfn f() {\n    // SAFETY: trust me\n    unsafe { g() }\n}";
    let crate_marks = RootMarks::read(crate_trust);
    assert!(crate_marks.trust_unsafe);
    let crate_scope = crate_marks.scope(FILE);
    assert!(found(&RuleSet::only(&[Rule::WorkspaceUnsafe]), crate_trust, crate_scope).is_empty());
    assert_eq!(found(&only, crate_trust, crate_scope), [("unproven-unsafe", "unsafe")]);

    // Plain Rust `where T: Copy` trait bounds are NOT refinement contracts and still warn.
    assert_eq!(
        found(&only, "fn f<T>(x: T) where T: Copy + Send {\n    // SAFETY: prose\n    unsafe { g(x) }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );
    assert_eq!(
        found(&only, "fn f<T>() where Vec<T>: Clone, for<'a> &'a T: Send { unsafe { g() } }", FILE),
        [("unproven-unsafe", "unsafe")]
    );

    // Does NOT fire on `unsafe trait`, `unsafe extern { ... }`, `#[unsafe(no_mangle)]`,
    // `unsafe fn(...)` function pointer types, string literals, or `#[test]` items.
    none(rule, &[
        "unsafe trait T {}",
        "unsafe extern \"C\" { fn c_call(); }",
        "#[unsafe(no_mangle)]\npub extern \"C\" fn exported() {}",
        "type Callback = unsafe fn(u32) -> u32;",
        "fn take(cb: unsafe extern \"C\" fn(i32)) { let _ = cb; }",
        "fn f() { let s = \"unsafe { g() }\"; }",
        "#[test]\nfn t() { unsafe { g() } }",
    ]);

    // Exact actionable diagnostic message.
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let Ok(_) = lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out) else { panic!("lint src") };
    assert_eq!(out.list.len(), 1);
    let mut msg = FixedString::<2048>::new();
    show_message(&only, src, &out, &out.list[0], &mut msg);
    assert_eq!(
        msg.as_str(),
        "`unsafe` block has no machine-checked proof obligation: add `#[blaze::proof(<invariant>)]` (verified by `blaze prove`), a refinement contract, or `#[blaze::trust(unsafe, reason = \"..\")]` for an irreducible FFI/hardware boundary"
    );
}

#[test]
fn proven_unsafe_with_blaze_proof_silences_warning() {
    let rule = Rule::UnprovenUnsafe;
    let only = RuleSet::only(&[rule]);

    // 1. Direct `#[blaze::proof(..)]` on the `unsafe` block, enclosing statement, or enclosing item.
    none(rule, &[
        "fn f(i: usize, len: usize) {\n    #[blaze::proof(i < len)]\n    unsafe { g() }\n}",
        "fn f(i: usize, len: usize) {\n    #[blaze::proof(i < len)]\n    let x = unsafe { g() };\n}",
        "#[blaze::proof(x != 0)]\nfn f(x: u32) {\n    unsafe { g() }\n}",
        "fn f(i: usize, len: usize) {\n    #[blaze::proof(i < len)]\n    #[allow(unused_unsafe)]\n    unsafe { g() }\n}",
        // 2. Enclosing function carrying `requires` / `ensures` / `where` refinement contracts.
        "fn f(x: u32) requires x != 0 {\n    unsafe { g() }\n}",
        "fn f(s: &[u8], i: usize) -> u8 requires i < s.len() {\n    unsafe { *s.get_unchecked(i) }\n}",
        "fn f(x: u32) -> (r: u32) ensures r >= x {\n    unsafe { g() }\n}",
        "fn f<const N: usize>() where const { N > 0 } {\n    unsafe { g() }\n}",
        "fn f<T>(x: u32) where T: Copy, x != 0 {\n    unsafe { g() }\n}",
    ]);

    // Empty `#[blaze::proof()]` is rejected; sibling `unsafe` after a proved block still warns.
    assert_eq!(
        found(&only, "fn f() {\n    #[blaze::proof()]\n    unsafe { g() }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );
    assert_eq!(
        found(&only, "fn f(i: usize, len: usize) {\n    #[blaze::proof(i < len)]\n    unsafe { g() }\n    unsafe { h() }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );

    // Child scopes inherit `unsafe_proven` from an enclosing `#[blaze::proof(..)]` item and update `Scope::key()`.
    let alloc = blaze_own::testing::heap().alloc();
    let text = "#[blaze::proof(x != 0)]\nmod m {\n    fn g() {}\n}";
    let start = text.find("fn g").map_or(0, crate::low_u32);
    let holes = [Span::new(start, start + crate::low_u32("fn g() {}".len()))];
    let mut out = Findings::new_in(alloc);
    let Ok(linted) = lint(&only, &Unit { text, holes: &holes, scope: FILE }, alloc, &mut out) else { panic!("lint proof parent") };
    assert_eq!(linted.children.len(), 1);
    assert!(linted.children[0].unsafe_proven, "child scope must inherit unsafe_proven");
    assert_ne!(linted.children[0].key(), FILE.key());
    let proven_scope = Scope { unsafe_proven: true, ..FILE };
    assert_eq!(proven_scope.key().base_bits() ^ FILE.key().base_bits(), 1u128 << 82);
}

#[test]
fn local_blaze_trust_boundary_silences_unproven_unsafe() {
    let rule = Rule::UnprovenUnsafe;
    let only = RuleSet::only(&[rule]);

    // Local `#[blaze::trust(unsafe, reason = "..")]` on block, statement, or item silences `UnprovenUnsafe`.
    none(rule, &[
        "fn f() {\n    #[blaze::trust(unsafe, reason = \"raw syscall\")]\n    unsafe { g() }\n}",
        "fn f() {\n    #[blaze::trust(unsafe, reason = \"MMIO register write\")]\n    let r = unsafe { g() };\n}",
        "#[blaze::trust(unsafe, reason = \"FFI boundary\")]\nfn f() {\n    unsafe { g() }\n}",
        "fn f() {\n    #[blaze::trust(reason = \"raw syscall\", unsafe)]\n    unsafe { g() }\n}",
    ]);

    // Missing or empty `reason`, or sibling `unsafe` outside the local trust boundary, still warns.
    assert_eq!(
        found(&only, "fn f() {\n    #[blaze::trust(unsafe, reason = \"\")]\n    unsafe { g() }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );
    assert_eq!(
        found(&only, "fn f() {\n    #[blaze::trust(unsafe)]\n    unsafe { g() }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );
    assert_eq!(
        found(&only, "fn f() {\n    #[blaze::trust(unsafe, reason = \"raw syscall\")]\n    unsafe { g() }\n    unsafe { h() }\n}", FILE),
        [("unproven-unsafe", "unsafe")]
    );
}

#[test]
fn unsafe_fn_inherits_local_trust_but_still_needs_a_contract_under_proof() {
    let only = RuleSet::only(&[Rule::UnprovenUnsafe]);
    let alloc = blaze_own::testing::heap().alloc();
    let child = "unsafe fn f() {}";
    let parent_scope = |text: &str| {
        let Some(start) = text.find(child).map(crate::low_u32) else { panic!("missing fixture item") };
        let holes = [Span::new(start, start + crate::low_u32(child.len()))];
        let mut out = Findings::new_in(alloc);
        let Ok(result) = lint(&only, &Unit { text, holes: &holes, scope: FILE }, alloc, &mut out) else { panic!("parent") };
        result.children[0]
    };
    let proof = parent_scope("#[blaze::proof(true)] mod m { unsafe fn f() {} }");
    let trust = parent_scope("#[blaze::trust(unsafe, reason = \"ABI\")] mod m { unsafe fn f() {} }");
    assert_ne!(proof.key(), trust.key());
    assert_eq!(found(&only, child, proof), [("unproven-unsafe", "unsafe")]);
    assert!(found(&only, child, trust).is_empty());
}

#[test]
fn unproven_unsafe_covers_unsafe_fn_and_unsafe_impl() {
    let rule = Rule::UnprovenUnsafe;
    let only = RuleSet::only(&[rule]);

    // Bare `unsafe fn`, `unsafe extern "C" fn`, and `unsafe impl` all warn by default.
    for bad in [
        "unsafe fn read_raw(p: *const u8) -> u8 { *p }",
        // Parameter literally named `is` must NOT be misread as an `is` pattern-type refinement.
        "unsafe fn read_raw_is(is: *const u8) -> u8 { *is }",
        "unsafe fn returns_type() -> requires { loop {} }",
        "unsafe fn takes_type(x: is) {}",
        "unsafe fn takes_path(x: module::is) {}",
        "unsafe fn generic() -> Wrapper<requires> { loop {} }",
        "unsafe fn empty() requires() {}",
        "unsafe fn generic_bound<T>() where T: requires {}",
        "pub unsafe extern \"C\" fn ffi_entry(x: u32) -> u32 { x }",
        // `ensures` alone is not a caller-facing safety precondition for `unsafe fn`.
        "unsafe fn f(x: u32) -> (r: u32) ensures(r >= x) { x }",
        // `#[blaze::proof(..)]` alone is not a caller-facing `requires(..)` on `unsafe fn`.
        "#[blaze::proof(true)]\nunsafe fn vacuous(x: u32) -> u32 { x }",
        "unsafe impl Send for MyBox {}",
        "unsafe impl<T: Send> Sync for MyBox<T> {}",
    ] {
        assert_eq!(
            found(&only, bad, FILE),
            [("unproven-unsafe", "unsafe")],
            "expected unproven-unsafe on:\n{bad}",
        );
    }

    // Discharged `unsafe fn` (`requires`, inline param refinement, `where` refinement, or `#[blaze::trust]`)
    // and discharged `unsafe impl` (`#[blaze::proof]` or `#[blaze::trust]`) stay silent.
    none(rule, &[
        "unsafe fn read_at(len: usize, idx: usize) requires(len > 0 && idx < len) {}",
        "unsafe fn read_at(len: usize, idx: usize) requires len > 0 && idx < len { unsafe { g() } }",
        "unsafe fn read_refined(idx: usize where idx < 16) -> usize { idx }",
        "unsafe fn read_pat(idx: u32 is 1..) -> u32 { idx }",
        "#[blaze::trust(unsafe, reason = \"kernel ABI\")]\nunsafe fn raw_syscall() { unsafe { g() } }",
        "#[blaze::proof(unique_ownership)]\nunsafe impl Send for MyBox {}",
        "#[blaze::proof(unique_ownership)]\nunsafe impl<A, B> Send for Pair<A, B> where A: Send, B: Send {}",
        "#[blaze::trust(unsafe, reason = \"immutable hardware handle\")]\nunsafe impl Sync for MyBox {}",
    ]);

    // Crisp actionable messages for `unsafe fn` and `unsafe impl`.
    let alloc = blaze_own::testing::heap().alloc();
    for (src, expected_sub) in [
        ("unsafe fn f() {}", "`unsafe fn` has no machine-checked safety contract"),
        ("unsafe impl Send for S {}", "`unsafe impl` has no machine-checked proof obligation"),
    ] {
        let mut out = Findings::new_in(alloc);
        let Ok(_) = lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out) else { panic!("lint") };
        assert_eq!(out.list.len(), 1, "expected 1 finding for {src}");
        let mut msg = FixedString::<2048>::new();
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains(expected_sub), "unexpected message: {}", msg.as_str());
    }
}

#[test]
fn blaze_edition_gates_refuse_only_the_opted_in_source() {
    let strict = RootMarks::read("#![blaze::edition = \"2026.11\"]")
        .inherited()
        .under(RootMarks::NONE);
    assert!(strict.blaze_edition);
    assert!(RootMarks::read("#![blaze::edition=\"2027\"]").blaze_edition);
    assert!(!RootMarks::read("#![blaze::edition = \"2024\"]").blaze_edition);
    assert!(!RootMarks::read("#![blaze::edition = \"2027\" + x]").blaze_edition);
    assert_eq!(strict.key().0[crate::LintLevels::KEY_BYTES], 1 << 7);
    assert_eq!(strict.scope(FILE).key().base_bits() ^ FILE.key().base_bits(), 1u128 << 83);

    let cases: &[(Rule, &[&str])] = &[
        (Rule::BlazeEditionForget, &[
            "fn take(x: T) { core::mem::forget(x); }",
            "fn take(x: T) { ::std::mem::forget(x); }",
            "fn take(x: T) { mem::r#forget(x); }",
            "use other::mem::forget as leak;",
            "use core::{fmt, mem::{swap, {forget as leak}}};",
        ]),
        (Rule::BlazeEditionProcMacro, &[
            "#[proc_macro] pub fn make() {}",
            "#[proc_macro_derive(Derive)] pub fn make() {}",
            "#[proc_macro_attribute] pub fn make() {}",
            "#[cfg_attr(any(feature = \"native\", test), proc_macro)] pub fn make() {}",
            "extern crate proc_macro as pm;",
            "use proc_macro::{TokenStream, Span};",
            "type Stream = ::proc_macro::TokenStream;",
        ]),
        (Rule::BlazeEditionMacroRules, &[
            "macro_rules! repeat { () => {} }",
            "#[cfg(test)] macro_rules! r#repeat { () => {} }",
        ]),
        (Rule::BlazeEditionDerefImpl, &[
            "impl Deref for A {}",
            "impl<T: A> ::core::ops::Deref for Wrapper<T> {}",
            "impl std::ops::DerefMut for A {}",
            "impl ops::DerefMut for A {}",
            "#[expect(blaze::blaze_edition_deref_impl, reason = \"try suppressing the gate\")] impl Deref for A {}",
        ]),
        (Rule::BlazeEditionManualFuture, &[
            "impl<T> core::future::Future for A<T> {}",
            "impl IntoFuture for A {}",
            "impl Unpin for A {}",
            "impl !Unpin for A {}",
            "fn pin(t: T) { Pin::new_unchecked(t); }",
            "fn pin(t: T) { core::pin::Pin::<T>::new_unchecked(t); }",
            "fn poll(self: core::pin::Pin<&mut Self>, cx: &mut Context<'_>) {}",
        ]),
    ];
    let base = Step::Rust.rules();
    let plain = RootMarks::NONE;
    for (rule, sources) in cases {
        let Some(name) = rule.lint() else { panic!("unregistered rule") };
        let suppressed = fixture_text(format_args!(
            "#![expect(blaze::{}, reason = \"hard gates refuse local suppression\")]",
            name
        ));
        let marks = strict.inherited().under(RootMarks::read(suppressed.as_str()));
        assert!(marks.rules(base).runs(*rule));
        assert_eq!(marks.levels(Levels::ADVICE).of(*rule), Level::Error);
        assert_eq!(plain.levels(Levels::ADVICE).of(*rule), Level::Off);
        let asked = base.with(*rule);
        assert!(!plain.rules(asked).runs(*rule));
        for &source in *sources {
            let findings = found(&marks.rules(base), source, marks.scope(FILE));
            assert_eq!(findings.len(), 1, "{source}");
            let definition = matches!(rule, Rule::BlazeEditionMacroRules)
                || (*rule == Rule::BlazeEditionProcMacro && source.starts_with('#'));
            let owner = if definition { Rule::NoMacrosInBlazeEdition } else { *rule };
            assert_eq!(findings[0].0, owner.name(), "{source}");
            let explicit = found(&asked, source, marks.scope(FILE));
            assert_eq!(explicit.len(), 1, "{source}");
            assert_eq!(explicit[0].0, rule.name(), "{source}");
            // Even explicitly asking the low-level pass for the rule cannot enable the gate in Rust.
            assert!(found(&asked, source, FILE).is_empty(), "{source}");
        }
    }

    for source in [
        "impl<T: Future + Deref> Wrapper<T> {}",
        "impl Other for Future {}",
        "fn poll(self: &mut Self) {}",
        "fn poll(pinned: Pin<&mut A>) {}",
        "fn f(ptr: &u8) -> u8 { *ptr }",
        "fn f() { let _ = crate::other::mem::forget; }",
        concat!("fn f() -> impl Copy + ", "use<> { crate::other::mem::forget(0) }"),
        "use core::mem::{swap, other::{forget}};",
        "fn f() { write!(out, \"macro_rules! nope and Pin::new_unchecked\"); }",
        "#[cfg_attr(proc_macro, inspect)] fn f() {}",
    ] {
        assert!(found(&strict.rules(base), source, strict.scope(FILE)).is_empty(), "{source}");
    }
}

#[test]
fn blaze_edition_scope_reaches_item_holes() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let text = "mod child { fn example() {} }";
    let Some(start) = text.find("fn example").map(crate::low_u32) else { panic!("missing fixture item") };
    let holes = [Span::new(start, start + crate::low_u32("fn example() {}".len()))];
    let scope = FILE.in_blaze_edition();
    let unit = Unit { text, holes: &holes, scope };
    let Ok(linted) = lint(&Step::Rust.rules(), &unit, alloc, &mut out) else { panic!("lint parent") };
    assert!(linted.children[0].blaze_edition);
}

#[test]
fn first_wave_crate_sources_pass_the_blaze_edition_gates() {
    let marks = RootMarks::NONE.with_blaze_edition(true);
    // This corpus pins the original unsuppressible language gates, independent of lint policy.
    let rules = RuleSet::only(&Rule::BLAZE_EDITION);
    assert!(Rule::BLAZE_EDITION.iter().all(|&rule| marks.rules(Step::Rust.rules()).runs(rule)));
    let scope = marks.scope(FILE);
    for (path, source) in [
        ("blaze-api/src/lib.rs", include_str!("../../blaze-api/src/lib.rs")),
        ("blaze-api/src/tests.rs", include_str!("../../blaze-api/src/tests.rs")),
        ("blaze-apple-sdk/src/lib.rs", include_str!("../../blaze-apple-sdk/src/lib.rs")),
        ("blaze-apple-sdk/src/tests.rs", include_str!("../../blaze-apple-sdk/src/tests.rs")),
        ("blaze-causal/src/graph.rs", include_str!("../../blaze-causal/src/graph.rs")),
        ("blaze-causal/src/lib.rs", include_str!("../../blaze-causal/src/lib.rs")),
        ("blaze-causal/src/model.rs", include_str!("../../blaze-causal/src/model.rs")),
        ("blaze-causal/src/parquet.rs", include_str!("../../blaze-causal/src/parquet.rs")),
        ("blaze-causal/src/tab.rs", include_str!("../../blaze-causal/src/tab.rs")),
        ("blaze-causal/src/tests.rs", include_str!("../../blaze-causal/src/tests.rs")),
        ("blaze-codemod/src/lib.rs", include_str!("../../blaze-codemod/src/lib.rs")),
        ("blaze-compute-quic/src/lib.rs", include_str!("../../blaze-compute-quic/src/lib.rs")),
        ("blaze-compute-quic/src/protocol.rs", include_str!("../../blaze-compute-quic/src/protocol.rs")),
        ("blaze-compute-quic/src/scheduler.rs", include_str!("../../blaze-compute-quic/src/scheduler.rs")),
        ("blaze-compute-quic/src/sim_tests.rs", include_str!("../../blaze-compute-quic/src/sim_tests.rs")),
        ("blaze-compute-quic/src/unmanaged.rs", include_str!("../../blaze-compute-quic/src/unmanaged.rs")),
        ("blaze-formal/src/cegar.rs", include_str!("../../blaze-formal/src/cegar.rs")),
        ("blaze-formal/src/error.rs", include_str!("../../blaze-formal/src/error.rs")),
        ("blaze-formal/src/lib.rs", include_str!("../../blaze-formal/src/lib.rs")),
        ("blaze-formal/src/octagon.rs", include_str!("../../blaze-formal/src/octagon.rs")),
        ("blaze-formal/src/plant.rs", include_str!("../../blaze-formal/src/plant.rs")),
        ("blaze-formal/src/rely_guarantee.rs", include_str!("../../blaze-formal/src/rely_guarantee.rs")),
        ("blaze-formal/src/sct.rs", include_str!("../../blaze-formal/src/sct.rs")),
        ("blaze-formal/src/stutter.rs", include_str!("../../blaze-formal/src/stutter.rs")),
        ("blaze-formal/src/tests.rs", include_str!("../../blaze-formal/src/tests.rs")),
        ("blaze-formal/src/tv.rs", include_str!("../../blaze-formal/src/tv.rs")),
        ("blaze-mcp/src/lib.rs", include_str!("../../blaze-mcp/src/lib.rs")),
        ("blaze-mcp/src/tests.rs", include_str!("../../blaze-mcp/src/tests.rs")),
        ("blaze-pins/src/lib.rs", include_str!("../../blaze-pins/src/lib.rs")),
        ("blaze-sfi-verify/src/constants_gen.rs", include_str!("../../blaze-sfi-verify/src/constants_gen.rs")),
        ("blaze-sfi-verify/src/lib.rs", include_str!("../../blaze-sfi-verify/src/lib.rs")),
        ("target-features/src/cpus.rs", include_str!("../../target-features/src/cpus.rs")),
        ("target-features/src/cpus/table.rs", include_str!("../../target-features/src/cpus/table.rs")),
        ("target-features/src/lib.rs", include_str!("../../target-features/src/lib.rs")),
        ("target-features/src/multiversion.rs", include_str!("../../target-features/src/multiversion.rs")),
        ("target-features/src/tests.rs", include_str!("../../target-features/src/tests.rs")),
    ] {
        assert!(found(&rules, source, scope).is_empty(), "{path}");
    }
}

#[test]
fn blaze_edition_as_cast_errors_on_blaze_edition_and_is_noop_on_rust() {
    let rule = Rule::BlazeEditionAsCast;
    assert_eq!(rule.id(), 106);
    assert_eq!(Template::BlazeEditionAsCast.id(), 1106);
    assert_eq!(Template::BlazeEditionAsCast.rule(), rule);
    assert_eq!(rule.name(), "blaze-edition-as-cast");
    assert_eq!(rule.lint(), Some("blaze_edition_as_cast"));
    assert_eq!(Rule::from_name("blaze-edition-as-cast"), Some(rule));
    assert_eq!(Rule::from_lint("blaze_edition_as_cast"), Some(rule));

    let blaze = RootMarks::read("#![blaze::edition = \"2026.11\"]");
    let rust = RootMarks::NONE;
    assert_eq!(blaze.levels(Levels::ADVICE).of(rule), Level::Error);
    assert_eq!(rust.levels(Levels::ADVICE).of(rule), Level::Off);
    assert_eq!(rust.levels(Step::Strict.levels()).of(rule), Level::Off);
    assert!(blaze.rules(Step::Edition.rules()).runs(rule));
    assert!(blaze.rules(Step::Strict.rules()).runs(rule));
    assert!(!rust.rules(Step::Edition.rules()).runs(rule));
    assert!(!rust.rules(Step::Strict.rules()).runs(rule));
    assert!(!rust.rules(RuleSet::only(&[rule])).runs(rule));

    let expected_off = blaze
        .inherited()
        .under(RootMarks::read("#![expect(blaze::blaze_edition_as_cast, reason = \"migrating\")]"));
    assert_eq!(expected_off.levels(Step::Strict.levels()).of(rule), Level::Off);

    let only = RuleSet::only(&[rule]);
    let blaze_scope = blaze.scope(FILE);
    for (src, expected_span) in [
        ("fn f(x: i64) -> u32 { x as u32 }", "as u32"),
        ("fn f(x: u8) -> i8 { x as i8 }", "as i8"),
        ("fn f(x: usize) -> isize { x as isize }", "as isize"),
        ("fn f(x: i32) -> f64 { x as f64 }", "as f64"),
        ("fn f(x: u8) -> char { x as char }", "as char"),
        ("fn f(x: i64) -> u32 { x as (u32) }", "as (u32)"),
        ("fn f(x: i64) -> u32 { x as core::primitive::u32 }", "as core::primitive::u32"),
        ("fn f(x: i64) -> u32 { x as ::std::primitive::u32 }", "as ::std::primitive::u32"),
        ("fn f(p: *const u8) -> *const u32 { p as *const u32 }", "as *const"),
        ("fn f(p: *mut u8) -> *mut () { p as *mut () }", "as *mut"),
        ("fn f(p: *const u8) -> *const u32 { p as (*const u32) }", "as (*const u32)"),
    ] {
        let hits = found(&only, src, blaze_scope);
        assert_eq!(hits, [("blaze-edition-as-cast", expected_span)], "{src}");
        // Complete no-op on Rust 2015-2024 even if explicitly asked!
        assert!(found(&only, src, FILE).is_empty(), "Rust must allow {src}");
    }

    // Controls that must NEVER fire even on Blaze editions.
    for clean in [
        "use core::primitive::u32 as MyU32;",
        "use foo::bar as baz;",
        "fn f(x: u8) -> u32 { <u32 as core::convert::From<u8>>::from(x) }",
        "fn f(x: &u8) -> &dyn core::fmt::Debug { x as &dyn core::fmt::Debug }",
        "fn f(x: &[u8; 4]) -> &[u8] { x as &[u8] }",
        "fn f(g: fn(u32) -> u32) -> fn(u32) -> u32 { g as fn(u32) -> u32 }",
        "fn f(x: u32) -> u64 { u64::from(x) }",
        "fn f(p: *const u8) -> *const u32 { p.cast::<u32>() }",
        "fn f() -> &'static str { \"x as u32 and p as *const u8\" }",
    ] {
        assert!(found(&only, clean, blaze_scope).is_empty(), "false positive on {clean}");
    }
}

#[test]
fn edition_expectations_end_at_the_annotated_construct() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UnwrapExpectInProd;
    let only = RuleSet::only(&[rule]);
    for text in [
        "#[expect(blaze::unwrap_expect_in_prod)] #[blaze::reflect] pub comptime fn a() -> type { r |> unwrap() }
         fn b() { s.expect(msg) }",
        "fn f() { #[expect(blaze::unwrap_expect_in_prod)] comptime { r |> unwrap() } s.expect(msg) }",
        "fn f() { #[expect(blaze::unwrap_expect_in_prod)] r.match { A => { r |> unwrap() } } s.expect(msg) }",
    ] {
        assert_eq!(found(&only, text, scope), [(rule.name(), "expect")], "{text}");
    }
    let macros = RuleSet::only(&[Rule::NoMacrosInBlazeEdition]);
    let text = "#[expect(blaze::no_macros_in_blaze_edition)] macro a() {} macro b() {}";
    assert_eq!(found(&macros, text, scope), [("no-macros-in-blaze-edition", "macro b")]);
}

#[test]
fn safety_defaults_follow_the_package_edition_and_explicit_levels() {
    let safety = [
        (Rule::BlazeEditionAsCast, Template::BlazeEditionAsCast, 106, "blaze_edition_as_cast"),
        (Rule::UnwrapExpectInProd, Template::UnwrapExpectInProd, 131, "unwrap_expect_in_prod"),
        (Rule::UncheckedIndexInProd, Template::UncheckedIndexInProd, 132, "unchecked_index_in_prod"),
        (Rule::ForbidUnsafeByDefault, Template::ForbidUnsafeByDefault, 133, "forbid_unsafe_by_default"),
        (Rule::NoMacrosInBlazeEdition, Template::NoMacrosInBlazeEdition, 134, "no_macros_in_blaze_edition"),
        (Rule::UnusedNonUnitReturn, Template::UnusedNonUnitReturn, 137, "unused_non_unit_return"),
        (Rule::LegacyVecInBlazeEdition, Template::LegacyVecInBlazeEdition, 138, "legacy_vec_in_blaze_edition"),
        (Rule::GlobImport, Template::GlobImport, 139, "glob_import"),
        (Rule::LegacyEffectAttr, Template::LegacyEffectAttr, 140, "legacy_effect_attr"),
        (Rule::ReversedSyntaxSugar, Template::ReversedSyntaxSugar, 141, "reversed_syntax_sugar"),
        (Rule::AmbiguousPositionalArgs, Template::AmbiguousPositionalArgs, 142, "ambiguous_positional_args"),
        (Rule::UncheckedIntArith, Template::UncheckedIntArith, 143, "unchecked_int_arith"),
        (Rule::LegacyContainerWrapper, Template::LegacyContainerWrapper, 144, "legacy_container_wrapper"),
        (Rule::AsyncAwaitInEdition, Template::AsyncAwaitInEdition, 145, "async_await_in_edition"),
        (Rule::LegacyProofSyntax, Template::LegacyProofSyntax, 146, "legacy_proof_syntax"),
        (Rule::AdHocConstOrSafePrefix, Template::AdHocConstOrSafePrefix, 147, "ad_hoc_const_or_safe_prefix"),
    ];
    for (rule, template, id, short) in safety {
        if id >= 131 {
            let expected = if id >= 145 {
                1
            } else if rule == Rule::AmbiguousPositionalArgs {
                27
            } else if rule == Rule::LegacyContainerWrapper {
                23
            } else if rule == Rule::UncheckedIntArith {
                21
            } else if rule == Rule::UncheckedIndexInProd {
                17
            } else if rule == Rule::LegacyEffectAttr {
                15
            } else if rule == Rule::UnwrapExpectInProd {
                14
            } else if rule == Rule::ForbidUnsafeByDefault {
                13
            } else if rule == Rule::UnusedNonUnitReturn {
                2
            } else {
                12
            };
            assert_eq!(rule.version(), expected, "{short}");
        }
        assert_eq!(rule.id(), id);
        assert_eq!(template.id(), crate::TEMPLATE_BASE + id);
        assert_eq!(template.rule(), rule);
        assert_eq!(rule.lint(), Some(short));
        if id >= 139 {
            assert_eq!(template.kind(), rule.name());
            assert_eq!(Rule::from_lint(short), Some(rule));
            assert_eq!(rule.exempt(), if rule == Rule::UncheckedIntArith { TestBits::ANY } else { TestBits::NONE });
            assert!(RuleSet::SAFETY_MASK.contains(rule));
            assert!(RuleSet::DEFAULT_DENY_MASK.contains(rule));
            assert!(RuleSet::BLAZE_EDITION_ONLY_MASK.contains(rule));
            let attr = fixture_text(format_args!("#![allow(blaze::{short})]"));
            let child = RootMarks::read(&attr).with_blaze_edition(true).inherited().under(RootMarks::NONE);
            assert!(!child.rules(Step::Strict.rules()).runs(rule));
            assert_eq!(child.levels(Step::Strict.levels()).of(rule), Level::Off);
        }
        assert!(!rule.typed());
        for step in [Step::Edition, Step::Strict] {
            assert!(step.rules().runs(rule));
            assert_eq!(step.levels().of(rule), Level::Error);
        }
        for written in ["2015", "2018", "2021", "2024"] {
            let Ok(package) = edition::PackageEdition::of_manifest(written) else { panic!("unknown edition {written}") };
            let marks = RootMarks::NONE.with_blaze_edition(package.is_blaze());
            assert!(!marks.rules(Step::Strict.rules()).runs(rule));
            assert_eq!(marks.levels(Step::Strict.levels()).of(rule), Level::Off);
        }
    }
    for edition in edition::BlazeEdition::ALL {
        let marks = RootMarks::read(edition.crate_attr());
        let base = Step::Rust;
        for rule in [
            Rule::BlazeEditionAsCast, Rule::UnwrapExpectInProd, Rule::UncheckedIndexInProd,
            Rule::ForbidUnsafeByDefault, Rule::PreferExpectOverAllow, Rule::WildcardEnumMatch,
            Rule::NoMacrosInBlazeEdition, Rule::LossyMapErr, Rule::IgnoredFallibleResult, Rule::UnusedNonUnitReturn,
            Rule::LegacyVecInBlazeEdition, Rule::GlobImport, Rule::LegacyEffectAttr, Rule::ReversedSyntaxSugar,
            Rule::AmbiguousPositionalArgs, Rule::UncheckedIntArith, Rule::LegacyContainerWrapper,
            Rule::AsyncAwaitInEdition, Rule::LegacyProofSyntax, Rule::AdHocConstOrSafePrefix,
        ] {
            assert_eq!(marks.rules(base.rules()).runs(rule), !rule.typed());
            assert_eq!(marks.levels(base.levels()).of(rule), Level::Error);
            let Some(name) = rule.lint() else { panic!("missing registered lint") };
            let attr = fixture_text(format_args!(r#"#![expect(blaze::{name}, reason = "generated")]"#));
            let local = marks.inherited().under(RootMarks::read(&attr));
            assert_eq!(local.levels(Step::Strict.levels()).of(rule), Level::Off);
        }
    }
}

#[test]
fn edition_syntax_allows_stop_at_siblings_and_survive_crate_inheritance() {
    for (rule, bit, item, sibling) in [
        (Rule::AsyncAwaitInEdition, 11, "async fn f() { work().await; }", "async fn g() {}"),
        (Rule::LegacyProofSyntax, 12, "pub spec fn f() {}", "spec fn g() {}"),
        (Rule::AdHocConstOrSafePrefix, 13, "pub const fn const_new() {}", "struct SafeUrl;"),
    ] {
        let only = RuleSet::only(&[rule]);
        let Some(name) = rule.lint() else { panic!("unregistered rule") };
        let text = fixture_text(format_args!("#[allow(blaze::{name})] {item} {sibling}"));
        let blaze = FILE.in_blaze_edition();
        for scope in [blaze, Scope { test: TestBits::CFG, ..blaze }] {
            assert!(!found(&only, item, scope).is_empty(), "{item}");
            let remaining = found(&only, &text, scope);
            assert_eq!(remaining.len(), 1, "{text}");
            assert_eq!(remaining.first(), found(&only, sibling, scope).first(), "{text}");
        }
        let inherited = crate::rules::inherited_safety(rule.bit());
        assert_eq!(inherited, FileMarks(1u32 << bit));
        assert!(found(&only, item, blaze.with_marks(inherited)).is_empty(), "{item}");
        let attr = fixture_text(format_args!("#![allow(blaze::{name})]"));
        let root = RootMarks::read(&attr).with_blaze_edition(true);
        for marks in [root, root.inherited().under(RootMarks::NONE)] {
            assert!(!marks.rules(only).runs(rule));
            assert_eq!(marks.levels(Step::Strict.levels()).of(rule), Level::Off);
        }
        for written in ["2018", "2021", "2024"] {
            let Ok(package) = edition::PackageEdition::of_manifest(written) else { panic!("unknown edition {written}") };
            let rust = RootMarks::NONE.with_blaze_edition(package.is_blaze()).scope(FILE);
            assert!(found(&only, item, rust).is_empty(), "{written} {item}");
            assert!(found(&only, sibling, rust).is_empty(), "{written} {sibling}");
        }
    }
}

#[test]
fn blaze_tests_exempt_unchecked_indexing_but_deny_panicking_extraction() {
    let scope = FILE.in_blaze_edition();
    let unwrap = RuleSet::only(&[Rule::UnwrapExpectInProd]);
    let index = RuleSet::only(&[Rule::UncheckedIndexInProd]);
    for call in ["x.unwrap()", "x.expect(msg)", "x.unwrap_err()", "x.expect_err(msg)"] {
        let text = fixture_text(format_args!("fn f() {{ {call}; }}"));
        assert_eq!(found(&unwrap, &text, scope).len(), 1, "{call}");
        let test = Scope::file(TestBits::ATTR, false, false).in_blaze_edition();
        assert_eq!(found(&unwrap, &text, test).len(), 1, "{call}");
        assert!(found(&unwrap, &text, FILE).is_empty());
    }
    assert!(found(&unwrap, "fn f() { unwrap(); x.unwrap_or(0); x.expect_ok(); let f = x.expect; }", scope).is_empty());
    for access in ["s[i]", "s[a..b]", "s[0]"] {
        let text = fixture_text(format_args!("fn f(s: &[u8]) {{ let x = {access}; }}"));
        assert_eq!(found(&index, &text, scope).len(), 1, "{access}");
        assert!(found(&index, &text, FILE).is_empty());
    }
    let both = unwrap.with(Rule::UncheckedIndexInProd);
    let body = "fn f() { let x = s[i].unwrap(); }";
    assert_eq!(found(&both, body, scope).len(), 2);
    // In `blaze-2026.11`+, `UnwrapExpectInProd` denies unwrap/expect everywhere (including tests),
    // while `UncheckedIndexInProd` still exempts test files/attributes/modules.
    assert_eq!(
        found(&both, body, Scope::file(TestBits::CFG, false, false).in_blaze_edition()),
        [("unwrap-expect-in-prod", "unwrap")],
    );
    assert!(found(&index, body, Scope::file(TestBits::CFG, false, false).in_blaze_edition()).is_empty());
    assert!(found(&unwrap, body, Scope::file(TestBits::CFG, false, false)).is_empty());
    for attr in ["#[test]", "#[blaze::test]", "#[cfg(test)]"] {
        let text = fixture_text(format_args!("{attr} {body}"));
        assert_eq!(found(&both, &text, scope), [("unwrap-expect-in-prod", "unwrap")], "{attr}");
        assert!(found(&index, &text, scope).is_empty(), "{attr}");
        assert!(found(&unwrap, &text, FILE).is_empty(), "{attr}");
    }
    let module = fixture_text(format_args!("#[cfg(test)] mod tests {{ {body} }} {body}"));
    assert_eq!(found(&both, &module, scope).len(), 3);
    assert_eq!(found(&index, &module, scope).len(), 1);
    assert_eq!(found(&unwrap, &module, scope).len(), 2);
    let try_from_test = "#[cfg(test)] mod tests { #[test] fn idx(i: usize) { let _ = u32::try_from(i).unwrap(); } }";
    assert_eq!(found(&unwrap, try_from_test, scope), [("unwrap-expect-in-prod", "unwrap")]);
    assert!(found(&unwrap, try_from_test, FILE).is_empty());
}

#[test]
fn safety_defaults_replace_overlapping_legacy_diagnostics_once() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "fn f() { x.unwrap(); y.expect(msg); let z = s[i] as u8; }";
    for scope in [FILE, FILE.in_blaze_edition()] {
        let mut out = Findings::new_in(alloc);
        let Ok(_) = lint(&RuleSet::ALL, &Unit { text, holes: &[], scope }, alloc, &mut out) else { panic!("lint fixture failed") };
        for (template, rust, blaze) in [
            (Template::StopUnwrap, 1, 0),
            (Template::StopExpect, 1, 0),
            (Template::StopIndex, 1, 0),
            (Template::CastToInt, 1, 0),
            (Template::UnwrapExpectInProd, 0, 2),
            (Template::UncheckedIndexInProd, 0, 1),
            (Template::BlazeEditionAsCast, 0, 1),
        ] {
            let count = out.list.iter().filter(|f| f.template == template).count();
            assert_eq!(count, if scope.blaze_edition { blaze } else { rust }, "{template:?}");
        }
    }
}

#[test]
fn unsafe_opt_ins_are_scoped_and_allow_unsafe_is_a_distinct_attribute() {
    let rule = Rule::ForbidUnsafeByDefault;
    let only = RuleSet::only(&[rule]);
    let scope = FILE.in_blaze_edition();
    for text in ["fn f() { unsafe {} }", "unsafe fn f() {}", "unsafe trait T {}", "unsafe impl T for S {}"] {
        assert_eq!(found(&only, text, scope).len(), 1, "{text}");
        assert!(found(&only, text, FILE).is_empty());
    }
    assert!(found(&only, "fn f() { let s = \"unsafe {}\"; /* unsafe fn */ }", scope).is_empty());
    assert!(found(&only, "type Callback = unsafe fn(u32);", scope).is_empty());
    for opt_in in [
        "allow_unsafe", "allow(unsafe_code)", "allow(blaze::forbid_unsafe_by_default)",
        r#"expect(blaze::forbid_unsafe_by_default, reason = "audited")"#,
    ] {
        let root = fixture_text(format_args!("#![{opt_in}]"));
        let marks = RootMarks::read(&root).with_blaze_edition(true);
        assert_eq!(marks.levels(Step::Strict.levels()).of(rule), Level::Off, "{opt_in}");
        let local = fixture_text(format_args!("#[{opt_in}] unsafe fn a() {{}} unsafe fn b() {{}}"));
        assert_eq!(found(&only, &local, scope).len(), 1, "{opt_in}");
    }
    let attr = RuleSet::only(&[Rule::PreferExpectOverAllow]);
    for text in ["#![allow(unsafe_code)]", "#[allow(dead_code)] fn f() {}"] {
        assert_eq!(found(&attr, text, scope).len(), 1);
    }
    for text in ["#![allow_unsafe]", r#"#[expect(dead_code, reason = "generated")] fn f() {}"#] {
        assert!(found(&attr, text, scope).is_empty());
    }
}

#[test]
fn edition_fixes_compose_across_signatures_and_calls() {
    let text = "use bstd::prelude::*;\n#[blaze::expect(block)] fn f(src: ABox<T>, dst: ABox<T>) { f(a, b); f\"ok\"; }\n\
        fn next(len: usize) -> Option<usize> { Some(len + 1) }";
    let expected = "use bstd::prelude::*;\nfn f(src: bstd::cap::Box<T>, dst: bstd::cap::Box<T>) / { block } { f(src: a, dst: b); f\"ok\"; }\n\
        fn next(len: usize) -> Option<usize> { Some(len + 1) }";
    let rules = RuleSet::only(&[
        Rule::GlobImport, Rule::LegacyEffectAttr, Rule::ReversedSyntaxSugar,
        Rule::AmbiguousPositionalArgs, Rule::UncheckedIntArith, Rule::LegacyContainerWrapper,
    ]);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE.in_blaze_edition() };
    let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("combined lint failed") };
    let Ok(fixed) = apply_all(text, &out, alloc) else { panic!("overlapping fixes") };
    assert_eq!(fixed.as_str(), expected);
    let remaining = found(&rules, fixed.as_str(), unit.scope);
    assert_eq!(remaining.len(), 3);
    assert!(remaining.contains(&(Rule::GlobImport.name(), "bstd::prelude::*")));
    assert!(remaining.contains(&(Rule::ReversedSyntaxSugar.name(), "f\"ok\"")));
    assert!(remaining.contains(&(Rule::UncheckedIntArith.name(), "len + 1")));
    with alloc = alloc { fixed.free(); }
}

#[test]
fn qualified_macro_arguments_follow_the_entire_path() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::AmbiguousPositionalArgs;
    let calls = RuleSet::only(&[rule]);
    let text = "fn f(offset: u8, len: u8) {} fn g() { crate::vec![f(1, 2)] }";
    assert_eq!(found(&calls, text, scope), [(rule.name(), "1"), (rule.name(), "2")]);
    let shadowed = fixture_text(format_args!("macro vec() {{}} {text}"));
    assert!(found(&calls, &shadowed, scope).is_empty());

    let safety = RuleSet::only(&[Rule::UnwrapExpectInProd]);
    for path in [
        "core::assert_eq", "core::assert_ne", "std::assert_eq", "std::assert_ne",
        "bstd::test::assert_eq", "bstd::test::assert_ne", "::blaze_std::test::assert_eq",
    ] {
        let text = fixture_text(format_args!(
            "macro assert_eq() {{}} macro assert_ne() {{}} fn g() {{ {path}!(x.unwrap (), y); }}"
        ));
        assert_eq!(found(&safety, &text, scope), [("unwrap-expect-in-prod", "unwrap")], "{path}");
    }
    for text in [
        "fn g() { core::assert!(x.unwrap ()); }",
        "fn g() { core::r#assert!(x.unwrap ()); }",
        "fn g() { std::assert!(x.unwrap ()); }",
        "fn g() { alloc::vec![x.unwrap ()]; }",
        "fn g() { std::vec![x.unwrap ()]; }",
    ] {
        assert_eq!(found(&safety, text, scope), [("unwrap-expect-in-prod", "unwrap")], "{text}");
    }
    for path in ["external::assert", "external::test::assert_eq", "crate::bstd::test::assert_ne", "bstd::test::vec"] {
        let text = fixture_text(format_args!("fn g() {{ {path}!(x.unwrap ()); }}"));
        assert!(found(&safety, &text, scope).is_empty(), "{path}");
    }
    let migrations = RuleSet::only(&[
        Rule::AsyncAwaitInEdition, Rule::LegacyProofSyntax, Rule::AdHocConstOrSafePrefix,
    ]);
    let quoted = "external::assert! { async fn f() { x.await } spec fn g() {} struct SafeUrl; }";
    assert!(found(&migrations, quoted, scope).is_empty());
}

#[test]
fn canonical_library_imports_preserve_evaluated_macro_arguments() {
    let scope = FILE.in_blaze_edition();
    let rules = RuleSet::only(&[Rule::UnwrapExpectInProd]);
    for text in [
        "use ::core as core; fn f(x: Option<bool>) { core::assert!(x.unwrap ()); }",
        "use core; fn f() { core::assert!(x.unwrap ()); }",
        "use ::std as std; fn f() { std::assert!(x.unwrap ()); }",
        "use ::alloc as alloc; fn f() { alloc::vec![x.unwrap ()]; }",
        "use ::bstd as bstd; fn f() { bstd::test::assert_eq!(x.unwrap (), y); }",
        "use ::blaze_std as blaze_std; fn f() { blaze_std::vec![x.unwrap ()]; }",
    ] {
        assert_eq!(found(&rules, text, scope), [("unwrap-expect-in-prod", "unwrap")], "{text}");
    }
    for text in [
        "use other::core; fn f() { core::assert!(x.unwrap ()); }",
        "use other as core; fn f() { core::assert!(x.unwrap ()); }",
        "use ::other::core as core; fn f() { core::assert!(x.unwrap ()); }",
        "struct core; fn f() { core::assert!(x.unwrap ()); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
}

#[test]
fn grouped_imports_resolve_self_and_aliases_against_their_prefix() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    for import in [
        "use ::core::{self};",
        "use core::{self, fmt};",
        "use ::core::{self as core};",
        "use ::core::{self, fmt};",
        "use {core::{fmt::{Debug, Display}, self}, other};",
        "use ::core::{self as std};",
    ] {
        let text = fixture_text(format_args!("{import} fn f() {{ core::assert!(xs[i]); }}"));
        assert_eq!(found(&rules, &text, scope), [(rule.name(), "[i]")], "{import}");
    }
    for text in [
        "use other::core::{self}; fn f() { core::assert!(xs[i]); }",
        "use other::{core}; fn f() { core::assert!(xs[i]); }",
        "use other::{core::{self, fmt}}; fn f() { core::assert!(xs[i]); }",
        "use ::core::{self as std}; fn f() { std::assert!(xs[i]); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
}

#[test]
fn imported_macro_names_are_scoped_to_their_module() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    for text in [
        "use other::assert; fn f() { r#assert!(xs[i]); }",
        "fn f() { assert!(xs[i]); } use other::{nested::{check as r#assert}};",
        "use other::assert::{self}; fn f() { assert!(xs[i]); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
    for text in [
        "use ::core::assert; fn f() { r#assert!(xs[i]); }",
        "use std::{assert}; fn f() { assert!(xs[i]); }",
        "use other::assert; mod m { fn f() { assert!(xs[i]); } }",
        "mod m { use other::assert; } fn f() { assert!(xs[i]); }",
        "use other::assert; fn f() { ::core::assert!(xs[i]); }",
        "#[cfg(any())] mod core {} fn f() { core::assert!(xs[i]); }",
        "#[cfg(false)] pub(crate) type core = u8; fn f() { core::assert!(xs[i]); }",
    ] {
        assert_eq!(found(&rules, text, scope), [(rule.name(), "[i]")], "{text}");
    }
}

#[test]
fn disabled_items_do_not_shadow_evaluated_macros() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    for text in [
        "mod core { #![cfg(any())] } fn f(xs: &[u8], i: usize) { core::assert!(xs[i] > 0); }",
        "mod core { #![doc = \"off\"] #![cfg(false,)] } fn f() { core::assert!(xs[i]); }",
        "#[cfg(any())] fn off() { #[macro_export] macro_rules! assert { ($e:expr) => {}; } }
         fn f(xs: &[u8], i: usize) { assert!(xs[i] > 0); }",
        "#[cfg(any())] proof fn off() { #[macro_export] macro_rules! assert { () => {}; } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(any())] ghost fn off() { #[macro_export] macro_rules! assert { () => {}; } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(any())] comptime fn off() { #[macro_export] macro_rules! assert { () => {}; } }
         fn f() { assert!(xs[i]); }",
        "fn off() { #![cfg(any(),)] #[macro_export] macro_rules! assert { () => {}; } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(false)] pub(crate) unsafe extern \"C\" fn off() { #[macro_export] macro_rules! assert { () => {}; } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(any())] const OFF: () = { #[macro_export] macro_rules! assert { () => {}; } };
         fn f() { assert!(xs[i]); }",
        "#[cfg(false)] static OFF: () = if true {} else { #[macro_export] macro_rules! assert { () => {}; } };
         fn f() { assert!(xs[i]); }",
        "#[cfg(any())] default impl T for S { fn g() { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(false)] unsafe trait T { fn g() { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { { #![cfg(false)] #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] unsafe { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(false)] async move { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(false)] try { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(false)] const { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] 'lbl: { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] 'lbl: loop { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(any())] if c { #[macro_export] macro_rules! assert { () => {}; } }
         else { #[macro_export] macro_rules! format { ($s:literal) => { $s }; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(any())] if c {} else { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { dbg!(#[cfg(false)] if c {} else {
             use other::format;
             #[macro_export] macro_rules! assert { () => {}; }
         }); }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(false)] if c {} else if c { #[macro_export] macro_rules! assert { () => {}; } } else {} }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(any())] if { c } {} else if c {} else if c {}
         else { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(any())] while c { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] while p == q as &out { pos: f32, ..R } { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] while p == q as fn() -> Option<u8> { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] while p == q as fn() -> &'static dyn Fn() -> Option<u8> { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(out: &mut u8) { #[cfg(any())] while p == q as fn() -> Option<u8> {
            #[macro_export] macro_rules! assert { () => {}; }
         } *out = 1; } fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] while p == q as fn() -> ! { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(out: &mut u8) { #[cfg(any())] while p == q as fn() -> ! {
            #[macro_export] macro_rules! assert { () => {}; }
         } *out = 1; } fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(false)] 'lbl: while c { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] for steps in 0..'bound: { break 'bound 100 } { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(xs: &[u8]) { #[cfg(any())] for _ in xs { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(xs: &[u8]) { #[cfg(false)] 'lbl: for _ in xs { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E) { #[cfg(any())] if let E::A { .. } | E::B { .. } = x { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E) { #[cfg(any())] while let E::A { .. } = x { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] while let Some(_) = &mut { next() } { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E, y: E) { #[cfg(any())] if let E::A { .. } = x && let E::B { .. } = y {
             #[macro_export] macro_rules! assert { () => {}; }
         } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] let _x = { #[macro_export] macro_rules! assert { () => {}; } }; }
         fn f() { assert!(xs[i]); }",
        "fn g(y: Option<u8>) { #[cfg(any())] let Some(_x) = y else { #[macro_export] macro_rules! assert { () => {}; } return; }; }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] loop { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: u8) { #[cfg(any())] match x { _ => { #[macro_export] macro_rules! assert { () => {}; } } } }
         fn f() { assert!(xs[i]); }",
        r#"#[cfg(any())] pub fn off() { #[macro_export] macro_rules! format { ($s:literal) => { $s }; } }
           fn f() { r.map_err(|e| format!("{e} {}", xs[i])) }"#,
    ] {
        assert_eq!(found(&rules, text, scope), [(rule.name(), "[i]")], "{text}");
    }
    for text in [
        "mod core { #![cfg(all())] } fn f() { core::assert!(xs[i]); }",
        "#[cfg(any())] static OFF: u8 = 0; mod core {} fn f() { core::assert!(xs[i]); }",
        "#[cfg(all())] proof fn on() { #[macro_export] macro_rules! assert { ($e:expr) => {}; } }
         fn f() { assert!(xs[i]); }",
        "#[cfg(all())] ghost fn on() { #[macro_export] macro_rules! assert { ($e:expr) => {}; } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(all())] if c {} else if c {} else { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(all())] 'lbl: while c { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(xs: &[u8]) { #[cfg(all())] 'lbl: for _ in xs { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E) { #[cfg(all())] if let E::A { .. } | E::B { .. } = x { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E) { #[cfg(all())] while let E::A { .. } = x { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: E, y: E) { #[cfg(all())] if let E::A { .. } = x && let E::B { .. } = y {
             #[macro_export] macro_rules! assert { () => {}; }
         } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(all())] let _x = { #[macro_export] macro_rules! assert { () => {}; } }; }
         fn f() { assert!(xs[i]); }",
        "fn g(y: Option<u8>) { #[cfg(all())] let Some(_x) = y else { #[macro_export] macro_rules! assert { () => {}; } return; }; }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(all())] loop { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g(x: u8) { #[cfg(all())] match x { _ => { #[macro_export] macro_rules! assert { () => {}; } } } }
         fn f() { assert!(xs[i]); }",
        "fn g(c: bool) { #[cfg(false)] if c {} else {}
         { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] for _ in 0.. { tick() } { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(any())] for _ in 0..={ n } { #[macro_export] macro_rules! assert { () => {}; } } }
         fn f() { assert!(xs[i]); }",
        "fn g() { #[cfg(all())] unsafe { #[macro_export] macro_rules! assert { ($e:expr) => {}; } } }
         fn f() { assert!(xs[i]); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
}

#[test]
fn imported_macros_require_an_evaluated_leaf_and_visible_library_root() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    for text in [
        "use core::stringify as assert; fn f() { assert!(xs[i]); }",
        "use ::core::{stringify as r#assert}; fn f() { r#assert!(xs[i]); }",
        "use other::foo as assert; fn f() { assert!(xs[i]); }",
        "mod core {} use core::assert; fn f() { assert!(xs[i]); }",
        "use core::assert; mod core {} fn f() { assert!(xs[i]); }",
        "fn f() { use core::assert; assert!(xs[i]); } mod core {}",
        "extern crate other as core; use ::core::assert; fn f() { assert!(xs[i]); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
    for text in [
        "use core::assert; fn f() { assert!(xs[i]); }",
        "mod core {} use ::core::assert as assert; fn f() { assert!(xs[i]); }",
        "mod core {} mod m { use core::{assert}; fn f() { assert!(xs[i]); } }",
        "use std::vec; fn f() { vec![xs[i]]; }",
    ] {
        assert_eq!(found(&rules, text, scope), [(rule.name(), "[i]")], "{text}");
    }
}

#[test]
fn import_depth_cap_skips_only_the_excess_group() {
    let mut src = fixture_text(format_args!("use other::"));
    for _ in 0..128 {
        assert_eq!(src.write_str("{"), Ok(()));
    }
    assert_eq!(src.write_str("{assert}, vec"), Ok(()));
    for _ in 0..128 {
        assert_eq!(src.write_str("}"), Ok(()));
    }
    assert_eq!(src.write_str("; fn f() { assert!(xs[i]); vec![xs[j]]; }"), Ok(()));
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    assert_eq!(found(&rules, &src, FILE.in_blaze_edition()), [(rule.name(), "[i]")]);
}

#[test]
fn nested_imports_restore_the_outer_macro_prefix() {
    let mut src = fixture_text(format_args!("use other::{{"));
    for _ in 0..65 {
        assert_eq!(src.write_str("{"), Ok(()));
    }
    assert_eq!(src.write_str("assert"), Ok(()));
    for _ in 0..65 {
        assert_eq!(src.write_str("}"), Ok(()));
    }
    assert_eq!(src.write_str(", vec}; fn f() { assert!(xs[i]); vec![xs[j]]; core::assert!(xs[k]); }"), Ok(()));
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    assert_eq!(found(&rules, &src, FILE.in_blaze_edition()), [(rule.name(), "[k]")]);
}

#[test]
fn extern_crate_aliases_shadow_library_roots() {
    let scope = FILE.in_blaze_edition();
    let rule = Rule::UncheckedIndexInProd;
    let rules = RuleSet::only(&[rule]);
    for text in [
        "extern crate other as core; fn f() { core::assert!(xs[i]); }",
        "extern crate other as core; fn f() { ::core::assert!(xs[i]); }",
        "extern crate other as core; mod m { fn f() { core::assert!(xs[i]); } }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
    for text in [
        "extern crate core; fn f() { core::assert!(xs[i]); }",
        "extern crate core as core; fn f() { core::assert!(xs[i]); }",
        "mod m { extern crate other as core; fn f() { ::core::assert!(xs[i]); } }",
        "mod m { extern crate other as core; fn f() { core::assert!(xs[j]); } }
         fn g() { core::assert!(xs[i]); }",
    ] {
        assert_eq!(found(&rules, text, scope), [(rule.name(), "[i]")], "{text}");
    }
}

#[test]
fn library_macro_roots_respect_module_and_import_scope() {
    let scope = FILE.in_blaze_edition();
    let rules = RuleSet::only(&[Rule::UnwrapExpectInProd]);
    for text in [
        "extern crate other as bstd; mod m { fn f() { ::bstd::vec![x.unwrap ()]; } }",
        "mod core { macro assert() {} } fn f() { core::assert!(x.unwrap ()); }",
        "fn f() { std::r#assert!(x.unwrap ()); } mod r#std {}",
        "use crate::other::alloc; fn f() { alloc::vec![x.unwrap ()]; }",
        "use crate::other::{bstd, foo}; fn f() { bstd::test::assert_eq!(x.unwrap (), y); }",
        "use crate::other::blaze_std::{self}; fn f() { blaze_std::vec![x.unwrap ()]; }",
        "macro r#assert() {} fn f() { assert!(x.unwrap ()); r#assert!(x.unwrap ()); }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
    for text in [
        "mod core { macro assert() {} } fn f() { ::core::assert!(x.unwrap ()); }",
        "use crate::other::bstd; fn f() { ::bstd::vec![x.unwrap ()]; }",
        "mod core {} mod child { fn f() { core::assert!(x.unwrap ()); } }",
        "fn f() { { use crate::core; core::assert!(x.unwrap ()); } core::assert!(x.unwrap ()); }",
        "use core::fmt; fn f() { core::assert!(x.unwrap ()); }",
    ] {
        assert_eq!(found(&rules, text, scope), [("unwrap-expect-in-prod", "unwrap")], "{text}");
    }
}

#[test]
fn local_matchers_respect_scope_and_library_roots() {
    let scope = FILE.in_blaze_edition();
    let rules = RuleSet::only(&[Rule::UnwrapExpectInProd]);
    for text in [
        "macro_rules ! vec { () => {} } fn f(x: Option<u8>) { std::vec![x.unwrap ()]; }",
        "macro_rules ! vec { () => {} } fn f(x: Option<u8>) { alloc::vec![x.unwrap ()]; }",
        "macro_rules ! vec { () => {} } fn f() { ::bstd::vec![x.unwrap ()]; }",
        "macro_rules ! vec { () => {} } fn f() { blaze_std::vec![x.unwrap ()]; }",
        "macro_rules ! assert { () => {} } fn f(x: Option<bool>) { core::assert!(x.unwrap ()); }",
        "fn f() { vec! { macro_rules ! assert { () => {} } } assert!(x.unwrap ()); }",
        "fn f() { vec! { macro_rules ! assert { () => {} } assert!(x.unwrap ()); } }",
        "fn f() { vec![macro_rules ! assert { () => {} }]; assert!(x.unwrap ()); }",
        "fn f() { vec!(macro assert() {}); assert!(x.unwrap ()); }",
        "mod other { macro_rules ! vec { () => {} } } fn f(x: Option<u8>) { vec![x.unwrap ()]; }",
        "fn a() { macro_rules ! vec { ($e:expr) => {} } } fn b() { vec![x.unwrap ()]; }",
        "fn a() { macro vec($e:expr) {} } fn b() { vec![x.unwrap ()]; }",
        "fn a() { vec![x.unwrap ()]; macro_rules ! vec { ($e:expr) => {} } }",
        "fn a() { { macro vec($e:expr) {} vec![x.unwrap ()]; } vec![x.unwrap ()]; }",
    ] {
        assert_eq!(found(&rules, text, scope), [("unwrap-expect-in-prod", "unwrap")], "{text}");
    }
    for text in [
        "macro_rules ! vec { ($e:expr) => {} } fn f(x: Option<u8>) { vec![x.unwrap ()]; }",
        "macro_rules ! vec { () => {} } fn f() { self::vec![x.unwrap ()]; }",
        "macro_rules ! vec { () => {} } mod child { fn f() { super::vec![x.unwrap ()]; } }",
        "macro_rules ! vec { () => {} } fn f() { crate::std::vec![x.unwrap ()]; }",
        "fn a() { macro_rules ! vec { ($e:expr) => {} } vec![x.unwrap ()]; }",
        "macro_rules ! vec { ($e:expr) => {} } mod child { fn f() { vec![x.unwrap ()]; } }",
        "#[macro_use] mod defs { macro_rules ! vec { ($e:expr) => {} } }
         mod child { fn f() { vec![x.unwrap ()]; } }",
    ] {
        assert!(found(&rules, text, scope).is_empty(), "{text}");
    }
    let effects = RuleSet::only(&[Rule::LegacyEffectAttr]);
    for text in [
        "macro_rules ! vec { () => {} } fn f() { crate::vec![#[blaze::pure] fn g() {}]; }",
        "mod m { #[macro_export] macro_rules ! vec { ($($t:tt)*) => {}; } }
         fn f() { crate::vec![#[blaze::pure] fn g() {}]; }",
    ] {
        assert!(found(&effects, text, scope).is_empty(), "{text}");
    }
}

#[test]
fn effect_rows_before_contracts_and_capabilities_preserve_parameter_scope() {
    let scope = FILE.in_blaze_edition();
    let rules = RuleSet::only(&[Rule::AmbiguousPositionalArgs]);
    for header in ["/ { block } requires(true)", "! { block } ensures(true)", "/ { block } using { alloc }"] {
        // Only the call outside f resolves to the named declaration of g.
        let text = fixture_text(format_args!(
            "fn g(offset: u8, len: u8) {{}} fn f(g: fn(u8, u8)) {header} {{ g(1, 2); }} fn h() {{ g(3, 4); }}"
        ));
        let kind = Rule::AmbiguousPositionalArgs.name();
        assert_eq!(found(&rules, &text, scope), [(kind, "3"), (kind, "4")], "{header}");
    }
}

#[test]
fn generic_effect_row_fix_preserves_arithmetic_diagnostics() {
    let text = "fn f(len: usize) -> Option<usize> ! { block } { Some(len + 1) }\n\
        fn stop(len: usize) -> ! { consume(len + 1); loop {} }";
    let expected = "fn f(len: usize) -> Option<usize> / { block } { Some(len + 1) }\n\
        fn stop(len: usize) -> ! { consume(len + 1); loop {} }";
    let rules = RuleSet::only(&[Rule::LegacyEffectAttr, Rule::UncheckedIntArith]);
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE.in_blaze_edition() };
    let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("combined lint failed") };
    let Ok(fixed) = apply_all(text, &out, alloc) else { panic!("overlapping fixes") };
    assert_eq!(fixed.as_str(), expected);
    assert_eq!(found(&rules, fixed.as_str(), unit.scope), [(Rule::UncheckedIntArith.name(), "len + 1"); 2]);
    with alloc = alloc { fixed.free(); }
}

#[test]
fn inherited_suppressions_cover_unit_local_syntax() {
    // These checks require syntax or a signature that the item splitter may not retain.
    let scope = FILE.in_blaze_edition();
    for (rule, text) in [
        (Rule::ReversedSyntaxSugar, "fn f() { return .Ready; }"),
        (Rule::AmbiguousPositionalArgs, "fn f(offset: u32, len: u32) {} fn g() { f(1, 2); }"),
    ] {
        let rules = RuleSet::only(&[rule]);
        assert!(!found(&rules, text, scope).is_empty());
        let inherited = crate::rules::inherited_safety(rule.bit());
        assert!(found(&rules, text, scope.with_marks(inherited)).is_empty());
    }
}

#[test]
fn safety_findings_and_suppressions_survive_item_partitioning() {
    let scope = FILE.in_blaze_edition();
    let alloc = blaze_own::testing::heap().alloc();
    for (template, child) in [
        (Template::BlazeEditionAsCast, "fn f() { let x = n as u8; }"),
        (Template::UnwrapExpectInProd, "fn f() { x.unwrap_err(); }"),
        (Template::UncheckedIndexInProd, "fn f() { let x = s[i]; }"),
        (Template::ForbidUnsafeByDefault, "unsafe fn f() {}"),
        (Template::NoMacrosInBlazeEdition, "#[proc_macro] pub fn f() {}"),
        (Template::LossyMapErr, "fn f() { x.map_err(|_: E| Other) }"),
        (Template::IgnoredFallibleResult, "fn f() { let _ = file.flush(); }"),
        (Template::UnusedNonUnitReturn, "fn f() { core::option::Option::Some(42); }"),
        (Template::LegacyVecInBlazeEdition, "struct Rows { values: FrameVec<u8> }"),
        (Template::GlobImport, "use super::*;"),
        (Template::GlobImport, "use bstd::prelude::*;"),
        (Template::LegacyEffectAttr, "#[blaze::pure] fn f() {}"),
        (Template::UncheckedIntArith, "fn f(len: usize) -> usize { len + 1 }"),
        (Template::LegacyContainerWrapper, "struct Rows { values: CapVec<u8> }"),
        (Template::AsyncAwaitInEdition, "async fn f() {}"),
        (Template::LegacyProofSyntax, "spec fn f() {}"),
        (Template::AdHocConstOrSafePrefix, "struct SafeUrl;"),
        (Template::PreferExpectOverAllow, "#[allow(dead_code)] fn f() {}"),
    ] {
        let text = fixture_text(format_args!("mod m {{ {child} }}"));
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text: &text, holes: &[], scope };
        let Ok(_) = lint(&RuleSet::only(&[template.rule()]), &unit, alloc, &mut out) else { panic!("lint fixture failed") };
        assert_eq!(out.list.len(), 1, "{child}");
        let range = out.list[0].range;
        with alloc = alloc {
            assert_partitioned_findings(&text, scope, template, &[(template, range.start, range.end)]);
            let Some(name) = template.rule().lint() else { panic!("unregistered rule") };
            let suppressed = fixture_text(format_args!(r#"#[expect(blaze::{name}, reason = "generated")] {text}"#));
            assert_partitioned_findings(&suppressed, scope, template, &[]);
        }
    }
}

#[test]
fn legacy_vec_matches_exact_names_only_outside_blaze_own() {
    let rule = Rule::LegacyVecInBlazeEdition;
    let only = RuleSet::only(&[rule]);
    let blaze = FILE.in_blaze_edition();
    let own = blaze.with_file_facts(OwnHeads::NONE, statics_of_path("crates/blaze-own/src/lib.rs"));
    for name in [
        "UnmanagedVec", "UnmanagedVecIdx", "FrameVec", "FrameVecIdx", "RegionVec", "AVec", "BVec",
        "FrameDeque", "FrameLists", "FrameBuckets", "UnmanagedBuckets", "UnmanagedBitCol",
        "FrameBitCol", "FrameBytes", "FrameTexts", "FrameSoa", "FrameBox",
    ] {
        let text = fixture_text(format_args!("use legacy::{name};"));
        assert_eq!(found(&only, &text, blaze), [(rule.name(), name)]);
        assert!(found(&only, &text, FILE).is_empty(), "{name}");
        assert!(found(&only, &text, own).is_empty(), "{name}");
    }
    let implementation = "struct FrameVec; impl FrameVec { fn new() -> FrameVec { FrameVec } }";
    assert!(found(&only, implementation, own).is_empty());
    assert_eq!(found(&only, implementation, blaze).len(), 3);
    for text in [
        "struct AVec; enum BVec {} type FrameVec = Vec<u8>; trait FrameBox {} fn FrameBytes() {} mod FrameSoa {}",
        "fn f(x: T) { x.FrameVec; x.UnmanagedVec(); }",
        "use cap::{Vec, BrandedVec}; type List = cap::Vec<u8>; use api::{FrameVector, UnmanagedSlice};",
        r#"#[attr(FrameVec)] fn f() { /* AVec */ let s = "FrameBox"; } // UnmanagedVec"#,
    ] {
        assert!(found(&only, text, blaze).is_empty(), "{text}");
    }
    for level in ["allow", "expect"] {
        let text = fixture_text(format_args!(
            "#[{level}(blaze::legacy_vec_in_blaze_edition)] fn a(x: AVec<u8>) {{}} fn b(x: BVec<u8>) {{}}"
        ));
        assert_eq!(found(&only, &text, blaze), [(rule.name(), "BVec")]);
    }
    let both = only.with(Rule::DuplicateContainer);
    let import = "use legacy::FrameVec;";
    let duplicate = [(Rule::DuplicateContainer.name(), "FrameVec")];
    assert_eq!(found(&both, import, blaze), [(rule.name(), "FrameVec")]);
    assert_eq!(found(&both, import, FILE), duplicate);
    assert_eq!(found(&RuleSet::only(&[Rule::DuplicateContainer]), import, FILE), duplicate);
    for level in ["allow", "expect"] {
        let root = fixture_text(format_args!(
            "#![{level}(blaze::legacy_vec_in_blaze_edition)]\n#![deny(blaze::duplicate_container)]"
        ));
        let child = RootMarks::read(&root).with_blaze_edition(true).inherited().under(RootMarks::NONE);
        assert_eq!(found(&child.rules(Step::Rust.rules()), import, child.scope(FILE)), duplicate);
    }
}

#[test]
fn macro_policy_tracks_the_package_macro_default() {
    let rule = Rule::NoMacrosInBlazeEdition;
    for written in ["2015", "2018", "2021", "2024", "blaze-2026.11", "blaze-2027"] {
        let Ok(package) = edition::PackageEdition::of_manifest(written) else { panic!("unknown edition {written}") };
        let marks = RootMarks::NONE.with_blaze_edition(package.is_blaze());
        let rules = marks.rules(Step::Rust.rules());
        assert_eq!(rules.macro_policy(package.is_blaze()), package.denies_macros(), "{written}");
        assert_eq!(marks.levels(Step::Rust.levels()).of(rule) == Level::Error, package.denies_macros(), "{written}");
    }
    assert_eq!(RuleSet::only(&[rule]).macro_policy(true), edition::BlazeEdition::LATEST.denies_macros());
    assert!(!RuleSet::only(&[]).macro_policy(true));
}

#[test]
fn macro_policy_owns_definitions_once_and_leaves_imports_to_the_gate() {
    let blaze = FILE.in_blaze_edition();
    let policy = Rule::NoMacrosInBlazeEdition;
    let only = RuleSet::only(&[policy]);
    let combined = only.with(Rule::BlazeEditionMacroRules).with(Rule::BlazeEditionProcMacro)
        .with(Rule::ProcMacroDef).with(Rule::ProcMacroFnLike);
    let root = RootMarks::read("#![allow(blaze::no_macros_in_blaze_edition)]").with_blaze_edition(true);
    assert_eq!(root.levels(Step::Strict.levels()).of(policy), Level::Off);
    for text in [
        "macro_rules! m { () => {} }",
        "#[proc_macro] pub fn m() {}",
        "#[proc_macro_attribute] pub fn m() {}",
        "#[proc_macro_derive(M)] pub fn m() {}",
        "#[cfg_attr(feature = \"a\", proc_macro)] pub fn m() {}",
    ] {
        assert!(found(&only, text, FILE).is_empty());
        let hits = found(&combined, text, blaze);
        assert_eq!(hits.len(), 1, "{text}");
        assert_eq!(hits[0].0, policy.name());
        let allowed = fixture_text(format_args!("#[allow(blaze::no_macros_in_blaze_edition)] {text}"));
        assert!(found(&only, &allowed, blaze).is_empty(), "{text}");
        let gate = if text.starts_with('#') { Rule::BlazeEditionProcMacro } else { Rule::BlazeEditionMacroRules };
        for gated in [found(&combined, &allowed, blaze), found(&root.rules(combined), text, root.scope(FILE))] {
            assert_eq!(gated.len(), 1, "{text}");
            assert_eq!(gated[0].0, gate.name(), "{text}");
        }
    }
    let quoted = "quote! { macro_rules! m {} #[proc_macro] fn g() { x.map_err(|_| Oops) } }";
    assert!(found(&combined, quoted, blaze).is_empty());
    assert!(found(&RuleSet::only(&Rule::BLAZE_EDITION), quoted, blaze).is_empty());
    none(Rule::SwallowedErrorCause, &[quoted]);
    assert!(found(&only, "#[blaze::reflect] struct S; m!();", blaze).is_empty());
    assert_eq!(found(&combined, "use proc_macro::TokenStream;", blaze).len(), 1);
    assert_eq!(Rule::ProcMacroFnLike.id(), 115);
    assert_eq!(Template::ProcMacroFnLike.id(), crate::TEMPLATE_BASE + 115);
    assert_eq!(Template::ProcMacroFnLike.rule(), Rule::ProcMacroFnLike);
    let marks = RootMarks::read("#![allow(blaze::lossy_map_err)] #![deny(blaze::proc_macro_fn_like)]");
    let levels = marks.levels(Step::Strict.levels());
    assert_eq!(levels.of(Rule::LossyMapErr), Level::Off);
    assert_eq!(levels.of(Rule::ProcMacroFnLike), Level::Error);
    assert!(marks.rules(Step::Rust.rules()).runs(Rule::ProcMacroFnLike));
    assert_eq!(kinds(Rule::ProcMacroFnLike, "#[proc_macro] pub fn m() {}"), ["proc-macro-fn-like"]);
    none(Rule::ProcMacroFnLike, &["#[proc_macro_derive(M)] pub fn m() {}"]);
    for (rules, scope, name) in [
        (only, blaze, "no_macros_in_blaze_edition"),
        (RuleSet::only(&[Rule::ProcMacroFnLike]), FILE, "proc_macro_fn_like"),
    ] {
        for attrs in [
            fixture_text(format_args!("#[proc_macro] #[allow(blaze::{name})]")),
            fixture_text(format_args!("#[allow(blaze::{name})] #[proc_macro]")),
        ] {
            let text = fixture_text(format_args!("{attrs} pub fn hidden() {{}} #[proc_macro] pub fn visible() {{}}"));
            assert_eq!(found(&rules, &text, scope).len(), 1, "{text}");
            let hidden = fixture_text(format_args!("{attrs} pub fn hidden() {{}}"));
            assert!(found(&rules, &hidden, scope).is_empty(), "{hidden}");
        }
    }
}

#[test]
fn error_defaults_are_production_only_in_both_package_families() {
    assert_eq!(Rule::IgnoredFallibleResult.version(), 12);
    for (rule, id, expr) in [
        (Rule::LossyMapErr, 135, "r.map_err(|_: E| Other);"),
        (Rule::IgnoredFallibleResult, 136, "let _ = w.write_all(bytes);"),
    ] {
        assert_eq!(rule.id(), id);
        for step in [Step::Edition, Step::Strict] {
            assert!(step.rules().runs(rule));
            assert_eq!(step.levels().of(rule), Level::Error);
        }
        let only = RuleSet::only(&[rule]);
        for scope in [FILE, FILE.in_blaze_edition()] {
            let body = fixture_text(format_args!("fn f() {{ {expr} }}"));
            assert_eq!(found(&only, &body, scope).len(), 1);
            for attr in ["test", "cfg(test)"] {
                let test = fixture_text(format_args!("#[{attr}] {body}"));
                assert!(found(&only, &test, scope).is_empty());
            }
            let quoted = fixture_text(format_args!("fn f() {{ stringify!({expr}); }}"));
            assert!(found(&only, &quoted, scope).is_empty());
        }
    }
}

#[test]
fn unused_returns_require_statement_boundaries_and_known_values() {
    let only = RuleSet::only(&[Rule::UnusedNonUnitReturn]);
    let blaze = FILE.in_blaze_edition();
    let body = "fn f() { 42; true; [1, 2]; core::result::Result::Ok(()); std::fs::write(p, b); }";
    assert_eq!(found(&only, body, blaze).len(), 5);
    assert!(found(&only, body, FILE).is_empty());
    for expr in ["((42))", "(1,)", "(1, 2)", "(a,b)", "(std::fs::read(p))"] {
        let text = fixture_text(format_args!("fn f() {{ {expr}; }}"));
        assert_eq!(found(&only, &text, blaze), [("unused-non-unit-return", expr)], "{text}");
    }
    for text in [
        "fn f() { (()); (side_effect()); (1 + side_effect()); }",
        "fn f() { (generic::<A,B>()); side_effect(1,); }",
        "fn f() -> i32 { let x = match n { 1 => 2, _ => 3 }; if ready { 4 } else { 5 } }",
        "fn f() { let a = || 42; let b = || { 42 }; let c = |n| match n { 1 => 2, _ => 3 }; }",
        "fn f() -> i32 { loop { break 42; } }",
        "fn f() -> i32 { 42 }",
        "fn f() { (); write(); x.push(1); side_effect(); if ready { return; } }",
        "fn f() { let _ = 1; x = false; return 42; }",
        "fn f() { log!(42); quote! { 1; true; } loop { break; } }",
        "fn f() { let x = [1; 4]; match x { _ => () }; }",
        "#[test] fn f() { 42; }",
        "#[cfg(test)] mod tests { fn f() { 42; } }",
        "#[allow(blaze::unused_non_unit_return)] fn f() { 42; }",
    ] {
        assert!(found(&only, text, blaze).is_empty(), "{text}");
    }
}
