//! Exercise syntax, prevention rules and hostile input through the public item pass.

#![no_std]
#![forbid(unsafe_code)]

use blaze_lint::{Findings, RootMarks, Rule, RuleSet, Scope, Span, Step, TestBits, Unit, lint};

const CAPACITY: Rule = Rule::UnboundedWithCapacity;
const STAGE0: Rule = Rule::Stage0UnsupportedStd;
const ORDER: Rule = Rule::UnorderedMapIterInCodegen;
const RULES: [Rule; 3] = [CAPACITY, STAGE0, ORDER];
const FILE: Scope = Scope::file(TestBits::NONE, false, false);

#[test]
fn reflection_and_comptime_leave_edition_and_proof_checks_active() {
    let src = "
        #[blaze::linear] #[blaze::reflect] pub(crate) struct StreamHandle;
        #[blaze::reflect] struct SocketHandle;
        #[blaze::verified_by(verify)] #[derive(Clone)] #[blaze::reflect]
        struct VerifiedHeader { pub size: u32 }
        #[blaze::reflect] struct Data { pub size: u32 }
        comptime fn schema(comptime T: type) -> type using alloc: Alloc<'_> {
            inline for f in fields { f |> std::mem::forget; }
            T
        }
        fn read(bytes: [u8; 4]) {
            bytes |> u32::from_le_bytes;
            x.match { VerifiedHeader { size } => consume(size), _ => {} }
            x |> Pin::new_unchecked;
        }
        impl core::ops::Deref for Data {}
    ";
    for rule in [Rule::BlazeEditionMacroRules, Rule::BlazeEditionProcMacro, Rule::ProcMacroDef] {
        blaze_spans(rule, src, &[]);
    }
    blaze_spans(Rule::NonLinearTransfer, src, &["struct SocketHandle"]);
    blaze_spans(Rule::VerifiedByConstruction, src, &["pub"]);
    blaze_spans(Rule::Ambient, src, &["std"]);
    blaze_spans(Rule::BlazeEditionForget, src, &["std::mem::forget"]);
    blaze_spans(Rule::ManualWireCodec, src, &["u32::from_le_bytes"]);
    blaze_spans(Rule::BlazeEditionManualFuture, src, &["Pin::new_unchecked"]);
    blaze_spans(Rule::BlazeEditionDerefImpl, src, &["impl core::ops::Deref"]);
}

#[test]
fn stacked_attributes_stop_at_their_own_target() {
    blaze_spans(Rule::ConstantTime, "
        mod m { #![blaze::constant_time] #![blaze::constant_time] fn a() { x / y } }
        #[blaze::constant_time] #[blaze::reflect] #[blaze::constant_time]
        fn b() using alloc: Alloc<'_> { x % y }
        fn c() { x / y }
    ", &["/", "%"]);
    blaze_spans(Rule::UnprovenUnsafe, r#"
        fn f() {
            #[blaze::trust(unsafe, reason = "validated by caller")] #[cold]
            let x = value.match { A => unsafe { g() }, _ => h() };
            unsafe { next() }
        }
    "#, &["unsafe"]);
    blaze_spans(Rule::NoExpectTooManyArgs, "
        #[allow(too_many_arguments)] #[expect(too_many_arguments)] #[test] fn t() {}
        #[allow(too_many_arguments)] #[cold] #[expect(too_many_arguments)] fn f() {}
    ", &["#[allow(too_many_arguments)]", "#[expect(too_many_arguments)]"]);
}

#[test]
fn deep_and_incomplete_token_streams_reach_the_end_of_the_item_pass() {
    const DEPTH: usize = 2048;
    let heap = blaze_own::testing::heap().alloc();
    with alloc = heap {
        for (prefix, open, middle, close, suffix) in [
            ("fn f() { ", "{", "x", "}", " }"),
            ("fn f() { ", "x.match { _ => ", "x", " }", " }"),
            ("fn f() { ", "x |> ", "f", "", " }"),
            ("fn f() { ", "a < ", "b", "", " }"),
            ("fn f() { ", "a | ", "b", "", " }"),
            ("fn f() { m!", "([", "x", "])", "; }"),
            ("#[a", "(b", "", ")", "] fn f() {}"),
            ("type T = ", "Foo<", "u8", ">", ";"),
            ("fn f() { ", "loop {", "break", "}", " }"),
            ("", "#[blaze::constant_time] ", "fn f() { x / y }", "", ""),
            ("", "#[allow(too_many_arguments)] ", "#[test] fn t() {}", "", ""),
            ("fn f() { use a; ", "{ ( [", "x |", "", ""),
        ] {
            let mut source = blaze_own::cap::String::new();
            source.push_str(prefix);
            for _ in 0..DEPTH {
                source.push_str(open);
            }
            source.push_str(middle);
            for _ in 0..DEPTH {
                source.push_str(close);
            }
            source.push_str(suffix);
            let mut out = Findings::new_in(heap);
            let unit = Unit { text: source.as_str(), holes: &[], scope: FILE.in_blaze_edition() };
            let result = lint(&RuleSet::ALL, &unit, heap, &mut out);
            assert!(result.is_ok_and(|done| done.tokens >= 2048), "deep {open}");
            assert!(out.list.iter().all(|f| {
                let span = f.range;
                span.start <= span.end && u32::try_from(span.of(unit.text).len()) == Ok(span.len())
            }));
            if open == "{" {
                // The file-wide enum pass has its own explicit nesting limit.
                source.push_str(" enum E { A, B, C }");
                assert!(matches!(blaze_lint::Variants::gather(source.as_str(), heap),
                    Err(blaze_lint::LintError::Capped { what: "bracket nesting in one file", .. })));
            }
            source.free();
        }
    }
}

#[track_caller]
fn linted<T>(result: Result<T, blaze_lint::LintError>) -> T {
    match result {
        Ok(pass) => pass,
        Err(error) => panic!("lint fixture failed: {error:?}"),
    }
}

fn expect(rule: Rule, text: &str, count: usize) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE };
    linted(lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out));
    assert_eq!(out.list.len(), count, "{rule:?} in {text}");
    assert!(out.list.iter().all(|f| f.rule() == rule && !f.range.of(text).is_empty()));
}

fn blaze_spans(rule: Rule, text: &str, expected: &[&str]) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = Findings::new_in(alloc);
    let unit = Unit { text, holes: &[], scope: FILE.in_blaze_edition() };
    linted(lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out));
    assert_eq!(out.list.len(), expected.len(), "{rule:?} in {text}");
    for (hit, &span) in out.list.iter().zip(expected) {
        assert_eq!(hit.rule(), rule);
        assert_eq!(hit.range.of(text), span, "{rule:?} in {text}");
    }
}

#[test]
fn compile_time_regions_suspend_runtime_work_and_restore_it_at_item_boundaries() {
    let text = "#[blaze::reflect] pub const comptime fn schema(comptime T: type) -> type
        using { cap: Custom } where const { true } {
            loop { x.clone(); Vec::new(); thread::sleep(d); break; }
            fn runtime() { loop { y.clone(); Box::new(x); thread::spawn(f); break; } }
            T
        }
        fn next() using alloc: Alloc<'_> {
            loop {
                comptime { { z.clone(); Vec::new(); thread::sleep(d); } }
                r.clone(); String::new(); thread::sleep(d); break;
            }
        }";
    blaze_spans(Rule::CloneInLoop, text, &[".clone()", ".clone()"]);
    blaze_spans(Rule::Clones, text, &["clone()", "clone()"]);
    blaze_spans(Rule::AmbientHeap, text, &["Box::new", "String::new"]);
    blaze_spans(Rule::BlockingOnPool, text, &["thread::spawn", "thread::sleep"]);
    let generics = "comptime fn a() -> T<{1}> { loop { x.clone(); } }
        comptime fn b() -> T<A, { if c { 1 } else { 2 } }> { loop { x.clone(); } }
        fn c<A>() where A: Trait, { loop { runtime.clone(); } }";
    blaze_spans(Rule::CloneInLoop, generics, &[".clone()"]);
}

#[test]
fn direct_and_qualified_pipe_targets_are_calls() {
    let text = "fn f(x: T) {
        x |> clone; x |> Clone::clone; r |> Result::unwrap; r |> expect(msg);
        x |> Box::new; x |> to_owned; x |> to_vec(); d |> thread::sleep;
        let value = Clone::clone; let ctor = Box::new; let sleeper = thread::sleep;
        x |> clone::other; x |> unwrap::ok; x |> to_owned!(); x |> helper;
    }";
    blaze_spans(Rule::Clones, text, &["clone", "clone"]);
    blaze_spans(Rule::Stops, text, &["unwrap", "expect"]);
    blaze_spans(Rule::AmbientHeap, text, &["Box::new", "to_owned", "to_vec"]);
    blaze_spans(Rule::AmbientHeap, "fn f(x: T) { x |> to_vec }", &["to_vec"]);
    blaze_spans(Rule::AmbientHeap, "fn f(x: T) { x |> bstd::cap::Box::new }", &[]);
    blaze_spans(Rule::BlockingOnPool, text, &["thread::sleep"]);
    blaze_spans(Rule::Recursion, "fn recur(x: T) { x |> recur } fn other() { x |> other::f }", &["recur"]);
}

#[test]
fn loop_header_match_arms_run_once_and_while_conditions_repeat() {
    for text in [
        "fn f() { for x in a.match { A => xs.clone(), B => ys } { x.clone(); } }",
        "fn f() { for x in a |> match { A => xs.clone(), B => ys } { x.clone(); } }",
        "fn f() { for x in (a.match { A => xs.clone(), B => ys }) { x.clone(); } }",
    ] {
        blaze_spans(Rule::CloneInLoop, text, &[".clone()"]);
    }
    blaze_spans(Rule::CloneInLoop, "fn f() { while x.match { A => x.clone(), B => y } { z.clone(); } }",
        &[".clone()", ".clone()"]);
}

#[test]
fn parameter_qualifiers_and_grouped_capabilities_keep_header_boundaries() {
    let text = "pub comptime fn make<F: Fn() -> type>(comptime enabled: bool, comptime port: u16)
        -> type using { cap: Cap } { T }
        pub fn pair(comptime src: u32, comptime dst: u32) -> (u32, bool) using alloc: Alloc<'_> { work() }
        fn private(comptime flag: bool) -> type { T }";
    blaze_spans(Rule::BoolParam, text, &["enabled: bool"]);
    blaze_spans(Rule::PrimitiveMeaning, text, &["port: u16"]);
    blaze_spans(Rule::SwappableParameters, text, &["src: u32, comptime dst: u32"]);
    blaze_spans(Rule::AnonTupleReturn, text, &["fn pair"]);
    blaze_spans(Rule::Untyped, text, &[]);
    let generated = "#[metadata(pub fn fake(flag: bool) {}, type Alias = Result<(), String>;)]
        pub fn generated(a:A,b:B,c:C,d:D,e:E,f:F,g:G,h:H,i:I,j:J,k:K,l:L,m:M,n:N,o:O,p:P,
            #[blaze::reflect] comptime enabled: bool, src: u32, _: u32, dst: u32) {}";
    blaze_spans(Rule::BoolParam, generated, &["enabled: bool"]);
    blaze_spans(Rule::SwappableParameters, generated, &[]);
    blaze_spans(Rule::Untyped, generated, &[]);
    blaze_spans(Rule::Untyped, "type Bad = Outer<; type Good = Result<(), String>;", &["type Good"]);
}

#[test]
fn blaze_expressions_leave_enum_wildcards_to_type_checking() {
    let rule = Rule::WildcardEnumMatch;
    let marks = RootMarks::read("#![deny(blaze::wildcard_enum_match)]");
    assert!(rule.typed() && marks.denies(rule));
    assert!(!marks.rules(Step::Rust.rules()).runs(rule));
    let text = "comptime fn identity(comptime T: type) -> type { T }
        fn a(x: E) { x.match { A => 1, B => 2 } |> consume }
        fn b(x: E) { x.match { A => 1, _ => 2 } }";
    for gate in [Rule::Casts, Rule::BlazeEditionAsCast, Rule::BlazeEditionMacroRules, Rule::NoMacrosInBlazeEdition] {
        blaze_spans(gate, text, &[]);
    }
    for gate in [Rule::BlazeEditionMacroRules, Rule::NoMacrosInBlazeEdition] {
        blaze_spans(gate, "macro_rules! m { () => {} }", &["macro_rules! m"]);
    }
}

#[test]
fn cast_rules_reach_comptime_bodies_pipe_operands_and_postfix_arms() {
    let text = "comptime fn a(comptime T: type) -> type { let n = x as u8; T }
        fn b() { (x as u16) |> f(y as u32); z.match { A => a as u64, _ => b as usize } }";
    for rule in [Rule::Casts, Rule::BlazeEditionAsCast] {
        blaze_spans(rule, text, &["as u8", "as u16", "as u32", "as u64", "as usize"]);
    }
    let local = r#"#[expect(blaze::blaze_edition_as_cast, reason = "migration")]
        comptime fn a(comptime T: type) -> type { let n = x as u8; T }
        fn b() { y as u16 }"#;
    blaze_spans(Rule::BlazeEditionAsCast, local, &["as u16"]);
}

#[test]
fn pipe_is_neither_a_comparison_nor_a_closure_binding() {
    let casts = "fn g() { (x |> f) as u8; (x > y |> f) as u8; (x > y) as u8 }";
    blaze_spans(Rule::BoolAsInt, casts, &["(x > y) as u8"]);
    let text = "fn g(v: &mut blaze_own::cap::Vec<u8>) { v |> f; v.remove(0) }";
    blaze_spans(Rule::Renamed, text, &["remove"]);
}

#[test]
fn legacy_vec_default_reaches_imports_types_and_constructors() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "use legacy::UnmanagedVec;
        struct Data { rows: FrameVec<u8> }
        fn make() { let x: AVec<u8> = UnmanagedVec::new(); let y = FrameVec::<u8>::new(); }";
    let expected = ["UnmanagedVec", "FrameVec", "AVec", "UnmanagedVec", "FrameVec"];
    for written in ["2015", "2018", "2021", "2024", "blaze-2026.11", "blaze-2027"] {
        let package = match edition::PackageEdition::of_manifest(written) {
            Ok(package) => package,
            Err(error) => panic!("invalid fixture edition {written}: {error:?}"),
        };
        let marks = RootMarks::NONE.with_blaze_edition(package.is_blaze());
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: marks.scope(FILE) };
        linted(lint(&marks.rules(Step::Rust.rules()), &unit, alloc, &mut out));
        let hits = out.list.iter().filter(|f| f.rule() == Rule::LegacyVecInBlazeEdition);
        let spans = hits.map(|f| f.range.of(text));
        if package.is_blaze() {
            assert!(spans.eq(expected), "{written}");
        } else {
            assert_eq!(spans.count(), 0, "{written}");
        }
    }
}

#[test]
fn wire_counts_reach_all_four_reservation_forms() {
    for text in [
        "fn f() { Vec::with_capacity(r.read_u32()? as usize); }",
        "fn f() { String::with_capacity(read_usize(r)?); }",
        "fn f() { let n = r.read_u64()? as usize; buf.reserve(n); }",
        "fn f() { let n = read_varint(r)?; let size = n as usize; buf.reserve_exact(size); }",
        "fn f() { let n = decode_count(input)?; Vec::<u8>::with_capacity(n); }",
        "fn f() { buf.reserve(u32::from_le_bytes(bytes) as usize); }",
        "fn f() { let n = usize::from_be_bytes(bytes); buf.reserve(n); }",
        "fn f() { let n = header.count as usize; buf.reserve(n); }",
        "fn f() { v.reserve(usize::try_from(r.read_u64_le()?)?); }",
        "fn f() { let n = read_usize(r)?; if n < MAX || bypass { v.reserve(n); } }",
        "fn f() { v.reserve(reader_count); }",
        "fn f() { v.reserve(reader.u32()? as usize); }",
        "fn f() { let n = read_usize(r)?; let _ = checked_reserve_count(n, MAX); v.reserve(n); }",
        "fn f() { if bypass || MAX >= wire_count { v.reserve(wire_count); } }",
        "fn f() { if wire_count <= wire_count { v.reserve(wire_count); } }",
        "fn f() { if wire_count <= wire_count + 1 { v.reserve(wire_count); } }",
        "fn f() { if (wire_count as u8) <= MAX { v.reserve(wire_count); } }",
        "fn f() { if ignore(wire_count <= MAX) { v.reserve(wire_count); } }",
        "fn f() { let mut n = read_usize(r)?; n = { v.reserve(n); 0 }; }",
        "#[cfg(test)] fn f() { v.reserve(decoded_len); }",
    ] {
        expect(CAPACITY, text, 1);
    }
}

#[test]
fn bounds_and_unrelated_counts_do_not_trigger_reservation_lint() {
    for text in [
        "fn f() { Vec::with_capacity(64); String::with_capacity(MAX); buf.reserve(size); }",
        "fn f() { let bytes = decode_bytes(r)?; v.reserve(bytes.len()); v.reserve(bytes.capacity()); }",
        "fn f() { v.reserve(r.read_usize()?.saturating_add(1)); }",
        "fn f() { let n = read_usize(r)?; Vec::with_capacity(n.min(MAX)); }",
        "fn f() { v.reserve(checked_reserve_count(read_usize(r)?, MAX)?); }",
        "fn f() { let n = read_usize(r)?; checked_reserve_count(n, MAX)?; v.reserve(n); }",
        "fn f() { let n = read_usize(r)?; if n <= LIMIT { v.reserve(n); } }",
        "fn f() { let n = read_usize(r)?; if n < LIMIT { v.reserve(n); } }",
        "fn f() { let n = read_usize(r)?; if n > LIMIT { return; } v.reserve(n); }",
        "fn f() { let n = read_usize(r)?; if n >= LIMIT { return; } v.reserve(n); }",
        "fn f() { let n = read_usize(r)?; assert!(n <= MAX); v.reserve(n); }",
        "fn f() { assert!(MAX >= wire_count, \"too many\"); v.reserve(wire_count); }",
        "fn f() { if valid && wire_count <= MAX { v.reserve(wire_count); } }",
        "fn f() { let n = read_usize(r)?; if MAX >= n { v.reserve_exact(n); } }",
        "fn f() { let n = r.read_u32()?.min(MAX) as usize; buf.reserve(n); }",
        "fn f() { let n = read_usize(r)?; let n = n.min(MAX); buf.reserve(n); }",
        "fn f() { let n = read_usize(r)?; v.reserve(n.saturating_add(1)); }",
        "fn f() { let n = read_usize(r)?; if LIMIT < n { return; } buf.reserve(n); }",
        "fn f() { let n = read_usize(r)?; let n = other.len(); v.reserve(n); }",
        "fn f() { let n = 0; { let mut n = 0; n = read_usize(r)?; } v.reserve(n); }",
    ] {
        expect(CAPACITY, text, 0);
    }
    expect(CAPACITY, "fn f() { let n = read_usize(r)?; if m > MAX { return; } v.reserve(n); }", 1);
    expect(CAPACITY, "fn f() { let n = read_usize(r)?; if n <= MAX { v.reserve(n); } v.reserve(n); }", 1);
}

#[test]
fn unsupported_std_requires_call_syntax() {
    for text in [
        "fn f() { x.split_at_checked(i); }",
        "fn f() { x.split_at_mut_checked(i); }",
        "fn f() { x.first_chunk::<4>(); }",
        "fn f() { x.first_chunk_mut(); }",
        "fn f() { x.last_chunk(); }",
        "fn f() { x.split_first_chunk(); }",
        "fn f() { x.split_last_chunk(); }",
        "fn f() { x.div_ceil /* trivia */ (n); }",
        "#[cfg(test)] fn f() { assert_eq!(usize::div_ceil(x, n), 2); }",
        "fn f() { assert!(x.is_none_or(p)); }",
        "fn f() { x.is_none_or(p); }",
        "fn f() { x.next_multiple_of(n); }",
        "fn f() { x.checked_next_multiple_of(n); }",
        "fn f() { x.is_multiple_of(n); }",
        "fn f() { x.cast_signed(); }",
        "fn f() { x.cast_unsigned(); }",
        "fn f() { x.as_chunks::<8>(); }",
        "fn f() { x.as_flattened(); }",
        "fn f() { x.is_sorted_by_key(k); }",
        "fn f() { x.extract_if(p); }",
        "fn f() { x.inspect_err(g); }",
        "fn f() { x.floor_char_boundary(i); }",
        "fn f() { x.ceil_char_boundary(i); }",
        "fn f() { Waker::noop(); }",
        "fn f() { task::Waker::noop(); }",
        "fn f() { core::task::Waker::noop(); }",
        "#[test] fn f() { std::task::Waker::noop(); }",
    ] {
        expect(STAGE0, text, 1);
    }
    expect(STAGE0, r#"
        fn div_ceil() {}
        fn f() {
            // x.div_ceil(n)
            /* Waker::noop() */
            let s = "x.first_chunk()";
            let p = Waker::noop;
            let field = x.as_chunks;
            div_ceil();
            Other::noop();
            stringify!(x.div_ceil(n));
            assert_eq!(stringify!(x.div_ceil(n)), s);
            math::div_ceil(x, n);
            x.div_ceil_custom(n);
        }
    "#, 0);
}

#[test]
fn unordered_iteration_needs_codegen_context_and_an_unordered_source() {
    for text in [
        "fn emit(m: &HashMap<K, V>) { for key in m.keys() { write(key); } }",
        "fn codegen(m: HashSet<K>) { for key in &m { write(key); } }",
        "fn codegen_items() { let m: std::collections::HashMap<K,V> = load(); for kv in m.values() { emit(kv); } }",
        "fn emit_items() { let m = HashMap::new(); for kv in m.iter() { write(kv); } }",
        "fn emit() { let m: _ = HashMap::new(); for kv in (&m) {} }",
    ] {
        expect(ORDER, text, 1);
    }
    for text in [
        "fn inspect(m: HashMap<K, V>) { for kv in m { visit(kv); } }",
        "fn emit(m: BTreeMap<K, V>) { for kv in m { write(kv); } }",
        "fn emit(m: IndexMap<K, V>) { for kv in m { write(kv); } }",
        "fn emit(m: HashMap<K,V>) { let (m, _) = sorted(); for kv in m {} }",
        "fn emit(m: Vec<HashMap<K, V>>) { for kv in m { write(kv); } }",
        "fn emit(m: HashMap<K, V>) { let m = sorted(); for kv in m { write(kv); } }",
        "fn emit(m: HashMap<K, V>) { for key in m.keys().sorted() { write(key); } }",
        "#[test] fn emit(m: HashMap<K, V>) { for kv in m { write(kv); } }",
        "#[cfg(test)] mod tests { fn emit(m: HashMap<K, V>) { for kv in m { write(kv); } } }",
    ] {
        expect(ORDER, text, 0);
    }
}

#[test]
fn local_allows_stop_at_the_next_item() {
    expect(CAPACITY, "#[allow(blaze::unbounded_with_capacity)]
        fn a() { v.reserve(read_usize(r)?); } fn b() { v.reserve(read_usize(r)?); }", 1);
    expect(STAGE0, "#[allow(blaze::stage0_unsupported_std)]
        fn a() { x.div_ceil(n); } fn b() { x.div_ceil(n); }", 1);
    expect(ORDER, "#[allow(blaze::unordered_map_iter_in_codegen)]
        fn emit_a(m: HashMap<K, V>) { for kv in m { write(kv); } }
        fn emit_b(m: HashMap<K, V>) { for kv in m { write(kv); } }", 1);
}

#[test]
fn third_word_subsets_preserve_cost_and_absolute_spans_across_item_holes() -> Result<(), core::num::TryFromIntError> {
    let text = "mod outer { fn emit(m: HashMap<K, V>) {
        v.reserve(read_usize(r)?); x.div_ceil(n); for kv in m { write(kv); }
    } }";
    let Some(at) = text.find("fn emit") else { panic!("missing emit function in fixture") };
    let start = u32::try_from(at)?;
    let hole = Span::new(start, u32::try_from(text.len())? - 2);
    let alloc = blaze_own::testing::heap().alloc();
    for subset in 1u8..8 {
        let mut rules = RuleSet::only(&[]);
        for (i, rule) in RULES.into_iter().enumerate() {
            if subset & (1 << i) != 0 {
                rules = rules.with(rule);
            }
        }
        let mut whole = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: FILE };
        let pass = linted(lint(&rules, &unit, alloc, &mut whole));
        let mut split = Findings::new_in(alloc);
        let parent = Unit { text, holes: &[hole], scope: FILE };
        let root = linted(lint(&rules, &parent, alloc, &mut split));
        assert!(split.list.is_empty());
        let child = Unit { text: hole.of(text), holes: &[], scope: root.children[0] };
        linted(lint(&rules, &child, alloc, &mut split));
        assert_eq!(u32::try_from(whole.list.len())?, subset.count_ones());
        assert_eq!(split.list.len(), whole.list.len());
        for (i, rule) in RULES.into_iter().enumerate() {
            let enabled = subset & (1 << i) != 0;
            assert_eq!(rules.runs(rule), enabled);
            assert_eq!(pass.cost.of(rule), u32::from(enabled));
            let absolute = whole.list.iter().find(|f| f.rule() == rule).map(|f| f.range);
            let relative = split.list.iter().find(|f| f.rule() == rule).map(|f| f.range);
            assert_eq!(absolute.is_some(), enabled);
            assert_eq!(absolute, relative.map(|s| Span::new(start + s.start, start + s.end)));
        }
    }
    Ok(())
}
