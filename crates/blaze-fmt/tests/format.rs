//! blaze's formatter on snippets, each against what the pinned nightly's rustfmt writes for it
//! (`harness/fmtdiff.py` compares whole corpora the same way).

use blaze_fmt::{Config, EmitMode, Input, Session, Verbosity};

/// `src` formatted with `options` (`key=value`, as `--config` takes them) set over the defaults
/// for edition 2021, and whether it was refused.
fn format(src: &str, options: &[&str]) -> (String, bool) {
    let mut config = Config::default();
    config.override_value("edition", "2021");
    for option in options {
        let Some((key, value)) = option.split_once('=') else {
            panic!("expected key=value, got {option}");
        };
        config.override_value(key, value);
    }
    config.set().emit_mode(EmitMode::Stdout);
    config.set().verbose(Verbosity::Quiet);
    let mut out = Vec::new();
    let refused = {
        let alloc = blaze_own::testing::heap().alloc();
        let mut session = Session::new(config, Some(&mut out), alloc);
        if let Err(error) = session.format(Input::Text(src.to_owned()), alloc) {
            panic!("formatting failed: {error:?}");
        }
        session.has_parsing_errors()
    };
    match String::from_utf8(out) {
        Ok(text) => (text, refused),
        Err(error) => panic!("formatter emitted invalid UTF-8: {error}"),
    }
}

fn formats_as(src: &str, options: &[&str], want: &str) {
    let (got, refused) = format(src, options);
    assert!(!refused, "refused:\n{src}");
    assert_eq!(got, want);
}

#[test]
fn layout() {
    formats_as(
        "fn main(){let x=1;   println!(\"{}\",x+2);}\nstruct  A{a:u32,b:Vec<String>}\n",
        &[],
        "fn main() {\n    let x = 1;\n    println!(\"{}\", x + 2);\n}\nstruct A {\n    a: u32,\n    b: Vec<String>,\n}\n",
    );
}

#[test]
fn qualified_paths_keep_their_trait() {
    formats_as(
        "fn f<T: Iterator>(t: T) -> <T as Iterator>::Item { <T>::next(&mut t).unwrap_or_else(|| <<T as Iterator>::Item as Default>::default()) }\n",
        &[],
        "fn f<T: Iterator>(t: T) -> <T as Iterator>::Item {\n    <T>::next(&mut t).unwrap_or_else(|| <<T as Iterator>::Item as Default>::default())\n}\n",
    );
}

#[test]
fn imports_are_sorted_and_self_renames_dropped() {
    formats_as(
        "use foo::bar::baz as baz;\nuse a::{c, b};\n",
        &[],
        "use a::{b, c};\nuse foo::bar::baz;\n",
    );
}

#[test]
fn type_alias_keeps_both_where_clauses() {
    formats_as(
        "type Foo<T> where T: Copy = Vec<T> where T: Clone;\n",
        &[],
        "type Foo<T>\nwhere\n    T: Copy,\n= Vec<T>\nwhere\n    T: Clone;\n",
    );
}

#[test]
fn chained_ranges_in_a_macro_are_a_pattern() {
    let src = "fn is_id(c: char) -> bool {\n    matches!(c as u32, 0xB7 | 0xc0..=0xd6 | 0xd8..=0xf6 | 0xf8..=0x37D | 0x37F..=0x1FFF | 0x200C | 0x200D)\n}\n";
    formats_as(src, &[], src);
}

#[test]
fn max_width() {
    formats_as(
        "fn main() { let result = some_function_name(first_argument, second_argument, third_argument); }\n",
        &["max_width=60"],
        "fn main() {\n    let result = some_function_name(\n        first_argument,\n        second_argument,\n        third_argument,\n    );\n}\n",
    );
}

#[test]
fn chains_in_both_indent_styles() {
    let src = "fn main() { let x = aaaaaaaaaaaaaaaaaaaa.bbbbbbbbbbbbbbbbbbbbbbbbb().ccccccccccccccccccccccccc().ddddddddddddddddddddddd(); }\n";
    formats_as(
        src,
        &[],
        "fn main() {\n    let x = aaaaaaaaaaaaaaaaaaaa\n        .bbbbbbbbbbbbbbbbbbbbbbbbb()\n        .ccccccccccccccccccccccccc()\n        .ddddddddddddddddddddddd();\n}\n",
    );
    formats_as(
        src,
        &["indent_style=Visual"],
        "fn main() {\n    let x = aaaaaaaaaaaaaaaaaaaa.bbbbbbbbbbbbbbbbbbbbbbbbb()\n                                .ccccccccccccccccccccccccc()\n                                .ddddddddddddddddddddddd();\n}\n",
    );
}

#[test]
fn a_syntax_error_is_refused() {
    let (_, refused) = format("fn main() { let = ; }\n", &[]);
    assert!(refused);
}

#[test]
fn unsupported_blaze_nodes_and_incomplete_pipes_emit_no_partial_file() {
    for item in [
        "comptime fn Pair(T: type, U: type) -> type { T }",
        "fn f() using alloc: Alloc {}",
        "fn f() { inline for x in r { g(x); } }",
        "machine Conn { #[entry] state Idle { on Close => Closed, } state Closed; }",
        "fn f() { x |> }",
        "fn f() { x ?: y }",
        "fn f() { f\"hello\" }",
        "fn f() { .Variant }",
        "fn f() -> T / {A B} {}",
    ] {
        let (out, refused) = format(&format!("fn before(){{}}\n{item}\n"), &[]);
        assert!(refused && out.is_empty(), "{item} produced {out:?}");
    }
}

#[test]
fn match_headers_keep_comments_before_the_open_brace() {
    for (src, header) in [
        ("x.match/* { α */{_=>y}", "x.match /* { α */ {"),
        ("x|>match// note\n{}", "x |> match // note\n    {}"),
        ("match x/* keep */{_=>y}", "match x /* keep */ {"),
    ] {
        let (out, refused) = format(&format!("fn f(){{{src}}}\n"), &[]);
        assert!(!refused && out.contains(header), "{out}");
        assert_eq!(out.matches('/').count(), 2, "{out}");
        formats_as(&out, &[], &out);
    }
}

#[test]
fn nested_postfix_match_headers_stay_on_the_arm_line() {
    let depth = 14;
    let src = format!("fn f(){{{}y{}}}", "x.match{_=>".repeat(depth), "}".repeat(depth));
    let (out, refused) = format(&src, &[]);
    assert!(!refused, "{out}");
    assert_eq!(out.matches("_ => x.match {").count(), depth - 1, "{out}");
    formats_as(&out, &[], &out);
}

#[test]
fn wrapped_match_arms_respect_trailing_comma_never() {
    for blocks in ["match_arm_blocks=false", "match_arm_blocks=true"] {
        let options = [
            blocks, "match_block_trailing_comma=true", "trailing_comma=Never", "max_width=40",
        ];
        for src in [
            "fn f(){x.match{LongPatternName=>long_result_name,}}\n",
            "fn f(){x.match{_=>// keep\nlong_result_name,}}\n",
        ] {
            let (out, refused) = format(src, &options);
            assert!(!refused && out.contains("\n            long_result_name\n"), "{out}");
            assert_eq!(out.contains("// keep"), src.contains("// keep"), "{out}");
            assert!(!out.contains(','), "{out}");
            formats_as(&out, &options, &out);
        }
    }
}

// rustc's parser takes a prefix range as the end of a range, and leaves a misplaced `self` to
// name resolution.
#[test]
fn what_rustc_parses_is_formatted() {
    let src = "fn dots() {\n    .. .. ..;\n    (..) .. ..;\n}\nuse self::self;\n";
    let want = "fn dots() {\n    .. .. ..;\n    (..).. ..;\n}\nuse self::self;\n";
    assert_eq!(format(src, &[]), (want.to_owned(), false));
}

#[test]
fn what_rustc_rejects_is_refused() {
    let (_, refused) = format("fn main() { let _ = a < b < c; }\n", &[]);
    assert!(refused);
}

/// blaze's own rustfmt.toml (`.rustfmt.toml` at the repository's root).
const BLAZE_STYLE: &[&str] = &[
    "edition=2024",
    "style_edition=2024",
    "use_small_heuristics=Max",
];

/// `src` formats as `want`, and `want` formats as itself: a second run changes nothing.
fn formats_as_fixpoint(src: &str, options: &[&str], want: &str) {
    formats_as(src, options, want);
    formats_as(want, options, want);
}

#[test]
fn named_arguments_keep_attributes_before_the_label() {
    formats_as_fixpoint(
        "fn f(){foo(offset:x,len:y);recv.bar(offset:x,len:y);foo(#[attr]offset:x,len:y);}\n",
        BLAZE_STYLE,
        "fn f() {
    foo(offset: x, len: y);
    recv.bar(offset: x, len: y);
    foo(#[attr] offset: x, len: y);
}
",
    );
}

#[test]
fn deeply_nested_named_arguments_keep_multiline_values() {
    let depth = 20;
    for suffix in [")", ", y: z)"] {
        let src = format!(
            "fn g(){{{}{{ a(); b() }}{};}}",
            "f(x:".repeat(depth),
            suffix.repeat(depth),
        );
        let (out, refused) = format(&src, BLAZE_STYLE);
        assert!(!refused, "{out}");
        assert_eq!(out.matches("x:").count(), depth, "{out}");
        assert!(out.contains("a();\n") && out.contains("b()"), "{out}");
        formats_as(&out, BLAZE_STYLE, &out);
    }
}

#[test]
fn nested_named_arguments_keep_two_line_raw_string() {
    let depth = 20;
    let raw = "r#\"a\nb\"#";
    let src = format!("fn g(){{{}{raw}{};}}", "f(x: ".repeat(depth), ")".repeat(depth));
    let (out, refused) = format(&src, BLAZE_STYLE);
    assert!(!refused, "{out}");
    assert_eq!(out.matches("x:").count(), depth, "{out}");
    assert!(out.contains(raw), "{out}");
    formats_as(&out, BLAZE_STYLE, &out);
}

#[test]
fn attributed_named_argument_keeps_space_before_absolute_path() {
    let src = r#"fn f(){foo(#[cfg(feature = "a")] offset: ::pkg::f({ a(); b() }));}"#;
    let (got, refused) = format(src, &[]);
    assert!(!refused, "refused:\n{src}");
    assert!(got.contains(r#"#[cfg(feature = "a")]"#), "{got}");
    assert!(got.contains("offset: ::pkg::f("), "{got}");
    assert!(!got.contains("offset:::"), "{got}");
}

#[test]
fn named_argument_comments_stay_on_each_side_of_a_single_colon() {
    formats_as_fixpoint(
        "fn f(){foo(offset /* keep */ : x, len: y);}\n",
        BLAZE_STYLE,
        "fn f() {\n    foo(offset /* keep */: x, len: y);\n}\n",
    );
    formats_as_fixpoint(
        "fn f(){foo(offset /* before */ : /* after */ x);}\n",
        BLAZE_STYLE,
        "fn f() {\n    foo(offset /* before */: /* after */ x);\n}\n",
    );
    formats_as_fixpoint(
        "fn f(){foo(offset: /* keep */ x);}\n",
        BLAZE_STYLE,
        "fn f() {\n    foo(offset: /* keep */ x);\n}\n",
    );
}

#[test]
fn effect_tokens_are_preserved_only_inside_macro_calls() {
    formats_as_fixpoint(
        "m!(fn() !Io);\nm!(fn() / {Alloc, ..E});\nfn f() -> T !Io {}\n",
        BLAZE_STYLE,
        "m!(fn() !Io);\nm!(fn() / {Alloc, ..E});\nfn f() -> T / Io {}\n",
    );
    for src in ["m!(g as fn() !Io);\n", "m!(fn() -> Fn() !Io);\n"] {
        formats_as_fixpoint(src, BLAZE_STYLE, src);
    }
}

#[test]
fn effectful_function_pointer_cast_keeps_the_row_inside_the_type() {
    formats_as_fixpoint(
        "fn f() { let _ = g as unsafe<> fn() !Io; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (unsafe<> fn() / Io);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as fn() !Io; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (fn() / Io);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as *const fn() !Io; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (*const fn() / Io);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as *const dyn Fn() -> fn() !Io + Send; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (*const dyn Fn() -> fn() / Io + Send);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as Wrapper<fn() !Io>; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (Wrapper<fn() / Io>);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as *const dyn Iterator<Item = fn() !Io>; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (*const dyn Iterator<Item = fn() / Io>);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as <fn() !Io as Trait>::Output; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (<fn() / Io as Trait>::Output);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as &fn() !Io; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (&fn() / Io);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as Start() -> fn() !Io::End; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (Start() -> fn() / Io::End);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as fn() -> fn() !Io; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as (fn() -> fn() / Io);\n}\n",
    );
}

#[test]
fn post_where_effects_stay_on_the_function() {
    formats_as_fixpoint(
        "fn f<T>() where T: Fn() + / Io {}\n",
        BLAZE_STYLE,
        "fn f<T>()\nwhere\n    T: Fn(), / Io\n{\n}\n",
    );
    formats_as_fixpoint(
        "fn f() -> fn() where / Io { loop {} }\n",
        BLAZE_STYLE,
        "fn f() -> fn() where / Io {\n    loop {}\n}\n",
    );
    formats_as_fixpoint(
        "fn f<T>() -> fn() where T: Copy / Io { loop {} }\n",
        BLAZE_STYLE,
        "fn f<T>() -> fn()\nwhere\n    T: Copy / Io\n{\n    loop {}\n}\n",
    );
    formats_as_fixpoint(
        "fn f<T>() where T: Fn(), / Io { loop {} }\n",
        BLAZE_STYLE,
        "fn f<T>()\nwhere\n    T: Fn(), / Io\n{\n    loop {}\n}\n",
    );
}

#[test]
fn canonical_slash_stays_on_the_outer_callable() {
    formats_as_fixpoint(
        "fn f() -> unsafe<> Fn() !Io { loop {} }\n",
        BLAZE_STYLE,
        "fn f() -> (unsafe<> Fn()) / Io {\n    loop {}\n}\n",
    );
    formats_as_fixpoint(
        "fn f() -> Fn() !Io { loop {} }\n",
        BLAZE_STYLE,
        "fn f() -> (Fn()) / Io {\n    loop {}\n}\n",
    );
    formats_as_fixpoint(
        "type F = fn() -> Fn() !Io;\n",
        BLAZE_STYLE,
        "type F = fn() -> (Fn()) / Io;\n",
    );
    formats_as_fixpoint(
        "fn f() { let f = || -> Fn() !Io { loop {} }; }\n",
        BLAZE_STYLE,
        "fn f() {\n    let f = || -> (Fn()) / Io { loop {} };\n}\n",
    );
}

#[test]
fn nested_effect_row_indents_after_line_comments() {
    formats_as_fixpoint(
        "impl S { fn f() -> T / { Alloc, // keep\n Fs // last\n } { T } }\n",
        BLAZE_STYLE,
        "impl S {
    fn f() -> T / {Alloc, // keep
        Fs // last
    } {
        T
    }
}
",
    );
}

#[test]
fn multiline_effect_rows_fit_one_line_at_a_time() {
    let options = ["edition=2024", "style_edition=2024", "max_width=60"];
    let row = "/{Alloc, // allocate a buffer\nFs, // read the file into it\nNet}";
    for src in [
        format!("type F=fn(){row};\n"),
        format!("fn f(){{let g=||{row} {{}};}}\n"),
    ] {
        let (out, refused) = format(&src, &options);
        assert!(!refused, "{src}");
        assert!(out.contains("/ {Alloc, // allocate a buffer\n"), "{out}");
        assert!(out.contains("Fs, // read the file into it\n"), "{out}");
        assert!(out.contains("Net}"), "{out}");
        assert!(out.lines().all(|line| line.len() <= 60), "{out}");
        formats_as(&out, &options, &out);
    }
}

#[test]
fn closure_effect_rows_follow_the_optional_return_type() {
    formats_as_fixpoint(
        "fn f(){let f=|| -> i32 /Io { 1 };let g=|| /{Alloc,Fs} { 1 };}\n",
        BLAZE_STYLE,
        "fn f() {
    let f = || -> i32 / Io { 1 };
    let g = || / {Alloc, Fs} { 1 };
}
",
    );
}

#[test]
fn callable_trait_bounds_keep_their_effect_rows() {
    formats_as_fixpoint(
        "fn run(f:impl Fn()->i32 /Io){}\nfn run2(f:&dyn Fn(u32) /{Alloc,Net}){}\n",
        BLAZE_STYLE,
        "fn run(f: impl Fn() -> i32 / Io) {}\nfn run2(f: &dyn Fn(u32) / {Alloc, Net}) {}\n",
    );
}

#[test]
fn named_arguments_preserve_borrowed_uniq_calls() {
    formats_as_fixpoint(
        "fn f() { let _ = &uniq(x); h(x: y); }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = &uniq(x);\n    h(x: y);\n}\n",
    );
}

#[test]
fn named_arguments_after_tuple_access_and_division() {
    formats_as_fixpoint(
        "fn f(){foo(pair.0.0,len:n);}\n",
        BLAZE_STYLE,
        "fn f() {\n    foo(pair.0.0, len: n);\n}\n",
    );
    formats_as_fixpoint(
        "fn f() { let _ = g as fn() / divisor; h(x: y); }\n",
        BLAZE_STYLE,
        "fn f() {\n    let _ = g as fn() / divisor;\n    h(x: y);\n}\n",
    );
}

#[test]
fn effect_rows_and_named_calls_share_a_signature_and_body() {
    formats_as_fixpoint(
        "fn read(x:i32)->i32 /Io{foo(offset:x,len:1)}\n",
        &[],
        "fn read(x: i32) -> i32 / Io {\n    foo(offset: x, len: 1)\n}\n",
    );
}

// An attribute that is no meta item (`weigh = with_source_map_bytes` names no literal) is kept as
// written. Inside a macro_rules body its lines kept their source columns while the body around
// them was formatted from column 0 and indented after, so each run moved its arguments right by
// the body's indent (the fmt workflow's loop on crates/hir-def/src/signatures.rs). Upstream
// rustfmt still drifts here; blaze fmt keeps the layout as written.
#[test]
fn a_verbatim_attribute_in_a_macro_body_stays_put() {
    let src = r#"macro_rules! signature_queries {
    ($Sig:ident, $Id:ident) => {
        impl $Sig {
            /// The signature with where each part of it is written in its file.
            #[blaze_query::tracked(
                returns(ref),
                lru,
                weigh = with_source_map_bytes,
                mem_tag = Nameres
            )]
            pub fn with_source_map(db: &Db, id: $Id) -> (Arc<$Sig>, ExpressionStoreSourceMap) {
                Self::relative(db, id)
            }
        }
    };
}
"#;
    formats_as_fixpoint(src, BLAZE_STYLE, src);
}

// The same attribute on the body's first line, which the body's trim leaves at column 0, and in
// a `{{ ... }}` body, indented from the branch rather than one level in.
#[test]
fn a_verbatim_attribute_first_in_a_macro_body_stays_put() {
    let src = r#"macro_rules! m {
    ($t:ty) => {
        #[tracked(
            returns(ref),
            weigh = bytes
        )]
        fn f(x: $t) {}
    };
}
"#;
    formats_as_fixpoint(src, BLAZE_STYLE, src);
    let src = r#"macro_rules! m {
    ($t:ty) => {{
        #[tracked(
            returns(ref),
            weigh = bytes
        )]
        fn f(x: $t) {}
        f
    }};
}
"#;
    formats_as_fixpoint(src, BLAZE_STYLE, src);
}

// A meta-item attribute too long for its line is laid out block-indented one level past it, as
// rustfmt writes it, inside a macro body as outside one.
#[test]
fn a_long_meta_attribute_in_a_macro_body_is_block_indented() {
    formats_as_fixpoint(
        r#"macro_rules! m {
    ($t:ident) => {
        #[cfg_attr(feature = "serde_derive_feature", derive(serde::Serialize, serde::Deserialize, Debug, Clone))]
        struct $t;
    };
}
"#,
        BLAZE_STYLE,
        r#"macro_rules! m {
    ($t:ident) => {
        #[cfg_attr(
            feature = "serde_derive_feature",
            derive(serde::Serialize, serde::Deserialize, Debug, Clone)
        )]
        struct $t;
    };
}
"#,
    );
}

// A match arm's `return` body too long for the arm's line goes in a block with a `;`, its line
// exactly max_width wide. Formatted again, that block's statement kept the `;`'s column twice
// and broke the line (upstream rustfmt does); blaze fmt counts it once both times.
#[test]
fn a_return_arm_moved_into_a_block_stays_one_line() {
    formats_as_fixpoint(
        "fn f() -> R {\n    match a {\n        _ => return Err(usage(\"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\")),\n    }\n}\n",
        BLAZE_STYLE,
        "fn f() -> R {\n    match a {\n        _ => {\n            return Err(usage(\"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\"));\n        }\n    }\n}\n",
    );
}
