use blaze_zir::nested::*;

mod tests {
    use super::{
        NestedEnd, NestedKind, after_first_top_level_comma, may_declare_format_args, scan,
    };

    /// (kind, block, text) of each item found.
    fn items(text: &str) -> std::vec::Vec<(NestedKind, u32, &str)> {
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(n.end, NestedEnd::Whole, "{text}");
        n.items
            .iter()
            .map(|i| (i.kind, i.block, &text[i.range.start as usize..i.range.end as usize]))
            .collect()
    }

    #[test]
    fn the_sol_shape() {
        let text = "const _: () = {\n    use ::alloy_sol_types as alloy_sol_types;\n    { fn conv() {} }\n    #[automatically_derived]\n    impl alloy_sol_types::SolCall for aCall { type Token<'a> = u8; fn f() { impl Hidden for X {} } }\n};";
        let got = items(text);
        assert_eq!(got.len(), 3, "{got:?}");
        assert_eq!(got[0], (NestedKind::Use, 0, "use ::alloy_sol_types as alloy_sol_types;"));
        assert_eq!(got[1], (NestedKind::Fn, 1, "fn conv() {}"));
        assert_eq!(got[2].0, NestedKind::Impl);
        assert!(
            got[2].2.starts_with("#[automatically_derived]\n    impl alloy_sol_types::SolCall")
                && got[2].2.ends_with("} }"),
            "{}",
            got[2].2
        );
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(n.blocks.len(), 2);
        assert_eq!((n.blocks[0].parent, n.blocks[1].parent), (None, Some(0)));
        assert_eq!(
            &text[n.blocks[1].open as usize..n.blocks[1].close as usize],
            "{ fn conv() {} }"
        );
        assert!(n.has_impl());
    }

    #[test]
    fn serde_and_a_fn_body() {
        let got = items(
            "fn f<T>(x: T) -> u8 where T: Copy { let a = 1; extern crate serde as _serde; unsafe impl<T> Tr for S<T> where T: X {} if a > 0 { pub(crate) struct P(u8); } a }",
        );
        let kinds: std::vec::Vec<_> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(
            kinds,
            [(NestedKind::ExternCrate, 0), (NestedKind::Impl, 0), (NestedKind::Struct, 1)],
            "{got:?}"
        );
        assert_eq!(got[1].2, "unsafe impl<T> Tr for S<T> where T: X {}");
        assert_eq!(got[2].2, "pub(crate) struct P(u8);");
    }

    #[test]
    fn a_word_is_not_an_item() {
        // A string, a comment, a macro call's arguments, a type position, a closure's block
        // in call arguments (which IS a block), an inline const, an unsafe block.
        let got = items(
            "fn f() { let s = \"impl A for B {}\"; // impl C for D {}\n /* impl E for F {} */ m!{ impl G for H {} } v![impl I for J {}]; let x: &dyn Fn() -> Box<dyn K> = &|| todo!(); g(|| { impl L for M {} }); const { 1 }; unsafe { h() }; let y = S { a: 1 }; }",
        );
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, "impl L for M {}");
        let n = scan(
            "fn f() { a::b!{ impl G for H {} } c!(); let x = d!(); if !(x) { e! { } } }",
            blaze_own::testing::heap().alloc(),
        );
        assert!(n.items.is_empty());
        let text = "fn f() { a::b!{ impl G for H {} } c!(); let x = d!(); if !(x) { e! { } } }";
        let calls: std::vec::Vec<&str> =
            n.calls.iter().map(|c| &text[c.path.start as usize..c.path.end as usize]).collect();
        assert_eq!(
            calls,
            ["a::b", "c", "d", "e"],
            "statement and expression calls; `if !(x)` is none"
        );
    }

    #[test]
    fn every_keyword_form() {
        let got = items(
            "const X: u8 = { const K: u8 = { 1 }; static S: u8 = 2; const fn c() {} async fn a() {} extern \"C\" fn e() {} extern \"C\" { fn x(); } union U { a: u8 } type T = u8; enum E { A } trait R {} mod m {} macro_rules! mr { () => {} } unsafe extern \"C\" fn u() {} let union = 1; let default = union; default };",
        );
        let kinds: std::vec::Vec<_> = got.iter().map(|g| g.0).collect();
        use NestedKind::*;
        assert_eq!(
            kinds,
            [
                Const,
                Static,
                Fn,
                Fn,
                Fn,
                ExternBlock,
                Union,
                TypeAlias,
                Enum,
                Trait,
                Mod,
                MacroRules,
                Fn
            ],
            "{got:?}"
        );
        assert_eq!(got[0].2, "const K: u8 = { 1 };");
        assert_eq!(got[5].2, "extern \"C\" { fn x(); }");
    }

    /// serde_derive 1.0.229 src/dummy.rs `wrap_in_const` writes, around every derived impl:
    /// `const _: () = { #[allow(unused_extern_crates, clippy::useless_attribute)] extern crate
    /// serde as _serde; _serde::__require_serde_not_serde_core!(); #code };`. The Reference,
    /// "Attributes": an attribute's input is a delimited token tree, so the `(..)` inside
    /// `#[allow(..)]` belongs to the attribute and the `extern crate` after it is the item.
    /// (The tempo census of 2026-11-16, tempo-front-6b.txt: "9781 NEW container head: Resolve
    /// Path" and "7443 NEW gap UnreadImpl", every one `_serde` not found at segment 0.)
    #[test]
    fn an_attribute_with_arguments_keeps_its_item() {
        let text = "const _: () = {\n    #[allow(unused_extern_crates, clippy::useless_attribute)]\n    extern crate serde as _serde;\n    _serde::__require_serde_not_serde_core!();\n    #[automatically_derived]\n    impl _serde::Serialize for Burn {\n        fn serialize<__S>(&self, __serializer: __S) -> _serde::__private228::Result<__S::Ok, __S::Error> where __S: _serde::Serializer { loop {} }\n    }\n};";
        let got = items(text);
        let kinds: std::vec::Vec<_> = got.iter().map(|g| (g.0, g.1)).collect();
        assert_eq!(kinds, [(NestedKind::ExternCrate, 0), (NestedKind::Impl, 0)], "{got:?}");
        assert_eq!(
            got[0].2,
            "#[allow(unused_extern_crates, clippy::useless_attribute)]\n    extern crate serde as _serde;"
        );
        let n = scan(text, blaze_own::testing::heap().alloc());
        assert_eq!(
            n.blocks.len(),
            1,
            "the attribute's group and the impl's body are no blocks: {:?}",
            n.blocks
        );
        let calls: std::vec::Vec<&str> =
            n.calls.iter().map(|c| &text[c.range.start as usize..c.range.end as usize]).collect();
        assert_eq!(calls, ["_serde::__require_serde_not_serde_core!()"]);
    }

    /// The other attribute shapes real expansions write before a block's item: alloy's `sol!`
    /// (alloy-sol-macro-expander 1.7.3 src/expand/mod.rs:931) writes `#[doc(hidden)]
    /// #[allow(dead_code)] type UnderlyingSolTuple<'a> = ..;` and `#[automatically_derived]
    /// #[doc(hidden)] impl ..`; serde's Deserialize writes `#[allow(non_camel_case_types)]
    /// #[doc(hidden)] enum __Field { .. }` and `#[doc(hidden)] struct __FieldVisitor;` in the
    /// body of `fn deserialize`. Nested groups, a call and a brace group inside an attribute
    /// are the attribute's too. An inner attribute (`#![inner(z)]`) is the block's: the
    /// Reference, "Attributes", "Inner attributes" are written only at the start of a block
    /// (rustc: "an inner attribute is not permitted following an outer attribute"), so it
    /// stands first and the first item's text starts after it.
    #[test]
    fn every_attribute_shape_keeps_its_item() {
        let got = items(
            "fn deserialize() { #![inner(z)] #[allow(non_camel_case_types)] #[doc(hidden)] enum __Field { __field0, __ignore } #[doc(hidden)] struct __FieldVisitor; #[automatically_derived] #[doc(hidden)] impl A for __Field {} #[doc(hidden)] #[allow(dead_code)] type UnderlyingSolTuple<'a> = (u8,); #[cfg_attr(feature = \"x\", derive(Clone, PartialEq), repr(C))] pub(crate) struct P(u8); #[doc = concat!(\"a\", \"b\")] #[x(y = { impl Not for Counted {} })] fn after() {} let v = 1; #[cfg(test)] { v } }",
        );
        let kinds: std::vec::Vec<_> = got.iter().map(|g| g.0).collect();
        use NestedKind::*;
        assert_eq!(kinds, [Enum, Struct, Impl, TypeAlias, Struct, Fn], "{got:?}");
        assert!(
            got[0].2.starts_with("#[allow(non_camel_case_types)] #[doc(hidden)] enum __Field")
                && got[0].2.ends_with("__ignore }"),
            "{}",
            got[0].2
        );
        assert_eq!(got[1].2, "#[doc(hidden)] struct __FieldVisitor;");
        assert_eq!(got[2].2, "#[automatically_derived] #[doc(hidden)] impl A for __Field {}");
        assert_eq!(
            got[4].2,
            "#[cfg_attr(feature = \"x\", derive(Clone, PartialEq), repr(C))] pub(crate) struct P(u8);"
        );
        assert!(
            got[5].2.starts_with("#[doc = concat!(") && got[5].2.ends_with("fn after() {}"),
            "{}",
            got[5].2
        );
        assert!(got.iter().all(|g| g.1 == 0), "every item is the body's own block's: {got:?}");
    }

    /// The Reference, "Generic parameters", "Const generics": a const argument may be "a block
    /// expression". Such a brace group before the item's body does not end the item.
    #[test]
    fn a_braced_const_argument_does_not_end_an_item() {
        let got = items(
            "fn f() { impl Tr<{ N }> for X { fn m() {} } impl<const M: usize> Two<{ M }, u8> for A<{ M + 1 }> where B<{ M }>: Sized {} struct S<const K: usize = { 3 }>; fn g() -> A<{ 2 }> { loop {} } struct Last {} }",
        );
        let texts: std::vec::Vec<&str> = got.iter().map(|g| g.2).collect();
        assert_eq!(
            texts,
            [
                "impl Tr<{ N }> for X { fn m() {} }",
                "impl<const M: usize> Two<{ M }, u8> for A<{ M + 1 }> where B<{ M }>: Sized {}",
                "struct S<const K: usize = { 3 }>;",
                "fn g() -> A<{ 2 }> { loop {} }",
                "struct Last {}",
            ]
        );
    }

    /// A call's whole range: through the bracket closing its arguments, never the `;` after it;
    /// a call in an expression is listed as one at a statement's start is.
    #[test]
    fn a_statement_call_has_its_whole_range() {
        let text = "fn f() { a::b!{ impl G for H {} } c!(1, (2)); let x = d!(); e![x]; }";
        let n = scan(text, blaze_own::testing::heap().alloc());
        let calls: std::vec::Vec<&str> =
            n.calls.iter().map(|c| &text[c.range.start as usize..c.range.end as usize]).collect();
        assert_eq!(calls, ["a::b!{ impl G for H {} }", "c!(1, (2))", "d!()", "e![x]"]);
        let expr: std::vec::Vec<bool> = n.calls.iter().map(|c| c.expr).collect();
        assert_eq!(expr, [false, false, true, false], "only `d!()` stands in an expression");
    }

    /// tempo's `let read = tokio::select! { .. };` (crates/zones/node/tests/it/utils/network.rs
    /// :516; the expansion writes `{ mod __tokio_select_util { .. } .. }`) and reth's
    /// `let n = with_adapter!(f, |A| { .. })` (crates/trie/db/src/lib.rs:44 writes `{ type $A =
    /// ..; $body }`): a call in an expression, in parens, after `::` or `$crate` is listed under
    /// the innermost block, with its path from its first word. The Reference, "Statements",
    /// "Item declarations": "Declaring an item within a statement block restricts its scope to
    /// the block containing the statement", wherever the block expression stands. The negative
    /// twin: a `!` after a keyword, `x != y`, a type's single `:`, a `$` before another word, a
    /// call inside another call's arguments, and a call in the item's header are not listed.
    /// Expected: the two vectors below; without the expression arms the first is `[]`.
    #[test]
    fn a_call_in_an_expression_is_listed_under_its_block() {
        let heap = blaze_own::testing::heap();
        let paths = |text: &str| -> std::vec::Vec<(u32, std::string::String)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls
                .iter()
                .map(|c| {
                    (
                        c.block,
                        std::string::String::from(
                            &text[c.path.start as usize..c.path.end as usize],
                        ),
                    )
                })
                .collect()
        };
        let s = std::string::String::from;
        assert_eq!(
            paths(
                "fn f() { let read = tokio::select! { _ = a => 1 }; let n = with_adapter!(f, |A| { 1 }); g(::dep::m!(), [$crate::k!()]); { let y: u8 = h!(); } }"
            ),
            [
                (0, s("tokio::select")),
                (0, s("with_adapter")),
                (0, s("::dep::m")),
                (0, s("$crate::k")),
                (1, s("h"))
            ]
        );
        assert_eq!(
            paths(
                "fn f() -> [u8; n!()] { if !(x) { return !y; } let b = x != y; let t: T = $crater!(); a!(b!(c)); }"
            ),
            [(0, s("a"))]
        );
    }

    /// tempo crates/consensus/src/follow/executor/actor.rs:325: `#[cfg(feature = "fuzz")] let
    /// details = serde_json::json!({ .. });`. The Reference, "Statements": a statement's outer
    /// attributes apply to the whole statement, so an expression call carries them
    /// ([`super::NestedCall::attrs`]), in a `let`, an expression statement and one starting
    /// with a group or an operator. The twin: a call in a statement with no attribute, a
    /// statement call (its path holds its own), and a call after an inner attribute of the
    /// block (`#![..]` is the block's, no statement's) carry none. Without the field's arms
    /// every call below has `""`. Prints nothing.
    #[test]
    fn an_expression_call_carries_its_statements_outer_attributes() {
        let heap = blaze_own::testing::heap();
        let attrs = |text: &str| -> std::vec::Vec<(std::string::String, std::string::String)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls
                .iter()
                .map(|c| {
                    (
                        std::string::String::from(
                            &text[c.path.start as usize..c.path.end as usize],
                        ),
                        std::string::String::from(
                            &text[c.attrs.start as usize..c.attrs.end as usize],
                        ),
                    )
                })
                .collect()
        };
        let s = |a: &str, b: &str| (std::string::String::from(a), std::string::String::from(b));
        let cfg = "#[cfg(feature = \"fuzz\")]";
        assert_eq!(
            attrs(
                "fn f() { #[cfg(feature = \"fuzz\")] let d = serde_json::json!({ \"h\": 1 }); #[cfg(feature = \"fuzz\")] #[allow(x)] g(a::m!()); #[cfg(feature = \"fuzz\")] (b!(), 1); #[cfg(feature = \"fuzz\")] *p = c!(); }"
            ),
            [
                s("serde_json::json", cfg),
                s("a::m", "#[cfg(feature = \"fuzz\")] #[allow(x)]"),
                s("b", cfg),
                s("c", cfg)
            ]
        );
        assert_eq!(
            attrs(
                "fn f() { let d = serde_json::json!({}); #[cfg(x)] s!(); { #![allow(x)] let e = t!(); } }"
            ),
            [s("serde_json::json", ""), s("s", ""), s("t", "")]
        );
        // A statement call's own outer attributes stay in `range` while `path` starts at the path.
        let stmt_attr = "fn f() { #[cfg(x)] s!(); }";
        let n = scan(stmt_attr, heap.alloc());
        assert_eq!(&stmt_attr[n.calls[0].path.start as usize..n.calls[0].path.end as usize], "s");
        assert_eq!(
            &stmt_attr[n.calls[0].range.start as usize..n.calls[0].range.end as usize],
            "#[cfg(x)] s!()"
        );
    }

    /// tokio 1.53.3 macros/select.rs: the entry arm expands to `$crate::select!(@{ .. })`, and
    /// the body lowering keeps `$crate` as written in an expansion's text, where the names
    /// library writes `crate`. Both must list the call at the same place, with its path from
    /// the `$` (or from its outer attributes); a `$` before another word starts no listed call,
    /// and a `$crate` call in expression position is listed as an expression call (`expr`).
    /// Prints nothing; without the `$crate` arm
    /// the first assertion fails with `[]` for the lowered text.
    #[test]
    fn a_dollar_crate_statement_call_is_listed_as_its_crate_spelling_is() {
        let heap = blaze_own::testing::heap();
        let lowered = "{ $crate :: select ! (@ { start = 0 ; () } _ = f => {}) \n}";
        let rendered = "{ crate :: select ! (@ { start = 0 ; () } _ = f => {}) \n}";
        let paths = |text: &str| -> std::vec::Vec<(u32, u32, u32)> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.calls.iter().map(|c| (c.block, c.range.start, c.range.end - c.range.start)).collect()
        };
        let got = paths(lowered);
        let start = lowered.find('$').expect("a `$`") as u32;
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!((got[0].0, got[0].1), (0, start));
        assert_eq!(
            &lowered[got[0].1 as usize..(got[0].1 + got[0].2) as usize],
            "$crate :: select ! (@ { start = 0 ; () } _ = f => {})"
        );
        // The same call at the same block and ordinal in the library's spelling.
        assert_eq!(paths(rendered).len(), 1);
        let attr = "{ #[allow(unreachable_code)] $crate::count!(_ _) ; let x = $crate::m!(); $crater!(); }";
        let n = scan(attr, heap.alloc());
        let paths: std::vec::Vec<&str> =
            n.calls.iter().map(|c| &attr[c.path.start as usize..c.path.end as usize]).collect();
        assert_eq!(
            paths,
            ["$crate::count", "$crate::m"],
            "`$crater` is not listed; an attributed statement call's `path` starts after its attributes"
        );
        assert!(
            n.calls
                .iter()
                .map(|c| &attr[c.range.start as usize..c.range.end as usize])
                .eq(["#[allow(unreachable_code)] $crate::count!(_ _)", "$crate::m!()"]),
            "the statement call's `range` keeps its attributes"
        );
    }

    /// `may_declare` is a superset of "writes an item": true for an item word or any macro call
    /// a text makes (written `m!(..)`, a passed-in `$m!(..)`, `$m!$args`), false for a text of
    /// expressions alone (alloc's `vec!` rules; `!x`, `a != b`). Prints nothing.
    #[test]
    fn a_text_may_declare_only_by_an_item_word_or_a_call() {
        for yes in [
            "mod m {}",
            "($e:expr) => { impl A for B {} }",
            "() => { $crate::m!() }",
            "($m:path) => { $m!(1) }",
            "($m:path, $a:tt) => { $m ! $a }",
        ] {
            assert!(super::may_declare(yes), "{yes}");
        }
        // A call through a repeated path: evm2's `for_each_spec!` (no item word; the `!` follows
        // the repetition), and a path repeated with a `::` separator. Both were false.
        for yes in [
            "([$($x:tt)*] $($m:tt)+) => { $($m)+! { [$($x)*] A a, B b, } }",
            "($($s:ident)::+) => { $($s)::+!() }",
        ] {
            assert!(super::may_declare(yes), "a call through a repeated path: {yes}");
        }
        // Controls: a repetition that no `!` follows, and one with a `,` separator.
        for no in ["($($e:expr),*) => { 0 $(+ $e)* }", "($($e:expr),*) => { [$($e),*] }"] {
            assert!(!super::may_declare(no), "{no}");
        }
        for no in [
            "() => { $crate::vec::Vec::new() }",
            "($e:expr) => { if !$e { return x != y; } }",
            "1",
            "// mod m {}\n\"impl\"",
        ] {
            assert!(!super::may_declare(no), "{no}");
        }
    }

    /// The Reference, "Macros by example", "Hygiene": `$crate` names the defining crate, so a
    /// `$crate::a::m!` call names one definition, and the text declares what that one does.
    /// alloc's `format!` rules (as pinned): the one call asked, by its segments after `$crate`;
    /// answered "declares nothing", the text declares nothing. The twin: the same callee
    /// answered "may declare" makes the text declare, and so does `may_declare`, which asks no
    /// callee. A call by a plain name (resolved where the macro is called), through a
    /// metavariable, or beside an item word declares whatever the callee says. Prints nothing.
    #[test]
    fn a_crate_path_call_declares_what_its_callee_declares() {
        let format = "($($arg:tt)*) => { $crate::__export::must_use({ let res = $crate::fmt::format($crate::__export::format_args!($($arg)*)); res }) }";
        let mut asked: std::vec::Vec<std::vec::Vec<&str>> = std::vec::Vec::new();
        let declares = super::may_declare_through(format, &mut |path| {
            asked.push(path.to_vec());
            false
        });
        assert!(!declares, "a `format!` whose callee writes nothing writes nothing");
        assert_eq!(
            asked,
            [std::vec!["__export", "format_args"]],
            "only the call is asked, by its path after `$crate`"
        );
        assert!(
            super::may_declare_through(format, &mut |_| true),
            "the twin: a callee that may write an item"
        );
        assert!(super::may_declare(format), "unresolved, the call may write anything");
        let fragment = "($a:tt) => { $crate::m! $a }";
        assert!(
            !super::may_declare_through(fragment, &mut |path| path != ["m"]),
            "`$crate::m! $a` asks `m`"
        );
        for anyway in [
            "() => { inner!() }",
            "($m:ident) => { $m!() }",
            "() => { $crate::a::b!(); struct S; }",
        ] {
            assert!(super::may_declare_through(anyway, &mut |_| false), "{anyway}");
        }
    }

    #[test]
    fn an_unclosed_body_is_not_used() {
        assert_eq!(
            scan("fn f() { impl A for B {", blaze_own::testing::heap().alloc()).end,
            NestedEnd::Unbalanced
        );
        assert_eq!(
            scan("fn f() { } }", blaze_own::testing::heap().alloc()).end,
            NestedEnd::Unbalanced
        );
    }

    /// A trait declared in a block makes its block a module of the names library, alone (no
    /// impl beside it) as with its impl (core's `Write::write_fmt` shape): the Reference,
    /// "Statements", "Item declarations": "Declaring an item within a statement block
    /// restricts its scope to the block containing the statement." A `fn` alone makes none.
    /// Prints nothing; fails with "a block's trait makes no module" without `Trait` in
    /// `NestedKind::makes_module`.
    #[test]
    fn a_trait_in_a_block_makes_a_module() {
        let alone = "fn f() { trait T { fn m(&self) -> u8 { 1 } } 0u8.m(); }";
        let got = items(alone);
        assert_eq!(got, [(NestedKind::Trait, 0, "trait T { fn m(&self) -> u8 { 1 } }")]);
        assert!(
            scan(alone, blaze_own::testing::heap().alloc()).makes_module(),
            "a block's trait makes no module"
        );
        let write_fmt = "fn write_fmt(&mut self, args: Arguments<'_>) -> Result { trait SpecWriteFmt { fn spec_write_fmt(self, args: Arguments<'_>) -> Result; } impl<W: Write + ?Sized> SpecWriteFmt for &mut W { fn spec_write_fmt(self, args: Arguments<'_>) -> Result { write(self, args) } } self.spec_write_fmt(args) }";
        let kinds: std::vec::Vec<NestedKind> = items(write_fmt).iter().map(|i| i.0).collect();
        assert_eq!(kinds, [NestedKind::Trait, NestedKind::Impl]);
        // Nightly core `Iterator::advance_by` shape: `const trait` + `const impl` inside a body.
        let advance_by = "fn advance_by(&mut self, n: usize) { const trait SpecAdvanceBy { fn spec_advance_by(&mut self, n: usize); } const impl<I> SpecAdvanceBy for I { default fn spec_advance_by(&mut self, n: usize) {} } const unsafe trait UnsafeConst {} unsafe const trait ConstUnsafe {} self.spec_advance_by(n); }";
        assert!(items(advance_by).iter().map(|i| i.0).eq([
            NestedKind::Trait,
            NestedKind::Impl,
            NestedKind::Trait,
            NestedKind::Trait
        ]));
        assert!(
            scan(advance_by, blaze_own::testing::heap().alloc()).makes_module(),
            "a block's const trait makes no module"
        );
        assert!(
            !scan("fn f() { fn g() {} g() }", blaze_own::testing::heap().alloc()).makes_module()
        );
    }

    /// A local fn whose own body declares a `mod` (std's `init` > `reset_sigpipe` >
    /// `#[cfg(..)] { mod sigpipe { .. } }`) writes its block: the fn is then an item of that
    /// block's module. Two deep too; a local fn whose body writes nothing, and a `const`
    /// without a brace group, do not.
    #[test]
    fn a_local_fn_whose_body_writes_writes_its_block() {
        let heap = blaze_own::testing::heap();
        let init = "unsafe fn init(s: u8) { reset(s); unsafe fn reset(s: u8) { #[cfg(all())] { mod sigpipe { pub const DEFAULT: u8 = 0; } match s { sigpipe::DEFAULT => {} _ => {} } } } }";
        let n = scan(init, heap.alloc());
        assert_eq!(n.end, NestedEnd::Whole);
        assert!(!n.makes_module(), "the mod is the local fn's, not init's");
        assert_eq!(n.items.len(), 1);
        assert!(
            n.items[0].body_writes && n.items[0].writes(),
            "a local fn's block mod does not write its block"
        );
        assert!(n.writes());
        let deep = "fn a() { fn b() { fn c() { m!(); } } }";
        assert!(
            scan(deep, heap.alloc()).writes(),
            "a statement call two bodies deep writes nothing"
        );
        let plain = "fn a() { fn b() -> u8 { 1 } const K: u8 = 1; b() + K }";
        let n = scan(plain, heap.alloc());
        assert!(!n.writes() && n.items.iter().all(|i| !i.body_writes));
    }

    /// D189, point 3, the text's part of `MacroEffect`: alloc's `format!` (as pinned) asks its
    /// one `$crate` call and, answered NONE, is NONE; answered "emits", it emits. Its own words:
    /// `impl` emits (twin: `-> u8`), a `derive` attribute emits (twin: `#[allow(..)]`), a
    /// `#[$m]` emits; `use` and `macro_rules!` bind at top (twin: `let`); a plain-name call and
    /// a metavariable's call are ANY whatever the callee says. Prints nothing.
    #[test]
    fn a_definition_s_effect_is_its_words_and_its_crate_calls() {
        use super::{MacroEffect, effect_through};
        let format = "($($arg:tt)*) => { $crate::__export::must_use({ $crate::fmt::format($crate::__export::format_args!($($arg)*)) }) }";
        let mut asked: std::vec::Vec<std::vec::Vec<&str>> = std::vec::Vec::new();
        let none = effect_through(format, &mut |path| {
            asked.push(path.to_vec());
            MacroEffect::NONE
        });
        assert_eq!(none, MacroEffect::NONE);
        assert_eq!(asked, [std::vec!["__export", "format_args"]]);
        let emits = MacroEffect { emits_surface: true, binds_at_top: false };
        assert_eq!(effect_through(format, &mut |_| emits), emits, "the twin: a callee that emits");
        let words: [(&str, MacroEffect); 8] = [
            ("() => { impl Tr for X {} }", emits),
            ("() => { fn f() -> u8 { 0 } }", MacroEffect::NONE),
            ("() => { #[derive(Clone)] struct S; }", emits),
            ("() => { #[allow(dead_code)] struct S; }", MacroEffect::NONE),
            ("($(#[$m:meta])*) => { $(#[$m])* struct S; }", emits),
            (
                "($p:path) => { use $p as format; }",
                MacroEffect { emits_surface: false, binds_at_top: true },
            ),
            (
                "() => { macro_rules! inner { () => {} } }",
                MacroEffect { emits_surface: false, binds_at_top: true },
            ),
            ("() => { let x = 1; x }", MacroEffect::NONE),
        ];
        for (text, want) in words {
            assert_eq!(effect_through(text, &mut |_| MacroEffect::NONE), want, "{text}");
        }
        for any in [
            "() => { inner!() }",
            "($m:ident) => { $m!() }",
            "([$($x:tt)*] $($m:tt)+) => { $($m)+! { [$($x)*] } }",
        ] {
            assert_eq!(effect_through(any, &mut |_| MacroEffect::NONE), MacroEffect::ANY, "{any}");
        }
    }

    /// D189, point 1: each trigger of `surface_by_text`, each beside its twin that differs by
    /// the trigger alone. An `impl` in item position (twin: the same words in a call's input,
    /// a string and a comment, which are the surface pass's to read through the call); an
    /// extern block (twin: an `extern "C" fn` and an `extern crate`, names of the block
    /// alone); every attribute named as emitting (twin: the inert ones, tool attributes
    /// included); a `cfg_attr`, which may expand to a derive; a local fn's, a block `mod`'s and
    /// a trait's own text holding one (twin: the same items holding a plain struct); a body
    /// that does not parse. A `macro_rules!` is not read inside. Prints nothing.
    #[test]
    fn a_body_is_surface_by_its_text_only_for_what_leaves_it() {
        let heap = blaze_own::testing::heap();
        let surface = |text: &str| {
            let n = scan(text, heap.alloc());
            n.surface_by_text
        };
        assert!(surface("fn f() { impl Tr for X {} }"), "an impl in item position");
        assert!(
            surface("fn f() { #[cfg(x)] unsafe impl<T> Tr for X<T> {} }"),
            "an attributed, qualified impl"
        );
        for twin in [
            "fn f() { m!(impl Tr for X {}); }",
            "fn f() { let s = \"impl Tr for X {}\"; }",
            "fn f() { // impl Tr for X {}\n }",
        ] {
            assert!(!surface(twin), "no impl in item position: {twin}");
        }
        assert!(surface("fn f() { extern \"C\" { fn g(); } }"), "an extern block");
        for twin in ["fn f() { extern \"C\" fn g() {} }", "fn f() { extern crate alloc; }"] {
            assert!(!surface(twin), "a name of the block alone: {twin}");
        }
        for attr in [
            "#[derive(Clone)] struct S;",
            "#[my_attr] fn g() {}",
            "#[tokio::main] async fn g() {}",
            "#[macro_export] macro_rules! m { () => {} }",
            "#[no_mangle] extern \"C\" fn g() {}",
            "#[unsafe(no_mangle)] extern \"C\" fn g() {}",
            "#[export_name = \"g\"] fn g() {}",
            "#[used] static S: u8 = 0;",
            "#[lang = \"sized\"] trait Sized {}",
            "#[panic_handler] fn p(_: &PanicInfo) -> ! { loop {} }",
            "#[global_allocator] static A: Alloc = Alloc;",
            "#[cfg_attr(feature = \"serde\", derive(Serialize))] struct S;",
            "#[allow(dead_code)] #[derive(Debug)] struct S;",
        ] {
            let text = std::format!("fn f() {{ {attr} }}");
            assert!(surface(&text), "an emitting attribute: {attr}");
        }
        for inert in [
            "#[allow(dead_code)] struct S;",
            "#[inline] fn g() {}",
            "#[doc = concat!(\"a\", \"b\")] #[must_use] fn g() -> u8 { 0 }",
            "#[rustfmt::skip] #[cfg(test)] fn g() {}",
            "#[repr(C)] #[derive_not_here] struct S;",
            "macro_rules! m { () => { impl Tr for X {} } }",
            "struct S; enum E { A } trait T { fn f(&self); }",
        ] {
            let text = std::format!("fn f() {{ {inert} }}");
            let emits = inert.contains("derive_not_here");
            assert_eq!(surface(&text), emits, "inert unless an attribute is not: {inert}");
        }
        assert!(surface("fn f() { fn g() { impl Tr for X {} } }"), "a local fn's body");
        assert!(surface("fn f() { mod m { #[derive(Clone)] struct S; } }"), "a block mod's items");
        assert!(
            surface("fn f() { trait T { fn d(&self) { impl Tr for X {} } } }"),
            "a trait's default body"
        );
        assert!(
            surface("const _: () = { use serde as _serde; impl _serde::Serialize for S { } };"),
            "serde's derive block"
        );
        for twin in [
            "fn f() { fn g() { struct S; } }",
            "fn f() { mod m { struct S; } }",
            "fn f() { trait T { fn d(&self) { struct S; } } }",
        ] {
            assert!(!surface(twin), "a plain item inside: {twin}");
        }
        let n = scan("fn f() { impl Tr for X {} struct S; }", heap.alloc());
        assert_eq!(
            n.items.iter().map(|i| i.surface).collect::<std::vec::Vec<_>>(),
            [true, false],
            "the bit is the item's own"
        );
        let open = scan("fn f() { struct S; ", heap.alloc());
        assert!(
            open.end == NestedEnd::Unbalanced && open.surface_by_text,
            "a body that does not parse"
        );
    }

    #[test]
    fn std_expr_macros_table_is_sorted_and_digest_body_blocks_classifies_soundly() {
        assert!(
            super::STD_EXPR_MACROS.windows(2).all(|w| w[0] < w[1]),
            "STD_EXPR_MACROS must be strictly sorted"
        );
        for &m in super::STD_EXPR_MACROS.iter() {
            assert!(super::is_std_expr_macro(m), "{m}");
        }
        assert!(!super::is_std_expr_macro("include"));
        assert!(!super::is_std_expr_macro("include_str"));
        assert!(!super::is_std_expr_macro("my_macro"));

        let shape = |text: &str| -> (bool, std::vec::Vec<u8>) {
            let mut buf = std::vec::Vec::new();
            let whole =
                super::digest_body_blocks(text, blaze_own::testing::heap().alloc(), &mut |bytes| {
                    buf.extend_from_slice(bytes)
                });
            (whole, buf)
        };

        // Bare std expr macro body edits produce identical shape with whole=false.
        let (w1, s1) =
            shape("#[test]\nfn t() { let x = 1; assert_eq!(x, 1); println!(\"hi {}\", x); }");
        let (w2, s2) = shape(
            "#[test]\nfn t() { let x = 99; assert_eq!(x, 99); println!(\"bye {} {}\", x, x + 1); }",
        );
        assert!(!w1 && !w2, "bare std expr macros must not force whole=true");
        assert_eq!(s1, s2, "editing expressions inside assert_eq!/println! must keep shape equal");

        // Adding a non-block-writing `if` does not move the written-block shape.
        let (w3, s3) =
            shape("#[test]\nfn t() { if true { let y = 2; } assert_eq!(y, 2); println!(\"ok\"); }");
        assert!(!w3);
        assert_eq!(s1, s3, "non-written sub-block must not change written-block shape");

        // Switching assert_eq! arm from 2 args to 3 args (adds format_args! expansion block) MUST move shape.
        let (w4, s4) = shape(
            "#[test]\nfn t() { let x = 1; assert_eq!(x, 1, \"msg\"); println!(\"hi {}\", x); }",
        );
        assert!(!w4);
        assert_ne!(s1, s4, "changing assert_eq! from 2 to 3 args must move shape");

        // Moving assert_eq! into a nested block MUST move shape.
        let (w5, s5) = shape("#[test]\nfn t() { if true { assert_eq!(1, 1); } println!(\"hi\"); }");
        assert!(!w5);
        assert_ne!(s1, s5, "moving a call into a nested block must move shape");

        // Every non-std / qualified / raw / item-bearing macro call and inner item MUST move the
        // body-elided surface digest when edited, while editing ordinary statements outside them
        // keeps the digest equal (and unbalanced delimiters still force `whole = true`).
        for (same_a, same_b, moved) in [
            (
                "fn f() { let k = 1; std::assert_eq!(1, 1); }",
                "fn f() { let k = 2; std::assert_eq!(1, 1); }",
                "fn f() { let k = 1; std::assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; ::assert_eq!(1, 1); }",
                "fn f() { let k = 2; ::assert_eq!(1, 1); }",
                "fn f() { let k = 1; ::assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; r#assert_eq!(1, 1); }",
                "fn f() { let k = 2; r#assert_eq!(1, 1); }",
                "fn f() { let k = 1; r#assert_eq!(1, 2); }",
            ),
            (
                "fn f() { let k = 1; my_macro!(1); }",
                "fn f() { let k = 2; my_macro!(1); }",
                "fn f() { let k = 1; my_macro!(2); }",
            ),
            (
                "fn f() { let k = 1; assert_eq!(my_macro!(1), 1); }",
                "fn f() { let k = 2; assert_eq!(my_macro!(1), 1); }",
                "fn f() { let k = 1; assert_eq!(my_macro!(2), 1); }",
            ),
            (
                "fn f() { let k = 1; assert_eq!({ struct S; 1 }, 1); }",
                "fn f() { let k = 2; assert_eq!({ struct S; 1 }, 1); }",
                "fn f() { let k = 1; assert_eq!({ struct S; 2 }, 1); }",
            ),
            (
                "fn f() { let k = 1; fn helper() {} assert_eq!(1, 1); }",
                "fn f() { let k = 2; fn helper() {} assert_eq!(9, 9); }",
                "fn f() { let k = 1; fn helper2() {} assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; use foo::Bar; assert_eq!(1, 1); }",
                "fn f() { let k = 2; use foo::Bar; assert_eq!(9, 9); }",
                "fn f() { let k = 1; use foo::Baz; assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; #[cfg(test)] assert_eq!(1, 1); }",
                "fn f() { let k = 2; #[cfg(test)] assert_eq!(9, 9); }",
                "fn f() { let k = 1; #[cfg(unix)] assert_eq!(1, 1); }",
            ),
            (
                "fn f() { let k = 1; impl Tr for X {} }",
                "fn f() { let k = 2; impl Tr for X {} }",
                "fn f() { let k = 1; impl Tr for Y {} }",
            ),
        ] {
            let (wa, da) = shape(same_a);
            let (wb, db) = shape(same_b);
            let (wm, dm) = shape(moved);
            assert!(!wa && !wb && !wm, "balanced body must elide ordinary statements: {same_a}");
            assert_eq!(
                da, db,
                "ordinary statement edit outside item/macro must keep digest equal: {same_a}"
            );
            assert_ne!(da, dm, "editing name-affecting construct must move digest: {moved}");
        }

        // Unbalanced delimiters MUST still force `whole = true` without emitting partial bytes.
        let (unbal_whole, unbal_buf) = shape("fn f() { assert_eq!(1, 1 ");
        assert!(unbal_whole, "unbalanced delimiters must force whole=true");
        assert!(unbal_buf.is_empty(), "returning true must not emit partial digest bytes");
    }

    /// `reqwest`'s `ClientBuilder::build` shape: `#[cfg(feature = "__native-tls")]` on a
    /// comma-terminated `match` arm (`TlsBackend::BuiltNativeTls(conn) => f(...),`) must not leak
    /// onto the following `#[cfg(feature = "__rustls")] TlsBackend::BuiltRustls(conn) => { .. }`
    /// arm, and `#[cfg(..)]` on a struct literal field must not leak across `,`. Conversely, a
    /// comma inside closure parameters (`#[cfg(x)] let f = |a, b| { .. };`) or inside a `match`
    /// arm's closure parameters (`#[cfg(x)] A => |a, b| { .. },`) must preserve `#[cfg(x)]`.
    #[test]
    fn match_arm_and_struct_field_commas_reset_outer_attributes() {
        let heap = blaze_own::testing::heap();
        let block_attrs = |text: &str| -> std::vec::Vec<std::string::String> {
            let n = scan(text, heap.alloc());
            assert_eq!(n.end, NestedEnd::Whole, "{text}");
            n.blocks
                .iter()
                .map(|b| {
                    std::string::String::from(&text[b.attrs.start as usize..b.attrs.end as usize])
                })
                .collect()
        };
        let s = std::string::String::from;

        let reqwest_shape = "\
fn build() {
    #[cfg(feature = \"http3\")]
    let h3 = |a, b| { vec![a, b] };
    #[cfg(feature = \"__tls\")]
    match tls {
        #[cfg(feature = \"__native-tls\")]
        A => { m1!(); }
        #[cfg(feature = \"__native-tls\")]
        B(c) => f(c),
        #[cfg(feature = \"__rustls\")]
        C(c) => {
            #[cfg(feature = \"http3\")]
            { vec![c] }
        }
        D => { m2!(); }
    }
    let out = Ok(ClientRef {
        #[cfg(feature = \"cookies\")]
        a: g(),
        #[cfg(feature = \"http3\")]
        b: { m3!() },
        c: { m4!() },
    });
}";
        assert_eq!(
            block_attrs(reqwest_shape),
            [
                s(""),                                   // fn build
                s("#[cfg(feature = \"http3\")]"),        // closure body after `|a, b|`
                s("#[cfg(feature = \"__tls\")]"),        // match body
                s("#[cfg(feature = \"__native-tls\")]"), // arm A
                s("#[cfg(feature = \"__rustls\")]"),     // arm C (NOT leaked `__native-tls`!)
                s("#[cfg(feature = \"http3\")]"),        // inner http3 block in arm C
                s(""),                                   // arm D (unattributed)
                s(""),                                   // ClientRef struct literal
                s("#[cfg(feature = \"http3\")]"),        // field b
                s(""),                                   // field c (unattributed)
            ]
        );

        let closure_in_arm = "\
fn g() {
    match x {
        #[cfg(feature = \"off\")]
        A => |a, b| { m1!(a, b) },
        B => { m2!() },
    }
}";
        assert_eq!(
            block_attrs(closure_in_arm),
            [s(""), s(""), s("#[cfg(feature = \"off\")]"), s("")]
        );

        // Comma-terminated match arm before a `#[cfg(..)]` expression macro call (`unreachable!`).
        let match_call = "\
fn h() {
    match flag {
        false => a(),
        #[cfg(feature = \"x\")]
        true => b(),
        #[cfg(not(feature = \"x\"))]
        true => unreachable!(),
    };
}";
        let n = scan(match_call, heap.alloc());
        assert_eq!(n.calls.len(), 1);
        assert_eq!(
            &match_call[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize],
            "#[cfg(not(feature = \"x\"))]"
        );
    }

    #[test]
    fn format_args_comma_split_skips_literals_comments_and_delimiters() {
        // No top-level comma -> None / false even though the template contains `!`.
        assert_eq!(after_first_top_level_comma("csi!(\"{};{}H\")"), None);
        assert!(!may_declare_format_args("csi!(\"{};{}H\")"));

        // Nested commas inside parens/brackets/braces are skipped; trailing plain args do not declare.
        assert_eq!(after_first_top_level_comma("csi!(\"{};{}H\", 1), a, b"), Some(" a, b"));
        assert!(!may_declare_format_args("csi!(\"{};{}H\", 1), a, b"));
        assert_eq!(
            after_first_top_level_comma("concat!(row_select!(), \" tail\"), X = 1"),
            Some(" X = 1")
        );
        assert!(!may_declare_format_args("concat!(row_select!(), \" tail\"), X = 1"));

        // Commas and delimiters inside string, raw-string, char, byte-string literals and comments
        // must NOT split the template prematurely.
        assert_eq!(
            after_first_top_level_comma(r#"concat!("a, b", "{}"), { struct Local; 1 }"#),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args(r#"concat!("a, b", "{}"), { struct Local; 1 }"#));
        assert_eq!(
            after_first_top_level_comma("r#\"a, (\"#, { struct Local; 1 }"),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args("r#\"a, (\"#, { struct Local; 1 }"));
        assert_eq!(
            after_first_top_level_comma("/* , ( */ csi!(\"{}\"), { struct Local; 1 }"),
            Some(" { struct Local; 1 }")
        );
        assert!(may_declare_format_args("/* , ( */ csi!(\"{}\"), { struct Local; 1 }"));
        assert_eq!(after_first_top_level_comma("// , (\ncsi!(\"{}\"), foo!()"), Some(" foo!()"));
        assert!(may_declare_format_args("// , (\ncsi!(\"{}\"), foo!()"));
        assert_eq!(after_first_top_level_comma("',', a"), Some(" a"));
        assert!(!may_declare_format_args("',', a"));

        // Unbalanced delimiter conservatively checks the whole input.
        assert!(may_declare_format_args("foo(, { struct Local; 1 }"));
    }

    #[test]
    fn direct_macro_calls_in_heads_are_detected_and_scanned_without_false_positives() {
        let heap = blaze_own::testing::heap();
        assert!(super::has_writing_block("type A = [u8; make_len!()];"));
        assert!(super::has_writing_block("pub fn f(_: [u8; make_len!()]) {}"));
        assert!(super::adt_has_writing_block("pub struct T([u8; make_len!()]);"));
        assert!(super::adt_has_writing_block("pub struct R { pub n: usize = make_len!() }"));

        // Non-macro `!` forms and attribute macros must NOT trigger head scanning.
        assert!(!super::has_writing_block("pub fn f() -> !"));
        assert!(!super::has_writing_block("pub const X: bool = !true;"));
        assert!(!super::has_writing_block("pub const Y: bool = a != b;"));
        assert!(!super::has_writing_block(
            "#[doc = concat!(\"a\", \"b\")] pub type Plain = [u8; 4];"
        ));
        assert!(!super::adt_has_writing_block(
            "#![allow(dead_code)] pub struct Plain { #[doc = concat!(\"x\", \"y\")] pub x: u8 }"
        ));

        // `scan` records unbraced head calls in `head_calls` and marks `writes() == true`, while
        // ignoring attributes.
        let text = "#[doc = concat!(\"a\", \"b\")] type A = [u8; make_len!()];";
        let n = scan(text, heap.alloc());
        assert_eq!(n.end, NestedEnd::Whole);
        assert!(n.blocks.is_empty());
        assert!(n.calls.is_empty());
        assert_eq!(n.head_calls.len(), 1);
        assert_eq!(
            &text[n.head_calls[0].range.start as usize..n.head_calls[0].range.end as usize],
            "make_len!()"
        );
        assert!(n.writes());

        // `digest_body_blocks` hashes direct head macro calls verbatim so editing them moves the digest.
        let mut buf_a = blaze_own::AVec::new_in(heap.alloc());
        let mut buf_b = blaze_own::AVec::new_in(heap.alloc());
        assert!(!super::digest_body_blocks(text, heap.alloc(), &mut |b| buf_a.extend_from_slice(b)));
        assert!(!super::digest_body_blocks(
            "#[doc = concat!(\"a\", \"b\")] type A = [u8; make_len!(1)];",
            heap.alloc(),
            &mut |b| buf_b.extend_from_slice(b),
        ));
        assert_ne!(
            buf_a.as_slice(),
            buf_b.as_slice(),
            "editing direct head macro call must move digest"
        );
    }

    #[test]
    fn cfg_attrs_are_preserved_on_head_calls_and_adt_fields_and_filtered_to_cfg() {
        let heap = blaze_own::testing::heap();

        // Fn params: cfg(any()) stays on param 0 and clears before param 1.
        let fn_src = "fn f(#[allow(unused)] #[cfg(any())] _: [u8; missing!()], #[cfg(all())] _ok: [u8; make_len!()]) {}";
        let n = scan(fn_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(
            &fn_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize],
            "#[allow(unused)] #[cfg(any())]"
        );
        assert_eq!(
            &fn_src[n.head_calls[1].attrs.start as usize..n.head_calls[1].attrs.end as usize],
            "#[cfg(all())]"
        );
        let mut cfgs = blaze_own::AString::new_in(heap.alloc());
        super::for_each_cfg_attr(
            fn_src,
            n.head_calls[0].attrs,
            heap.alloc(),
            |piece| match piece {
                super::CfgEmit::Lit(s) => cfgs.push_str(s),
                super::CfgEmit::Src(r) => cfgs.push_str(&fn_src[r.start as usize..r.end as usize]),
            },
        );
        assert_eq!(cfgs.as_str(), "#[cfg(any())]\n");

        // `cfg_attr` with only non-gating payloads emits nothing; mixed/nested `cfg_attr` emits
        // ONLY the gating `cfg(...)` payload wrapped in its predicate(s), even past 16 levels.
        let render_cfg = |src: &str| {
            let mut out = blaze_own::AString::new_in(heap.alloc());
            super::for_each_cfg_attr(
                src,
                blaze_surface::Range { start: 0, end: src.len() as u32 },
                heap.alloc(),
                |piece| match piece {
                    super::CfgEmit::Lit(s) => out.push_str(s),
                    super::CfgEmit::Src(r) => out.push_str(&src[r.start as usize..r.end as usize]),
                },
            );
            out
        };
        assert_eq!(render_cfg("#[cfg_attr(all(), non_exhaustive)]").as_str(), "");
        assert_eq!(render_cfg("#[cfg_attr(all(), non_exhaustive, derive(Debug))]").as_str(), "");
        // Tool-qualified paths ending in `cfg` or `cfg_attr` are inert tool attributes, NOT builtin gates.
        assert_eq!(render_cfg("#[xtool::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::cfg_attr(all(), cfg(any()))]").as_str(), "");
        assert_eq!(render_cfg("#[cfg_attr(all(), xtool::cfg(any()))]").as_str(), "");
        assert_eq!(
            render_cfg("#[cfg_attr(all(), xtool::cfg_attr(all(), cfg(any())))]").as_str(),
            ""
        );
        assert_eq!(render_cfg("#[::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[core::cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::r#cfg(any())]").as_str(), "");
        assert_eq!(render_cfg("#[xtool::r#cfg_attr(all(), r#cfg(any()))]").as_str(), "");
        // Raw identifiers `r#cfg` and `r#cfg_attr` ARE valid builtin cfg gates.
        assert_eq!(render_cfg("#[r#cfg(any())]").as_str(), "#[cfg(any())]\n");
        assert_eq!(
            render_cfg("#[r#cfg_attr(all(), r#cfg(any()))]").as_str(),
            "#[cfg_attr(all(), cfg(any()))]\n"
        );
        assert_eq!(
            render_cfg("#[cfg_attr(all(), r#cfg(any()))]").as_str(),
            "#[cfg_attr(all(), cfg(any()))]\n"
        );
        assert_eq!(
            render_cfg("#[cfg_attr(all(), cfg(any()))]").as_str(),
            "#[cfg_attr(all(), cfg(any()))]\n"
        );
        assert_eq!(
            render_cfg("#[cfg_attr(all(), non_exhaustive, cfg(any()), allow(dead_code))]").as_str(),
            "#[cfg_attr(all(), cfg(any()))]\n"
        );
        assert_eq!(
            render_cfg(
                "#[cfg_attr(all(), non_exhaustive, cfg_attr(any(), derive(Clone), cfg(any())))]"
            )
            .as_str(),
            "#[cfg_attr(all(), cfg_attr(any(), cfg(any())))]\n"
        );
        // 20 nested `cfg_attr(all(), ...)` levels ending in `cfg(any())` must not be truncated.
        let mut deep = blaze_own::AString::new_in(heap.alloc());
        deep.push_str("#[");
        for _ in 0..20 {
            deep.push_str("cfg_attr(all(), ");
        }
        deep.push_str("cfg(any())");
        for _ in 0..20 {
            deep.push_str(")");
        }
        deep.push_str("]");
        let mut expected = blaze_own::AString::new_in(heap.alloc());
        expected.push_str(deep.as_str());
        expected.push_str("\n");
        assert_eq!(render_cfg(deep.as_str()).as_str(), expected.as_str());

        // Tuple struct fields: cfg(any()) stays on field 0 and clears on `,`.
        let tup_src = "struct T(#[cfg(any())] pub [u8; missing!()], [u8; make_len!()]);";
        let n = scan(tup_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(
            &tup_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize],
            "#[cfg(any())]"
        );
        assert_eq!(n.head_calls[1].attrs.start, n.head_calls[1].attrs.end);

        // Record struct fields: cfg(any()) on field 0 clears on `,`, and cfg(any()) on field 1 after a plain field is captured.
        let rec_src = "pub struct S { #[cfg(any())] pub a: Foo<u8, [u8; missing!()]>, b: [u8; make_len!()], #[cfg(any())] pub c: [u8; gone!()] }";
        let n = scan(rec_src, heap.alloc());
        assert_eq!(n.calls.len(), 3);
        assert_eq!(
            &rec_src[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize],
            "#[cfg(any())]"
        );
        assert_eq!(n.calls[1].attrs.start, n.calls[1].attrs.end);
        assert_eq!(
            &rec_src[n.calls[2].attrs.start as usize..n.calls[2].attrs.end as usize],
            "#[cfg(any())]"
        );

        // Enum tuple variant with nested cfg on both variant and field.
        let enum_src =
            "pub enum E { #[cfg(any())] V(#[cfg(all())] [u8; missing!()]), B([u8; make_len!()]) }";
        let n = scan(enum_src, heap.alloc());
        assert_eq!(n.calls.len(), 2);
        assert_eq!(
            &enum_src[n.calls[0].attrs.start as usize..n.calls[0].attrs.end as usize],
            "#[cfg(any())]"
        );
        assert_eq!(
            &enum_src[n.calls[0].elem_attrs.start as usize..n.calls[0].elem_attrs.end as usize],
            "#[cfg(all())]"
        );
        assert_eq!(n.calls[1].attrs.start, n.calls[1].attrs.end);
        assert_eq!(n.calls[1].elem_attrs.start, n.calls[1].elem_attrs.end);

        // Generic param with cfg(any()).
        let gen_src =
            "struct G<#[cfg(any())] const N: usize = missing!(), const M: usize = make_len!()>;";
        let n = scan(gen_src, heap.alloc());
        assert_eq!(n.head_calls.len(), 2);
        assert_eq!(
            &gen_src[n.head_calls[0].attrs.start as usize..n.head_calls[0].attrs.end as usize],
            "#[cfg(any())]"
        );
        assert_eq!(n.head_calls[1].attrs.start, n.head_calls[1].attrs.end);
    }

    #[test]
    fn digest_body_blocks_handles_past_u16_max_params_without_overflow() {
        let heap = blaze_own::testing::heap();
        let make = |cfg: &str| {
            let mut text = blaze_own::AString::new_in(heap.alloc());
            text.push_str("fn many(");
            for _ in 0..=usize::from(u16::MAX) {
                text.push_str("_: u8,");
            }
            text.push_str("#[cfg(");
            text.push_str(cfg);
            text.push_str(")] _: [u8; { matches!(0, 0) as usize }], _: [u8; 1]) { println!(); }");
            let mut buf = blaze_own::AVec::new_in(heap.alloc());
            let whole = super::digest_body_blocks(text.as_str(), heap.alloc(), &mut |bytes| {
                buf.extend_from_slice(bytes);
            });
            (whole, buf)
        };
        let (w_any, d_any) = make("any()");
        let (w_all, d_all) = make("all()");
        assert!(!w_any && !w_all, "scan-backed digest handles > u16::MAX params without bailing");
        assert_ne!(
            d_any.as_slice(),
            d_all.as_slice(),
            "changing #[cfg] past u16::MAX params must move digest"
        );
    }

    #[test]
    fn textual_effect_classifies_real_world_and_adversarial_macros() {
        use super::{
            AtMetaTag, TextualEffect, TextualEffectInfo, call_input_may_emit_textual,
            call_input_passes_at_meta_guard, is_non_textual_builtin, textual_effect_macro2,
            textual_effect_rules, textual_effect_rules_for,
        };

        // 1. ripgrep's `rgtest!`: only `#[test]`, `stringify!` inside fn body, `:ident` & `:expr`.
        let rgtest = r#"
            ($name:ident, $fun:expr) => {
                #[test]
                fn $name() {
                    let (dir, cmd) = crate::util::setup(stringify!($name));
                    $fun(dir, cmd);
                }
            };
        "#;
        assert_eq!(textual_effect_rules(rgtest), TextualEffect::Never);

        // 2. ripgrep's `eqnice!`: statement-position macro with `:expr` args at `PendingKw::None`
        // (`let` is not an item header, so `:expr` classifies conservatively as `IfInputMay`, and
        // `panic!` is inside the `if` body).
        let eqnice = r#"
            ($expected:expr, $got:expr) => {
                let expected = &*$expected;
                let got = &*$got;
                if expected != got {
                    panic!("mismatch: {:?} != {:?}", expected, got);
                }
            }
        "#;
        assert_eq!(textual_effect_rules(eqnice), TextualEffect::IfInputMay);

        // 3. libc's `s_no_extra_traits!`-style struct/union macro with `::core::prelude::v1::derive`,
        // `#[repr(C)]`, matched `$(#[$attr:meta])*`, and bare self-call.
        let libc_s = r#"
            ($(
                $(#[$attr:meta])*
                $pub:vis $t:ident $i:ident { $($field:tt)* }
            )*) => ($(
                s_no_extra_traits!(it: $(#[$attr])* $pub $t $i { $($field)* });
            )*);
            (it: $(#[$attr:meta])* $pub:vis struct $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(
                    ::core::clone::Clone,
                    ::core::marker::Copy,
                    ::core::fmt::Debug,
                )]
                $(#[$attr])*
                $pub struct $i { $($field)* }
            );
            (it: $(#[$attr:meta])* $pub:vis union $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(
                    ::core::clone::Clone,
                    ::core::marker::Copy,
                )]
                $(#[$attr])*
                $pub union $i { $($field)* }
                impl ::core::fmt::Debug for $i {
                    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                        f.debug_struct(::core::stringify!($i)).finish_non_exhaustive()
                    }
                }
            );
        "#;
        assert_eq!(
            textual_effect_rules_for("s_no_extra_traits", libc_s, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: true,
                bare_builtin_call: false,
                guard_at_tag: None,
                bare_helper: None,
            },
        );
        assert!(!call_input_may_emit_textual("pub struct Foo { pub a: i32, pub b: [u8; 4] }"));
        assert!(!call_input_may_emit_textual(
            "#[cfg(unix)] #[allow(dead_code)] pub struct Foo { pub a: i32 }"
        ));
        assert!(call_input_may_emit_textual("#[my_attr_macro] pub struct Foo { pub a: i32 }"));
        assert!(call_input_may_emit_textual("#[derive(MyDerive)] pub struct Foo { pub a: i32 }"));
        assert!(call_input_may_emit_textual("pub struct Foo { pub a: [u8; make_len!()] }"));
        assert!(call_input_may_emit_textual("macro_rules! sneaky { () => {} }"));
        assert!(call_input_may_emit_textual("#[macro_use] mod inner;"));

        // 4. `cfg_if!` with `$crate::cfg_if!` self-calls and `$($tokens:tt)*` at brace depth 0.
        let cfg_if = r#"
            (
                if #[cfg( $($i_meta:tt)+ )] { $( $i_tokens:tt )* }
                $( else if #[cfg( $($ei_meta:tt)+ )] { $( $ei_tokens:tt )* } )*
                $( else { $( $e_tokens:tt )* } )?
            ) => {
                $crate::cfg_if! {
                    @__items () ;
                    (( $($i_meta)+ ) ( $( $i_tokens )* )),
                    $( (( $($ei_meta)+ ) ( $( $ei_tokens )* )), )*
                    $( (() ( $( $e_tokens )* )), )?
                }
            };
            (@__items ( $( ($($_:tt)*) , )* ) ; ) => {};
            (
                @__items ( $( ($($no:tt)+) , )* ) ;
                (( $( $($yes:tt)+ )? ) ( $( $tokens:tt )* )),
                $( $rest:tt , )*
            ) => {
                #[cfg(all( $( $($yes)+ , )? not(any( $( $($no)+ ),* )) ))]
                $crate::cfg_if! { @__temp_group $( $tokens )* }
                $crate::cfg_if! {
                    @__items ( $( ($($no)+) , )* $( ($($yes)+) , )? ) ;
                    $( $rest , )*
                }
            };
            (@__temp_group $( $tokens:tt )* ) => {
                $( $tokens )*
            };
        "#;
        assert_eq!(
            textual_effect_rules_for("cfg_if", cfg_if, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: false,
                bare_builtin_call: false,
                guard_at_tag: None,
                bare_helper: None,
            },
        );
        // Without knowing `self_name`, `$crate::cfg_if!` is an unknown macro call → Always.
        assert_eq!(textual_effect_rules(cfg_if), TextualEffect::Always);
        // `cfg_if!` input with plain items is safe; with nested macro call inside `{ ... }` is NOT!
        assert!(!call_input_may_emit_textual(
            "if #[cfg(unix)] { pub const A: i32 = 1; pub fn f() {} }"
        ));
        assert!(call_input_may_emit_textual("if #[cfg(unix)] { emit_rules!(); }"));
        assert!(call_input_may_emit_textual("if #[cfg(unix)] { macro_rules! foo { () => {} } }"));

        // 5. Nested `macro_rules!` → Always.
        assert_eq!(
            textual_effect_rules("($name:ident) => { macro_rules! $name { () => {} } };"),
            TextualEffect::Always,
        );

        // 6. `#[macro_export] macro_rules!` inside a `fn` body → Always.
        assert_eq!(
            textual_effect_rules(
                "() => { fn f() { #[macro_export] macro_rules! sneaky { () => {} } } };"
            ),
            TextualEffect::Always,
        );

        // 7. `#[macro_use] mod` → Always (both direct and via `cfg_attr`).
        assert_eq!(
            textual_effect_rules("() => { #[macro_use] mod inner; };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { #[cfg_attr(unix, macro_use)] mod inner; };"),
            TextualEffect::Always,
        );

        // 8. Attribute macro / proc-macro derive / unqualified derive at item position → Always.
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[my_attr] fn $name() {} };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[derive(MyProcDerive)] struct $name; };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($name:ident) => { #[derive(Clone)] struct $name; };"),
            TextualEffect::Always,
        );

        // 9. Macro call directly inside `impl { ... }` or `trait { ... }` → Always.
        assert_eq!(
            textual_effect_rules("($t:ident) => { impl $t { unknown_assoc!(); } };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("($t:ident) => { impl Tr for fn() { unknown_assoc!(); } };"),
            TextualEffect::Always,
        );

        // 10. Bare `$m:meta` transcribed as `#[$m]` (without `#[` in LHS) → Always.
        assert_eq!(
            textual_effect_rules("($m:meta, $name:ident) => { #[$m] fn $name() {} };"),
            TextualEffect::Always,
        );

        // 11. Self-call with nested `!` inside its own args (like `c_enum!`) → Always.
        let c_enum_like = r#"
            (@single $t:ident) => {
                c_enum! { @variant ty: c_enum!(@ty); }
            };
            (@ty) => { i32 };
        "#;
        assert_eq!(
            textual_effect_rules_for("c_enum", c_enum_like, false).effect,
            TextualEffect::Always
        );

        // 12. `macro` 2.0 single-arm and multi-arm.
        assert_eq!(
            textual_effect_macro2(
                Some("$name:ident, $e:expr"),
                "#[inline] pub fn $name() -> i32 { $e }"
            ),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_macro2(Some("$($it:item)*"), "$($it)*"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(
            textual_effect_macro2(None, "($name:ident) => { pub fn $name() {} },"),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_macro2(Some("$name:ident"), "macro_rules! $name { () => {} }"),
            TextualEffect::Always,
        );

        // 13. Unbalanced / malformed rules or inputs → Always / true.
        assert_eq!(textual_effect_rules("($x:ident => { fn $x() {} }"), TextualEffect::Always);
        assert!(call_input_may_emit_textual("pub struct Foo { pub a: i32"));

        // 14. Non-leaf builtins (`assert!`, `panic!`, `unreachable!`, `debug_assert!`,
        // `assert_eq!`) expand to nested macro calls (`$crate::panic::*!`) and are NOT in
        // `NON_TEXTUAL_BUILTINS`; item-position calls to them → Always, while calls inside a
        // `fn` body (`rgtest!`) remain Never.
        for non_leaf in [
            "assert",
            "assert_eq",
            "debug_assert",
            "panic",
            "unreachable",
            "todo",
            "unimplemented",
            "format_args",
        ] {
            assert!(!is_non_textual_builtin(non_leaf), "{non_leaf} must not be a leaf builtin");
        }
        for leaf in [
            "cfg",
            "column",
            "compile_error",
            "concat",
            "concat_bytes",
            "env",
            "file",
            "include_bytes",
            "include_str",
            "line",
            "module_path",
            "option_env",
            "stringify",
        ] {
            assert!(is_non_textual_builtin(leaf), "{leaf} must be a leaf builtin");
        }
        assert_eq!(
            textual_effect_rules("($e:expr) => { ::core::assert!($e); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::panic!(\"boom\"); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::unreachable!(); };"),
            TextualEffect::Always,
        );
        // Bare `compile_error!` at item position could be locally shadowed → Always;
        // global `::core::compile_error!` → Never.
        assert_eq!(
            textual_effect_rules("() => { compile_error!(\"err\"); };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules("() => { ::core::compile_error!(\"err\"); };"),
            TextualEffect::Never,
        );

        // 15. `:literal` (Rust 2018+) is AlwaysSafe (`core`'s `impl_atomic_primitive!`),
        // `:block` at item position is `IfInputMay` (`impl Foo $b`), and bare `$t:ty`/`$e:expr`
        // at item start (`$t;`) is `IfInputMay` while inside an `impl`/`const` header it is safe.
        assert_eq!(
            textual_effect_rules(
                "($size:literal, $t:ty) => { #[cfg(target_pointer_width = $size)] impl Tr for $t {} };"
            ),
            TextualEffect::Never,
        );
        assert_eq!(
            textual_effect_rules("($b:block) => { impl Foo $b };"),
            TextualEffect::IfInputMay,
        );
        assert_eq!(textual_effect_rules("($t:ty) => { $t; };"), TextualEffect::IfInputMay,);
        assert_eq!(textual_effect_rules("($e:expr) => { $e; };"), TextualEffect::IfInputMay,);
        assert_eq!(
            textual_effect_rules("($t:ty, $e:expr) => { const C: $t = $e; };"),
            TextualEffect::Never,
        );

        // 16. `#[macro_escape]` → Always; non-prelude 4-segment `::core::macros::builtin::test`
        // → Always, while 4-segment `::core::prelude::v1::test` → Never.
        assert_eq!(
            textual_effect_rules("() => { #[macro_escape] mod m {} };"),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules(
                "($name:ident) => { #[::core::macros::builtin::test] fn $name() {} };"
            ),
            TextualEffect::Always,
        );
        assert_eq!(
            textual_effect_rules(
                "($name:ident) => { #[::core::prelude::v1::test] fn $name() {} };"
            ),
            TextualEffect::Never,
        );

        // 17. Real `libc-0.2.191` `s!`: bare `compile_error!` in the union arm sets
        // `bare_builtin_call = true` (while `textual_effect_rules` stays `Always` because it
        // drops preconditions).
        let libc_real_s = r#"
            ($(
                $(#[$attr:meta])*
                $pub:vis $t:ident $i:ident { $($field:tt)* }
            )*) => ($(
                s!(it: $(#[$attr])* $pub $t $i { $($field)* });
            )*);
            (it: $(#[$attr:meta])* $pub:vis union $i:ident { $($field:tt)* }) => (
                compile_error!("unions cannot derive extra traits");
            );
            (it: $(#[$attr:meta])* $pub:vis struct $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(
                    ::core::clone::Clone,
                    ::core::marker::Copy,
                    ::core::fmt::Debug,
                )]
                #[cfg_attr(
                    feature = "extra_traits",
                    ::core::prelude::v1::derive(
                        ::core::cmp::PartialEq,
                        ::core::cmp::Eq,
                        ::core::hash::Hash,
                    )
                )]
                #[allow(deprecated)]
                $(#[$attr])*
                $pub struct $i { $($field)* }
            );
        "#;
        assert_eq!(
            textual_effect_rules_for("s", libc_real_s, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: true,
                bare_builtin_call: true,
                guard_at_tag: None,
                bare_helper: None,
            },
        );
        assert_eq!(textual_effect_rules(libc_real_s), TextualEffect::Always);

        // 18. Real `libc-0.2.191` `cfg_if!` with internal `(@__apply $m:meta, $($it:item)*)`:
        // every internal `@__apply` call passes inert `cfg(...)`, so `guard_at_tag == Some("__apply")`.
        let libc_real_cfg_if = r#"
            ($(
                if #[cfg($($meta:meta),*)] { $($it:item)* }
            ) else * else {
                $($it2:item)*
            }) => {
                cfg_if! {
                    @__items
                    () ;
                    $( ( ($($meta),*) ($($it)*) ), )*
                    ( () ($($it2)*) ),
                }
            };
            (@__items ($($not:meta,)*) ; ) => {};
            (@__items ($($not:meta,)*) ; ( ($($m:meta),*) ($($it:item)*) ), $($rest:tt)*) => {
                cfg_if! { @__apply cfg(all($($m,)* not(any($($not),*)))), $($it)* }
                cfg_if! { @__items ($($not,)* $($m,)*) ; $($rest)* }
            };
            (@__apply $m:meta, $($it:item)*) => {
                $(#[$m] $it)*
            };
        "#;
        let apply_tag = AtMetaTag::from_str("__apply").unwrap();
        assert_eq!(
            textual_effect_rules_for("cfg_if", libc_real_cfg_if, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: true,
                bare_builtin_call: false,
                guard_at_tag: Some(apply_tag),
                bare_helper: None,
            },
        );
        // Guard accepts public `if #[cfg(...)]`, internal `@__items`, and `@__apply cfg(...)`,
        // and rejects `@__apply my_proc_attr, ...` or `@__apply` with no inert head.
        assert!(call_input_passes_at_meta_guard(&apply_tag, "if #[cfg(unix)] { const A: i32 = 1; }"));
        assert!(call_input_passes_at_meta_guard(&apply_tag, "@__items () ; ((unix) (const A: i32 = 1;)),"));
        assert!(call_input_passes_at_meta_guard(&apply_tag, "@__apply cfg(all(unix)), const A: i32 = 1;"));
        assert!(!call_input_passes_at_meta_guard(&apply_tag, "@__apply my_proc_attr, fn f() {}"));
        assert!(!call_input_passes_at_meta_guard(&apply_tag, "@__apply derive(MyDerive), struct S;"));
        assert!(!call_input_passes_at_meta_guard(&apply_tag, "@__apply"));

        // Negative soundness twin: `@__apply` called internally with a non-inert attribute or
        // dynamic `$x` head MUST be rejected as `Always`.
        let bad_cfg_if_non_inert = r#"
            () => { bad_cfg_if! { @__apply my_proc_attr, fn f() {} } };
            (@__apply $m:meta, $($it:item)*) => { $(#[$m] $it)* };
        "#;
        assert_eq!(
            textual_effect_rules_for("bad_cfg_if", bad_cfg_if_non_inert, false).effect,
            TextualEffect::Always,
        );
        let bad_cfg_if_dynamic = r#"
            ($($t:tt)*) => { bad_cfg_if! { $($t)* } };
            (@__apply $m:meta, $($it:item)*) => { $(#[$m] $it)* };
        "#;
        assert_eq!(
            textual_effect_rules_for("bad_cfg_if", bad_cfg_if_dynamic, false).effect,
            TextualEffect::Always,
        );

        // 19. Real `libc-0.2.191` `s_no_extra_traits!` -> `union_with_debug!` ->
        // `emit_union_default_via_unsafe_zeroed!` helper chain with `$(#$attr:tt)*`.
        let libc_s_no_extra = r#"
            ($(
                $(#$attr:tt)*
                $pub:vis $t:ident $i:ident { $($field:tt)* }
            )*) => ($(
                s_no_extra_traits!(it: $(#$attr)* $pub $t $i { $($field)* });
            )*);
            (it: $(#$attr:tt)* $pub:vis union $i:ident { $($field:tt)* }) => (
                union_with_debug! { $(#$attr)* $pub union $i { $($field)* } }
            );
            (it: $(#$attr:tt)* $pub:vis struct $i:ident { $($field:tt)* }) => (
                #[repr(C)]
                #[::core::prelude::v1::derive(::core::clone::Clone, ::core::marker::Copy)]
                $(#$attr)*
                $pub struct $i { $($field)* }
            );
        "#;
        assert_eq!(
            textual_effect_rules_for("s_no_extra_traits", libc_s_no_extra, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: true,
                bare_builtin_call: false,
                guard_at_tag: None,
                bare_helper: AtMetaTag::from_str("union_with_debug"),
            },
        );
        let libc_union_with_debug = r#"
            ($( #$attr:tt )* $vis:vis union $name:ident { $($body:tt)* }) => {
                union_with_debug! {
                    @split_attrs,
                    cfg_attrs: { },
                    other_attrs: { },
                    remaining_attrs: { $(#$attr)* },
                    found_default_via_unsafe_zeroed: false,
                    vis: $vis,
                    name: $name,
                    body: { $($body)* },
                }
            };
            (
                @split_attrs,
                cfg_attrs: { $($cfg_attrs:tt)* },
                other_attrs: { $($other_attrs:tt)* },
                remaining_attrs: { #$other:tt $($tail:tt)* },
                found_default_via_unsafe_zeroed: $found_default:tt,
                vis: $vis:vis,
                name: $name:ident,
                body: { $($body:tt)* },
            ) => {
                union_with_debug! {
                    @split_attrs,
                    cfg_attrs: { $($cfg_attrs)* },
                    other_attrs: { $($other_attrs)* #$other },
                    remaining_attrs: { $($tail)* },
                    found_default_via_unsafe_zeroed: $found_default,
                    vis: $vis,
                    name: $name,
                    body: { $($body)* },
                }
            };
            (
                @split_attrs,
                cfg_attrs: { $($cfg_attrs:tt)* },
                other_attrs: { $($other_attrs:tt)* },
                remaining_attrs: { },
                found_default_via_unsafe_zeroed: $found_default:tt,
                vis: $vis:vis,
                name: $name:ident,
                body: { $($body:tt)* },
            ) => {
                #[repr(C)]
                $($other_attrs)*
                $($cfg_attrs)*
                $vis union $name { $($body)* }
                emit_union_default_via_unsafe_zeroed! {
                    found_default_via_unsafe_zeroed: $found_default,
                    cfg_attrs: { $($cfg_attrs)* },
                    name: $name,
                }
            };
        "#;
        assert_eq!(
            textual_effect_rules_for("union_with_debug", libc_union_with_debug, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: true,
                bare_builtin_call: false,
                guard_at_tag: None,
                bare_helper: AtMetaTag::from_str("emit_union_default_via_unsafe_zeroed"),
            },
        );
        let libc_emit_union_default = r#"
            (found_default_via_unsafe_zeroed: false, cfg_attrs: { $($cfg_attrs:tt)* }, name: $name:ident,) => {};
            (found_default_via_unsafe_zeroed: true, cfg_attrs: { $($cfg_attrs:tt)* }, name: $name:ident,) => {
                $($cfg_attrs)*
                impl ::core::default::Default for $name {
                    fn default() -> Self { unsafe { ::core::mem::zeroed() } }
                }
            };
        "#;
        assert_eq!(
            textual_effect_rules_for("emit_union_default_via_unsafe_zeroed", libc_emit_union_default, false),
            TextualEffectInfo {
                effect: TextualEffect::IfInputMay,
                bare_self_call: false,
                bare_builtin_call: false,
                guard_at_tag: None,
                bare_helper: None,
            },
        );
    }
}
