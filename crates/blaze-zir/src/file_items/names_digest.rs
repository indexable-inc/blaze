#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, cap::String};
    use blaze_surface::{Edition, ItemIndex};

    use crate::names_digest::{lowered_one_by_one, names_digest};
    use crate::scratch::{Guarded, string};

    use crate::file_items::digest::{BATCH, BATCH_BYTES};
    use crate::file_items::{self, Outline, OutlineScratch};

    /// The outline of `text` (edition 2024) in `alloc`, grown in a scratch of its own.
    fn outline<'a>(text: &str, alloc: Alloc<'a>) -> Outline<'a> {
        OutlineScratch::new_in(alloc).outline(text, Edition::E2024, alloc)
    }

    /// Every form the names-message encoder has an arm for, then enough entries to fill more than one batch,
    /// one of them with an attribute longer than a batch's bytes.
    fn fixture<'a>() -> Guarded<'a, String> using alloc: Alloc<'a> {
        let mut text = string(alloc);
        text.push_str(
            "#![no_std]\n\
             extern crate alloc as a;\nextern crate core as _;\nextern crate std;\n\
             pub use a::{b, c as d};\npub(crate) mod m { pub(super) fn f() {} pub(in crate::m) struct U; }\n\
             #[path = \"x.rs\"] mod n;\n\
             #[derive(Clone)] pub struct S { pub a: u8, b: u16 }\nstruct T(u8);\nstruct V;\n\
             #[repr(u8)] enum E { A, B(u8), C { x: u8 } = 3 }\nunion W { a: u8 }\n\
             trait Tr { type A; const C: u8; fn f(&self); }\ntrait Al = Tr;\n\
             impl<X: Tr> Tr for X { type A = u8; const C: u8 = 1; fn f(&self) {} }\n\
             type Ty = u8;\nconst K: u8 = { struct In; 1 };\nstatic ST: u8 = 2;\n\
             extern \"C\" { fn ext(); static EXT: u8; }\n\
             #[macro_export] macro_rules! mr { () => {}; }\nmacro md() {}\nmr!();\n\
             #[tokio::main] fn attr_macro() {}\n#[rustfmt::skip] fn tool() {}\n#[cfg_attr(a, b)] fn held() {}\n\
             fn holds() { struct Inner; }\n/// docs\n#[inline] fn docs() {}\n",
        );
        text.push_str("#[doc(alias = \"");
        for _ in 0..BATCH_BYTES + 7 {
            text.push('x');
        }
        text.push_str("\")] fn long() {}\n");
        for at in 0..3 * BATCH + 5 {
            blaze_own::format_into!(&mut text, "pub fn f{at}(a: u8) -> u8 {{ a }}\n");
        }
        text
    }

    /// The names digests hashed side by side are, entry for entry, the definition: each
    /// entry's message through one hasher of its own. An outline's are made by
    /// `names_digests`, in batches that end at [`BATCH`] entries, at [`BATCH_BYTES`] and at
    /// the last entry; the fixture crosses each of the three.
    #[test]
    fn side_by_side_is_one_hasher_an_entry() -> Result<(), core::num::TryFromIntError> {
        let alloc = blaze_own::testing::heap().alloc();
        let text = with alloc = alloc { fixture() };
        let outline = outline(&text, alloc);
        assert!(outline.items().len() > 3 * BATCH + 40, "{} entries", outline.items().len());
        assert!(outline.errors().is_empty(), "{:?}", outline.errors());
        for (at, item) in outline.items().iter().enumerate() {
            let calls_macros =
                item.parent.map_or(true, |parent| lowered_one_by_one(outline.item(parent).detail));
            let one = with alloc = alloc {
                names_digest(&text, Edition::E2024.byte(), item, outline.attrs(item), calls_macros)
            };
            let index = ItemIndex(u32::try_from(at)?);
            assert_eq!(outline.names_digest(index), one, "entry {at}: {item:?}");
        }
        Ok(())
    }

    #[test]
    fn bare_test_and_bench_fn_body_edits_do_not_move_surface() {
        let alloc = blaze_own::testing::heap().alloc();
        let before =
            "#[test]\nfn my_test() { let x = 1; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let after =
            "#[test]\nfn my_test() { let x = 999; }\n#[bench]\nfn my_bench() { let y = 888; }\n";
        let o_before = outline(before, alloc);
        let o_after = outline(after, alloc);
        assert_eq!(
            o_before.surface(),
            o_after.surface(),
            "editing a bare #[test]/#[bench] plain fn body must not move Outline::surface()"
        );

        // Changing the attribute itself MUST still move Outline::surface().
        let attr_changed =
            "#[inline]\nfn my_test() { let x = 1; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let o_attr = outline(attr_changed, alloc);
        assert_ne!(
            o_before.surface(),
            o_attr.surface(),
            "changing #[test] attr must move Outline::surface()"
        );

        // Adding an item/macro inside the body (`body_holds_items = true`) MUST move surface.
        let with_item =
            "#[test]\nfn my_test() { struct Inner; }\n#[bench]\nfn my_bench() { let y = 2; }\n";
        let o_item = outline(with_item, alloc);
        assert_ne!(
            o_before.surface(),
            o_item.surface(),
            "adding an item inside #[test] body must move Outline::surface()"
        );

        // Parameterized `#[test(args)]` or non-`fn` `#[test] struct` MUST conservatively hash whole.
        let param_before = "#[test(foo)]\nfn p() { let x = 1; }\n";
        let param_after = "#[test(foo)]\nfn p() { let x = 2; }\n";
        assert_ne!(
            outline(param_before, alloc).surface(),
            outline(param_after, alloc).surface(),
            "#[test(args)] must hash the whole item into Outline::surface()"
        );
        let struct_before = "#[test]\nstruct S { a: u8 }\n";
        let struct_after = "#[test]\nstruct S { a: u16 }\n";
        assert_ne!(
            outline(struct_before, alloc).surface(),
            outline(struct_after, alloc).surface(),
            "#[test] on non-fn item must hash the whole item into Outline::surface()"
        );
    }

    #[test]
    fn std_expr_macros_in_fn_body_edits_do_not_move_surface() {
        let alloc = blaze_own::testing::heap().alloc();
        let before = "#[test]\nfn test_19_9() {\n    let x = 1;\n    assert_eq!(x, 1);\n    assert!(x != 2);\n    let s = format!(\"v={}\", x);\n    let v = vec![1, 2];\n    println!(\"{} {:?}\", s, v);\n}\n";
        let after = "#[test]\nfn test_19_9() {\n    let x = 42;\n    assert_eq!(x, 42);\n    assert!(x != 99);\n    let s = format!(\"val={} {}\", x, x + 1);\n    let v = vec![10, 20, 30];\n    println!(\"out={} {:?}\", s, v);\n}\n";
        let o_before = outline(before, alloc);
        let o_after = outline(after, alloc);
        assert_eq!(
            o_before.surface(),
            o_after.surface(),
            "editing expressions inside bare std expr macros in #[test] fn must not move Outline::surface()"
        );

        // Path-qualified `std::assert_eq!` MUST hash whole and move surface.
        let qual_before = "#[test]\nfn q() { std::assert_eq!(1, 1); }\n";
        let qual_after = "#[test]\nfn q() { std::assert_eq!(1, 2); }\n";
        assert_ne!(
            outline(qual_before, alloc).surface(),
            outline(qual_after, alloc).surface(),
            "path-qualified std::assert_eq! must hash whole into Outline::surface()"
        );

        // Non-std macro MUST hash whole and move surface.
        let custom_before = "fn c() { my_macro!(1); }\n";
        let custom_after = "fn c() { my_macro!(2); }\n";
        assert_ne!(
            outline(custom_before, alloc).surface(),
            outline(custom_after, alloc).surface(),
            "unknown macro call must hash whole into Outline::surface()"
        );

        // Item inside macro arg MUST hash whole and move surface.
        let arg_item_before = "fn a() { assert_eq!({ struct S; 1 }, 1); }\n";
        let arg_item_after = "fn a() { assert_eq!({ struct S; 2 }, 1); }\n";
        assert_ne!(
            outline(arg_item_before, alloc).surface(),
            outline(arg_item_after, alloc).surface(),
            "nested item inside std macro arg must hash whole into Outline::surface()"
        );
    }

    #[test]
    fn head_block_and_call_cfg_gates_move_names_digest() {
        let alloc = blaze_own::testing::heap().alloc();

        // Changing `#[cfg(any())]` -> `#[cfg(all())]` on a fn param around a scanned head block
        // (whose only macro is a bare std expr macro) MUST change `Outline::surface()`.
        let fn_off = "fn f(#[cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let fn_on = "fn f(#[cfg(all())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            file_items::outline(fn_off, Edition::E2024, alloc).surface(),
            file_items::outline(fn_on, Edition::E2024, alloc).surface(),
            "changing #[cfg] on a fn param around a scanned head block must move Outline::surface()"
        );

        // Moving `#[cfg(any())]` across a parameter comma MUST also move `Outline::surface()`.
        let fn_param0 = "fn f(#[cfg(any())] _: u8, _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let fn_param1 = "fn f(_: u8, #[cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            file_items::outline(fn_param0, Edition::E2024, alloc).surface(),
            file_items::outline(fn_param1, Edition::E2024, alloc).surface(),
            "moving #[cfg] from an unrelated param onto the scanned head block param must move Outline::surface()"
        );

        // Same for `#[cfg_attr(..., cfg(...))]` and tuple struct fields.
        let tup_off =
            "struct T(#[cfg_attr(all(), cfg(any()))] [u8; { matches!(0, 0) as usize }]);\n";
        let tup_on =
            "struct T(#[cfg_attr(all(), cfg(all()))] [u8; { matches!(0, 0) as usize }]);\n";
        assert_ne!(
            file_items::outline(tup_off, Edition::E2024, alloc).surface(),
            file_items::outline(tup_on, Edition::E2024, alloc).surface(),
            "changing #[cfg_attr(..., cfg(...))] on a tuple field around a scanned head block must move Outline::surface()"
        );

        // Direct head macro call gated by `#[cfg(...)]` or raw `#[r#cfg(...)]` MUST move `Outline::surface()`.
        let call_off = "fn f(#[cfg(any())] _: [u8; make_len!()]) {}\n";
        let call_on = "fn f(#[cfg(all())] _: [u8; make_len!()]) {}\n";
        assert_ne!(
            file_items::outline(call_off, Edition::E2024, alloc).surface(),
            file_items::outline(call_on, Edition::E2024, alloc).surface(),
            "changing #[cfg] on a direct head macro call must move Outline::surface()"
        );
        let raw_off = "fn f(#[r#cfg(any())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        let raw_on = "fn f(#[r#cfg(all())] _: [u8; { matches!(0, 0) as usize }]) {}\n";
        assert_ne!(
            file_items::outline(raw_off, Edition::E2024, alloc).surface(),
            file_items::outline(raw_on, Edition::E2024, alloc).surface(),
            "changing #[r#cfg] on a scanned head block param must move Outline::surface()"
        );

        // Round 15 P1 #5: editing arguments of a potentially shadowed std expr macro (`line!(A)`
        // -> `line!(B)`) inside ADT / alias / trait / fn signatures MUST move `Outline::surface()`.
        for (what, before, after) in [
            (
                "struct field",
                "struct S { x: [u8; line!(A)] }\n",
                "struct S { x: [u8; line!(B)] }\n",
            ),
            ("enum variant", "enum E { V([u8; line!(A)]) }\n", "enum E { V([u8; line!(B)]) }\n"),
            ("type alias", "type A = [u8; line!(A)];\n", "type A = [u8; line!(B)];\n"),
            (
                "trait where",
                "trait T where [(); line!(A)]: {}\n",
                "trait T where [(); line!(B)]: {}\n",
            ),
            ("fn signature", "fn f(_: [u8; line!(A)]) {}\n", "fn f(_: [u8; line!(B)]) {}\n"),
        ] {
            assert_ne!(
                file_items::outline(before, Edition::E2024, alloc).surface(),
                file_items::outline(after, Edition::E2024, alloc).surface(),
                "changing shadowed `line!(A)` -> `line!(B)` in {what} must move Outline::surface()"
            );
        }
    }

    #[test]
    fn body_elided_surface_digest_ignores_ordinary_stmts_around_inner_items_and_macros() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Plain fn body edit (including byte-length shift before downstream items) keeps
        //    `Outline::surface()` equal and preserves live item body span lookup in `FileItemsView`.
        let plain_before = "use crate::{Flags, Op, flags::FlagKind};\n\
            pub(super) fn unmodelled(op: Op, flags: Flags) -> Option<&'static str> {\n\
                if flags == Flags::NONE { return None; }\n\
                match op { _ => Some(\"x\") }\n\
            }\n\
            pub(super) fn inbounds_step(offset: i128) -> i128 { offset }\n";
        let plain_after = "use crate::{Flags, Op, flags::FlagKind};\n\
            pub(super) fn unmodelled(op: Op, flags: Flags) -> Option<&'static str> {\n\
                // Pure optimization hints never alter execution semantics.\n\
                let flags = flags.without(op.info().flags.of_kind(FlagKind::Hint));\n\
                if flags == Flags::NONE { return None; }\n\
                match op { _ => Some(\"y\") }\n\
            }\n\
            pub(super) fn inbounds_step(offset: i128) -> i128 { offset }\n";
        let o_plain_before = outline(plain_before, alloc);
        let o_plain_after = outline(plain_after, alloc);
        assert_eq!(
            o_plain_before.surface(),
            o_plain_after.surface(),
            "plain fn body edit must not move Outline::surface()"
        );
        // Downstream item's live range in the edited outline accurately slices `inbounds_step`.
        let down_before = o_plain_before.items().last().ok_or("inbounds_step before")?;
        let down_after = o_plain_after.items().last().ok_or("inbounds_step after")?;
        assert_eq!(down_before.range.of(plain_before), down_after.range.of(plain_after));
        assert!(
            down_after.range.start > down_before.range.start,
            "downstream byte offset shifted while surface stayed equal"
        );

        // 2. Ordinary statement/expression edits (including `*const`, `fn(u8)`, `#[allow]`,
        //    non-written blocks, and > 128 blocks) around inner items and custom/qualified
        //    macros MUST keep `Outline::surface()` equal.
        let rich_before = "\
            pub fn work(p: *const u8) -> usize {\n\
                use crate::helper::Thing;\n\
                const LIMIT: usize = 16;\n\
                static COUNT: usize = 1;\n\
                fn inner(x: u8) -> u8 { x + 1 }\n\
                struct Local { v: u8 }\n\
                impl Copy for Local {}\n\
                macro_rules! mk { ($e:expr) => { $e }; }\n\
                #[allow(clippy::too_many_lines)]\n\
                let a = 1usize;\n\
                let f: fn(u8) -> u8 = inner;\n\
                let _s = blaze_own::format_in!(buf, \"a={}\", a);\n\
                let _m = mk!(42);\n\
                let _d = include_str!(\"data.txt\");\n\
                if a > 0 { let b = a + 1; }\n\
                assert_eq!(a, 1);\n\
                a + LIMIT + COUNT + (f(0) as usize) + (p as usize)\n\
            }\n";
        let rich_after = "\
            pub fn work(p: *const u8) -> usize {\n\
                use crate::helper::Thing;\n\
                const LIMIT: usize = 16;\n\
                static COUNT: usize = 1;\n\
                fn inner(x: u8) -> u8 { x + 1 }\n\
                struct Local { v: u8 }\n\
                impl Copy for Local {}\n\
                macro_rules! mk { ($e:expr) => { $e }; }\n\
                #[allow(clippy::too_many_lines)]\n\
                let a = 999usize;\n\
                let extra_hint = a.wrapping_mul(3);\n\
                let f: fn(u8) -> u8 = inner;\n\
                let _s = blaze_own::format_in!(buf, \"a={}\", a);\n\
                let _m = mk!(42);\n\
                let _d = include_str!(\"data.txt\");\n\
                if extra_hint > 10 { let b = extra_hint + 2; if b > 0 { let c = b; } }\n\
                assert_eq!(extra_hint, 999);\n\
                extra_hint + LIMIT + COUNT + (f(1) as usize) + (p as usize)\n\
            }\n";
        assert_eq!(
            outline(rich_before, alloc).surface(),
            outline(rich_after, alloc).surface(),
            "editing ordinary statements around inner items, custom macros, and #[allow] must not move Outline::surface()"
        );

        // 3. Large function with > 128 non-written blocks + a custom macro call still elides
        //    ordinary statements without hitting any fixed block cap.
        let make_many_blocks = |val: &str| with alloc = alloc {
            let mut s = string(alloc);
            s.push_str("pub fn big() {\n");
            for _ in 0..140 {
                s.push_str("    if true { let _ = ");
                s.push_str(val);
                s.push_str("; }\n");
            }
            s.push_str("    my_macro!(keep);\n}\n");
            s
        };
        let big_before = make_many_blocks("1");
        let big_after = make_many_blocks("2");
        assert_eq!(
            outline(big_before.as_str(), alloc).surface(),
            outline(big_after.as_str(), alloc).surface(),
            "editing ordinary statements across > 128 non-written blocks must not move Outline::surface()"
        );
        Ok(())
    }

    #[test]
    fn body_elided_surface_digest_invalidates_on_every_name_affecting_edit() {
        let alloc = blaze_own::testing::heap().alloc();

        for (what, before, after) in [
            ("visibility pub", "fn f() { let x = 1; }\n", "pub fn f() { let x = 1; }\n"),
            ("item name", "fn f() { let x = 1; }\n", "fn g() { let x = 1; }\n"),
            (
                "top-level use",
                "use crate::A;\nfn f() { let x = 1; }\n",
                "use crate::B;\nfn f() { let x = 1; }\n",
            ),
            (
                "top-level #[cfg]",
                "#[cfg(unix)]\nfn f() { let x = 1; }\n",
                "#[cfg(windows)]\nfn f() { let x = 1; }\n",
            ),
            (
                "inner use",
                "fn f() { use crate::A; let x = 1; }\n",
                "fn f() { use crate::B; let x = 1; }\n",
            ),
            (
                "inner fn",
                "fn f() { fn h() { let a = 1; } let x = 1; }\n",
                "fn f() { fn h() { let a = 2; } let x = 1; }\n",
            ),
            (
                "inner const",
                "fn f() { const K: u8 = 1; let x = 1; }\n",
                "fn f() { const K: u8 = 2; let x = 1; }\n",
            ),
            (
                "inner static mut",
                "fn f() { static S: u8 = 1; let x = 1; }\n",
                "fn f() { static mut S: u8 = 1; let x = 1; }\n",
            ),
            (
                "inner struct",
                "fn f() { struct S; let x = 1; }\n",
                "fn f() { struct T; let x = 1; }\n",
            ),
            (
                "inner enum",
                "fn f() { enum E { A } let x = 1; }\n",
                "fn f() { enum E { B } let x = 1; }\n",
            ),
            (
                "inner trait",
                "fn f() { trait Tr {} let x = 1; }\n",
                "fn f() { trait Tr2 {} let x = 1; }\n",
            ),
            (
                "inner impl",
                "fn f() { impl Tr for A {} let x = 1; }\n",
                "fn f() { impl Tr for B {} let x = 1; }\n",
            ),
            (
                "inner type",
                "fn f() { type T = u8; let x = 1; }\n",
                "fn f() { type T = u16; let x = 1; }\n",
            ),
            ("inner mod", "fn f() { mod m {} let x = 1; }\n", "fn f() { mod n {} let x = 1; }\n"),
            (
                "inner extern",
                "fn f() { extern \"C\" { fn c(); } let x = 1; }\n",
                "fn f() { extern \"C\" { fn d(); } let x = 1; }\n",
            ),
            (
                "inner macro_rules!",
                "fn f() { macro_rules! m { () => { 1 }; } let x = 1; }\n",
                "fn f() { macro_rules! m { () => { 2 }; } let x = 1; }\n",
            ),
            (
                "custom macro call",
                "fn f() { let x = 1; blaze_own::format_in!(b, \"a\"); }\n",
                "fn f() { let x = 1; blaze_own::format_in!(b, \"b\"); }\n",
            ),
            (
                "include!",
                "fn f() { let x = 1; include!(\"a.rs\"); }\n",
                "fn f() { let x = 1; include!(\"b.rs\"); }\n",
            ),
            (
                "include_str!",
                "fn f() { let x = 1; let _ = include_str!(\"a.txt\"); }\n",
                "fn f() { let x = 1; let _ = include_str!(\"b.txt\"); }\n",
            ),
            (
                "include_bytes!",
                "fn f() { let x = 1; let _ = include_bytes!(\"a.bin\"); }\n",
                "fn f() { let x = 1; let _ = include_bytes!(\"b.bin\"); }\n",
            ),
            (
                "block #[cfg] around macro",
                "fn f() { #[cfg(unix)] { my_macro!(); } }\n",
                "fn f() { #[cfg(windows)] { my_macro!(); } }\n",
            ),
            (
                "block #[cfg] around inner fn",
                "fn f() { #[cfg(unix)] { fn h() {} } }\n",
                "fn f() { #[cfg(windows)] { fn h() {} } }\n",
            ),
            (
                "const unbraced macro",
                "const C: usize = 1 + my_macro!(a);\n",
                "const C: usize = 1 + my_macro!(b);\n",
            ),
            (
                "reorder macro_rules and call",
                "fn f() { macro_rules! m { () => {}; } m!(); }\n",
                "fn f() { m!(); macro_rules! m { () => {}; } }\n",
            ),
            (
                "move call into nested block",
                "fn f() { my_macro!(); if true {} }\n",
                "fn f() { if true { my_macro!(); } }\n",
            ),
        ] {
            assert_ne!(
                outline(before, alloc).surface(),
                outline(after, alloc).surface(),
                "editing {what} MUST move Outline::surface()"
            );
        }
    }
}
