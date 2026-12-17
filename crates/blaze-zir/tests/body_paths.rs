use blaze_zir::body_paths::*;

mod tests {
    use blaze_surface::PathKind;

    use super::{
        InputMark, UseBinding, call_path, input_mark, item_name, macro_rules_parts, use_bindings,
    };
    use blaze_zir::nested::{NestedKind, scan};

    fn alloc() -> blaze_own::Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    type Row<'t> = (PathKind, &'t [&'t str], Option<&'t str>);

    fn check_bindings(item: &str, kind: NestedKind, expected: &[Row<'_>]) {
        let mut seen = 0;
        let whole = use_bindings(item, kind, alloc(), &mut |b: UseBinding<'_>| {
            assert_eq!((b.path.kind, b.path.segments(), b.binds), expected[seen]);
            seen += 1;
        });
        assert!(whole);
        assert_eq!(seen, expected.len());
    }

    /// Each form of a block `use` binds what the Reference says; a form not read is `None`
    /// (the twin: a trailing token after the tree).
    #[test]
    fn a_block_use_binds_its_names() {
        check_bindings(
            "use dep::emits_impl as format;", NestedKind::Use,
            &[(PathKind::Plain, &["dep", "emits_impl"], Some("format"))],
        );
        check_bindings(
            "pub(crate) use ::a::{self, b::c as d, e::*};", NestedKind::Use,
            &[
                (PathKind::Abs, &["a"], Some("a")),
                (PathKind::Abs, &["a", "b", "c"], Some("d")),
                (PathKind::Abs, &["a", "e"], None),
            ],
        );
        check_bindings(
            "use super::super::m;", NestedKind::Use,
            &[(PathKind::Super(2), &["m"], Some("m"))],
        );
        check_bindings(
            "extern crate serde as _serde;", NestedKind::ExternCrate,
            &[(PathKind::Abs, &["serde"], Some("_serde"))],
        );
        assert!(!use_bindings("use a::b c;", NestedKind::Use, alloc(), &mut |_| {}));
    }

    /// A call's path after its attributes, and whether they are inert; its input's first mark,
    /// with a nested call proven safe read through and one not proven named by its range.
    #[test]
    fn a_call_s_path_and_input() -> Result<(), &'static str> {
        let text = "fn f() { #[cfg(x)] a::m!(1); n!(g!(2) + 3); p!(impl X for Y {}); q!(h!(4)); r!(x.union(y)); }";
        let heap = alloc();
        let nested = with alloc = heap { scan(text) };
        let calls = &nested.calls;
        let (path, inert) = call_path(text, &calls[0], heap).ok_or("missing path for a::m!")?;
        assert_eq!((path.kind, path.segments()), (PathKind::Plain, &["a", "m"][..]));
        assert!(inert, "a cfg is inert");
        let safe = &mut |p: super::WrittenPath<'_>, _: blaze_surface::Range| p.segments() != ["h"];
        assert_eq!(input_mark(text, &calls[1], safe, heap), None, "g! is proven safe");
        assert_eq!(input_mark(text, &calls[2], safe, heap), Some(InputMark::ItemWord("impl")));
        assert!(
            matches!(input_mark(text, &calls[3], safe, heap), Some(InputMark::Call(_))),
            "h! is not proven"
        );
        assert_eq!(
            input_mark(text, &calls[4], safe, heap),
            None,
            "a method named union is no item"
        );
        Ok(())
    }

    #[test]
    fn a_block_item_s_name() {
        let heap = alloc();
        assert_eq!(
            item_name("#[derive(Clone)] pub(crate) struct S { a: u8 }", NestedKind::Struct, heap),
            Some("S")
        );
        assert_eq!(item_name("pub const unsafe fn g() {}", NestedKind::Fn, heap), Some("g"));
        assert_eq!(item_name("static mut N: u8 = 0;", NestedKind::Static, heap), Some("N"));
        assert_eq!(
            macro_rules_parts("macro_rules! local { () => {} }", heap),
            Some(("local", "{ () => {} }"))
        );
    }
}
