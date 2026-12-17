use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::{Alloc, Bump, testing::bump};
use blaze_surface::{ChildModDecl, DirModuleError, Edition, WrittenVis, discover_dir_modules};
use blaze_zir::file_items::{Outline, outline};

use crate::{LowerDirModulesError, PositionOverflow, lower, lower_with_dir_modules};
use crate::task::{
    AttrOrder, Cfg, Files, Fragment, FragmentTokens, LowerCx, Lowered, ProcDecls, Tree, Where,
    key_of, root_key, walk,
};

const KRATE: CrateItemKey = CrateItemKey(ContentId([1; 32]));

/// Walk only the root source. Inline modules survive, external declarations are unwalked.
fn with_root<R>(
    text: &'static str,
    run: impl FnOnce(
        LowerCx<'_, 'static, Tree<'static, 'static>>,
        Fragment<'_, 'static>,
        Bump<'static>,
    ) -> R,
) -> R {
    struct Root(&'static str, Outline<'static>);

    impl Files<'static> for Root {
        fn find(&self, path: &str) -> Option<u32> {
            (path == "/src/lib.rs").then_some(0)
        }

        fn text(&self, _file: u32) -> &'static str {
            self.0
        }

        fn outline(&self, _file: u32) -> &Outline<'_> {
            &self.1
        }
    }

    let bump = bump();
    let edition = Edition::E2021;
    let files = Root(text, outline(text, edition, bump.alloc()));
    let cfg = Cfg::from_atoms(&[], bump.alloc());
    let tree = walk(&files, &cfg, KRATE, "root", 0, "/src", edition, bump);
    let cx = LowerCx {
        krate: KRATE,
        tools: &[],
        edition,
        cfg: &cfg,
        walked: &tree,
        procs: ProcDecls::Text,
        entry: false,
        harness: false,
        order: AttrOrder::Written,
    };
    let module = root_key(KRATE);
    let fragment = Fragment {
        synthetic_blocks: &[],
        module,
        owner: module,
        text,
        outline: &files.1,
        items: None,
        at: Where::File(0),
        depth: 0,
        made: false,
        members_of: None,
        written: "/src/lib.rs",
        kept: None,
        marks: None,
        tokens: FragmentTokens::None,
    };
    run(cx, fragment, bump)
}

fn lower_root(text: &'static str) -> Lowered<'static, 'static, 'static> {
    with_root(text, lower)
}

#[test]
fn directory_lowering_respects_written_names_and_reports_invalid_paths() {
    with_root("mod legacy;", |cx, fragment, bump| {
        let paths = ["src/pkg/legacy.rs", "src/pkg/new_child.rs", "src/other.rs"];
        let key = ItemKey(ContentId([8; 32]));
        let result = lower_with_dir_modules(cx, fragment, bump, &paths, "pkg", Alloc::global(), |child| {
            assert_eq!(child.path, "pkg/new_child");
            key
        });
        let Ok(lowered) = result else { panic!("valid inventory") };
        let [added] = lowered.decls.as_ref().mods.as_slice() else { panic!("one implicit child") };
        assert_eq!((added.name, added.module), ("new_child", key));

        let file = "../bad.rs";
        let invalid = lower_with_dir_modules(cx, fragment, bump, &[file], "pkg", Alloc::global(), |_| {
            panic!("invalid inventory requested a key")
        });
        assert_eq!(
            invalid.err(),
            Some(LowerDirModulesError::Discovery(DirModuleError::InvalidPath { file })),
        );
    });
}

#[test]
fn disabled_root_skips_implicit_children_but_empty_root_accepts_them() {
    let paths = ["child.rs"];
    let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
    let children = tree.children("");
    let mut disabled = lower_root("#![cfg(any())]");
    let merged = disabled.merge_dir_modules(children, |_| panic!("disabled root requested a key"));
    assert_eq!(merged, Ok(()));
    assert!(disabled.decls.as_ref().mods.is_empty());

    let mut enabled = lower_root("");
    let key = ItemKey(ContentId([6; 32]));
    assert_eq!(enabled.merge_dir_modules(children, |_| key), Ok(()));
    let [added] = enabled.decls.as_ref().mods.as_slice() else { panic!("one implicit child") };
    assert_eq!((added.name, added.module), ("child", key));
}

#[test]
fn explicit_kelvin_sign_reserves_ascii_k() {
    let mut lowered = lower_root("mod \u{212A} {}");
    let [written] = lowered.decls.as_ref().mods.as_slice() else { panic!("one written module") };
    let original = (written.name, written.module);
    let paths = ["K.rs", "other.rs"];
    let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
    let other = ItemKey(ContentId([7; 32]));
    let merged = lowered.merge_dir_modules(tree.children(""), |child| {
        assert_eq!(child.name, "other");
        other
    });
    assert_eq!(merged, Ok(()));
    let [kept, added] = lowered.decls.as_ref().mods.as_slice() else { panic!("only other added") };
    assert_eq!((kept.name, kept.module), original);
    assert_eq!((added.name, added.module), ("other", other));
}

#[test]
fn unwalked_explicit_modules_still_reserve_their_names() {
    let mut lowered = lower_root(r#"
        #[path = "missing.rs"] mod foo;
        mod bar;
        #[cfg(any())] mod disabled {}
    "#);
    assert!(lowered.decls.as_ref().mods.is_empty());
    let paths = ["foo.rs", "src/bar.rs", "disabled.rs", "other.rs"];
    let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
    let other = ItemKey(ContentId([2; 32]));
    let merged = lowered.merge_dir_modules(tree.children(""), |child| {
        assert_eq!(child.name, "other");
        other
    });
    assert_eq!(merged, Ok(()));
    let [added] = lowered.decls.as_ref().mods.as_slice() else { panic!("only the implicit child") };
    assert_eq!((added.name, added.module), ("other", other));
}

#[test]
fn explicit_mod_keeps_its_identity_and_source_order() {
    let mut lowered = lower_root("#[macro_use] pub mod foo {} macro_rules! m { () => {} }");
    let paths = ["src/lib.rs", "src/foo.rs", "src/z.rs", "src/a/b/c.rs"];
    let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
    let decls = lowered.decls.as_ref();
    let [explicit] = decls.mods.as_slice() else { panic!("one walked module") };
    let [rules] = decls.macro_rules.as_slice() else { panic!("one macro") };
    let foo = key_of(KRATE, root_key(KRATE), "mod", "foo", 0);
    let pos = explicit.pos;
    let last = rules.pos;
    assert!(pos < last);
    let children = tree.children("");
    let a = ItemKey(ContentId([3; 32]));
    let z = ItemKey(ContentId([4; 32]));
    let merged = lowered.merge_dir_modules(children, |child| {
        if child.path == "a" {
            assert_eq!(child.file, None);
            a
        } else {
            assert_eq!((child.path, child.file), ("z", Some("src/z.rs")));
            z
        }
    });
    assert_eq!(merged, Ok(()));
    assert_eq!(lowered.merge_dir_modules(children, |_| panic!("already present")), Ok(()));
    assert_eq!(lowered.decls.as_ref().mods.as_slice(), &[
        ChildModDecl { name: "foo", module: foo, vis: WrittenVis::Pub, macro_use: true, pos },
        ChildModDecl { name: "a", module: a, vis: WrittenVis::Private, macro_use: false, pos: last + 1 },
        ChildModDecl { name: "z", module: z, vis: WrittenVis::Private, macro_use: false, pos: last + 2 },
    ]);
}

#[test]
fn both_file_layouts_and_virtual_parents_use_only_direct_children() {
    for source in ["src/foo.rs", "src/foo/mod.rs"] {
        let paths = ["src/foo/bar.rs", "src/main.rs", "src/a/b/c.rs", source];
        let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
        for (parent, name, file) in [
            ("a", "b", None),
            ("a/b", "c", Some("src/a/b/c.rs")),
            ("foo", "bar", Some("src/foo/bar.rs")),
        ] {
            let mut lowered = lower_root("");
            let module = ItemKey(ContentId([5; 32]));
            let merged = lowered.merge_dir_modules(tree.children(parent), |child| {
                assert_eq!(child.file, file);
                module
            });
            assert_eq!(merged, Ok(()));
            assert_eq!(lowered.decls.as_ref().mods.as_slice(), &[
                ChildModDecl { name, module, vis: WrittenVis::Private, macro_use: false, pos: 0 },
            ]);
        }
    }
}

#[test]
fn position_overflow_neither_appends_a_prefix_nor_allocates_keys() {
    let paths = ["src/a.rs", "src/b.rs"];
    let Ok(tree) = discover_dir_modules(&paths, Alloc::global()) else { panic!("valid paths") };
    let mut lowered = lower_root("mod legacy {}");
    let [legacy] = lowered.decls.0.mods.as_mut_slice() else { panic!("one walked module") };
    legacy.pos = u32::MAX - 1;
    let merged = lowered.merge_dir_modules(tree.children(""), |_| panic!("no room"));
    assert_eq!(merged, Err(PositionOverflow));
    assert_eq!(lowered.decls.as_ref().mods.len(), 1);
    let result = super::finish_lowering(lowered, tree.children(""), |_| panic!("no room"));
    assert_eq!(result.err(), Some(LowerDirModulesError::PositionOverflow(PositionOverflow)));
}
