//! A synchronous closure can construct a future. Its await points and its locals belong
//! to the future, even when the closure itself is written inside another async body.

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowRefused;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
struct Token { n: u8 }

async fn borrowed() {
    let n = 7u8;
    let make = || async {
        let r = &n;
        async {}.await;
        *r
    };
}

async fn owned() {
    let make = || {
        let token = Token { n: 7 };
        async move {
            let r = &token;
            async {}.await;
            r.n
        }
    };
    async {}.await;
}

async fn conflict() {
    let make = || async {
        let mut n = 7u8;
        let shared = &n;
        async {}.await;
        let unique = &mut n;
        *shared
    };
}

async fn lending() {
    let mut n = 7u8;
    let make = async || {
        async {}.await;
        n += 1;
    };
}

fn main() {}
"#;

#[test]
fn awaits_in_callback_futures_belong_to_the_future() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/w5/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "w5", dir: "/w5/", root, files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"), panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");
    for name in ["borrowed", "owned", "conflict", "lending"] {
        let key = crate::must_some(names.items(0).find_map(|(key, _, _)| {
            (names.item_text(key)?.name == Some(name)).then_some(key)
        }), "fixture body");
        let item = crate::must_some(names.item_text(key), "body source").text;
        let mut flows = String::new();
        let (types, borrows) = world.check_borrows_shown(BodyRef::Free(key), &mut flows, alloc);
        assert!(types.is_clean() && types.undecided.is_empty() && types.reads.is_some(), "{name}: {types:?}");
        if name == "lending" {
            let Some(BorrowRefused::Lower(why)) = borrows.refused else { panic!("{name}: {borrows:?}") };
            assert_eq!(why.form, blaze_borrow::lower::Form::AsyncClosure);
            assert!(item[crate::must_ok(usize::try_from(why.range.start), "source offset")..crate::must_ok(usize::try_from(why.range.end), "source offset")].starts_with("async ||"));
            assert!(borrows.findings.is_empty(), "{borrows:?}");
            println!("lending: refused AsyncClosure");
            continue;
        }
        assert!(borrows.refused.is_none(), "{name}: {borrows:?}");
        // Each callback future suspends once. Only owned's outer body also suspends.
        // Front2 checks the nested bodies first, then the fn and its root block.
        let (nested, root) = crate::must_some(flows.split_once("flow of Owner:"), "fn flow");
        let suspended: Vec<_> = nested.split("flow of ").filter(|flow| flow.contains("suspend ->")).collect();
        assert_eq!(suspended.len(), 1, "{name}: {flows}");
        assert!(suspended[0].starts_with("AsyncBlock("), "{name}: {flows}");
        assert_eq!(suspended[0].matches("suspend ->").count(), 1, "{name}: {flows}");
        assert_eq!(root.matches("suspend ->").count(), usize::from(name == "owned"), "{name}: {flows}");
        if name == "conflict" {
            let [d] = &borrows.findings[..] else { panic!("expected one live-loan conflict: {borrows:?}") };
            assert_eq!(d.code, "E0502");
            assert_eq!(&item[crate::must_ok(usize::try_from(d.start), "source offset")..crate::must_ok(usize::try_from(d.end), "source offset")], "&mut n");
            println!("conflict: E0502 at &mut n");
        } else {
            assert!(borrows.is_clean(), "{name}: {borrows:?}");
            println!("{name}: clean");
        }
    }
}
