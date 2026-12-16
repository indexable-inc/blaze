//! A git commit's submodules (D230): `.gitmodules` read for the gitlinks the record has, each
//! URL resolved against the superproject's and held to the plan's URL rule, each a unit of the
//! commit its gitlink pins.

use blaze_git_fetch::Oid;

use crate::pack::{Builder, Kind, Limits, Mode, PackView};
use crate::plan::Unit;
use crate::submodule::{SubmoduleRefused, gitmodules, resolve_url, submodules};

const FLECS: [u8; 20] = [0xf1; 20];
const PARENT: &str = "https://github.com/indexable-inc/flecs-opinionated";

/// A git commit's record with `files`; a `Mode::Submodule` row's bytes are its commit.
fn record(files: &[(&str, Mode, &[u8])]) -> blaze_own::Vec<u8, blaze_own::Alloc<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    let total: u64 = files.iter().map(|(_, _, bytes)| bytes.len() as u64).sum();
    let limits = Limits { most_files: 64, most_bytes: 1 << 20, most_path: 256 };
    let mut builder = Builder::new(Kind::Git, [0x95; 32], limits, total, alloc).expect("a builder");
    for &(path, mode, bytes) in files {
        builder.file(path, mode, bytes).expect("a row");
    }
    builder.finish().expect("a record")
}

/// flecs-opinionated's own `.gitmodules` (at 959ccd4) and gitlink: one submodule, its commit
/// the gitlink's, its URL the file's, its unit that commit's. CONTROL (rule 23): drop the
/// gitlink row and nothing is fetched (a `.gitmodules` entry alone is not a submodule, as in
/// Cargo). Prints nothing; passes.
#[test]
fn a_gitlink_named_by_gitmodules_is_a_unit_of_its_pinned_commit() {
    let alloc = blaze_own::testing::heap().alloc();
    let gitmodules_text = b"[submodule \"vendor/flecs\"]\n\tpath = vendor/flecs\n\turl = https://github.com/SanderMertens/flecs.git\n";
    let bytes = record(&[(".gitmodules", Mode::File, gitmodules_text), ("crates/flecs-c/build.rs", Mode::File, b"fn main() {}\n"), ("vendor/flecs", Mode::Submodule, &FLECS)]);
    let view = PackView::open(&bytes).expect("a record");
    let found = submodules(&view, PARENT, alloc).expect("its submodules");
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].path, found[0].commit, found[0].url.as_str()), ("vendor/flecs", Oid(FLECS), "https://github.com/SanderMertens/flecs.git"));
    assert!(matches!(found[0].unit(), Unit::Git { repo: "https://github.com/SanderMertens/flecs.git", commit, packages: 0 } if commit == Oid(FLECS)));

    let no_link = record(&[(".gitmodules", Mode::File, gitmodules_text)]);
    assert!(submodules(&PackView::open(&no_link).expect("a record"), PARENT, alloc).expect("none").is_empty());
}

#[test]
fn declarations_keep_file_order_but_resolution_follows_gitlinks() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "[submodule \"z\"]\npath = z\nurl = ../z.git\n[submodule \"a\"]\npath = a\nurl = ../a.git\n";
    let pairs = gitmodules(text, alloc).expect("read");
    assert_eq!(pairs.as_slice(), &[("z", "../z.git"), ("a", "../a.git")]);
    let bytes = record(&[
        (".gitmodules", Mode::File, text.as_bytes()),
        ("a", Mode::Submodule, &FLECS),
        ("m", Mode::Submodule, &FLECS),
        ("z", Mode::Submodule, &FLECS),
    ]);
    let found = submodules(&PackView::open(&bytes).expect("a record"), PARENT, alloc).expect("resolve");
    assert_eq!(found.len(), 2);
    assert_eq!((found[0].path, found[0].url.as_str()), ("a", "https://github.com/indexable-inc/a.git"));
    assert_eq!((found[1].path, found[1].url.as_str()), ("z", "https://github.com/indexable-inc/z.git"));
}

#[test]
fn repeated_submodule_keys_report_the_line_of_the_repeat() {
    let alloc = blaze_own::testing::heap().alloc();
    for text in [
        "[submodule \"a\"]\npath = a\nurl = ../a.git\nPATH = b\n",
        "[submodule \"a\"]\nurl = ../a.git\npath = a\nUrl = ../b.git\n",
    ] {
        assert_eq!(gitmodules(text, alloc).err(), Some(SubmoduleRefused::Line { line: 4 }));
    }
}

/// A relative URL is resolved against the superproject's (git's `resolve_relative_url`), and
/// every result is held to the plan's https rule. Each refusal is a control on the rule that
/// makes it. Prints nothing; passes.
#[test]
fn a_submodule_url_is_resolved_against_its_parent_and_held_to_https() {
    let alloc = blaze_own::testing::heap().alloc();
    let url = |written: &str| resolve_url(PARENT, written, alloc).map(|it| it.as_str().to_owned());
    assert_eq!(url("../flecs.git").as_deref(), Some("https://github.com/indexable-inc/flecs.git"));
    assert_eq!(url("./sub").as_deref(), Some("https://github.com/indexable-inc/flecs-opinionated/sub"));
    assert_eq!(url("../../other/x.git").as_deref(), Some("https://github.com/other/x.git"));
    assert_eq!(url("../../../x.git"), None, "climbs past the host");
    assert_eq!(url("git@github.com:a/b.git"), None, "ssh");
    assert_eq!(url("https://user@github.com/a/b"), None, "credentials");
    assert_eq!(url("http://github.com/a/b"), None, "not https");
    assert_eq!(url("https://github.com/a/../b"), None, "`..` in an absolute URL");
}

/// `.gitmodules` forms: comments, quotes, other sections and keys are read as git-config reads
/// them; what git-config would read differently (an escape, an include, an unclosed section)
/// is refused by its line, never guessed. Two entries of one path are refused. A gitlink
/// whose URL is refused names its path. Prints nothing; passes.
#[test]
fn gitmodules_is_read_or_refused_by_line() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "# a comment\n[core]\n\turl = https://not.a/submodule\n[submodule \"a\"]\n\tpath = \"vendor/a\" ; why\n\tURL = https://github.com/x/a.git\n\tbranch = main\n[submodule \"b\"]\n\tpath = vendor/b\n";
    let pairs = gitmodules(text, alloc).expect("read");
    assert_eq!(pairs.as_slice(), &[("vendor/a", "https://github.com/x/a.git")], "b gives no url; core is not a submodule");
    assert_eq!(gitmodules("[submodule \"a\"]\n\tpath = a\\\n", alloc).err(), Some(SubmoduleRefused::Line { line: 2 }));
    assert_eq!(gitmodules("[include]\n\tpath = x\n", alloc).err(), Some(SubmoduleRefused::Line { line: 1 }));
    assert_eq!(gitmodules("[submodule \"a\"\n", alloc).err(), Some(SubmoduleRefused::Line { line: 1 }));

    let twice = b"[submodule \"a\"]\npath = v\nurl = https://github.com/x/a\n[submodule \"b\"]\npath = v\nurl = https://github.com/x/b\n";
    let bytes = record(&[(".gitmodules", Mode::File, twice), ("v", Mode::Submodule, &FLECS)]);
    assert_eq!(submodules(&PackView::open(&bytes).expect("a record"), PARENT, alloc).err(), Some(SubmoduleRefused::TwoEntries { path: "v" }));

    let ssh = b"[submodule \"a\"]\npath = v\nurl = git@github.com:x/a.git\n";
    let bytes = record(&[(".gitmodules", Mode::File, ssh), ("v", Mode::Submodule, &FLECS)]);
    assert_eq!(submodules(&PackView::open(&bytes).expect("a record"), PARENT, alloc).err(), Some(SubmoduleRefused::Url { path: "v" }));
}
