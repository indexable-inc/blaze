//! The crate's promises, each with its oracle:
//!
//! - [`ReadList::under`] accepts a list exactly when a model (written apart from the code: the
//!   globs as plain text tests) admits every entry and no path was seen two ways, refuses the
//!   first inadmissible entry in the order pushed by its kind, and on success holds each sight
//!   once in canonical order;
//! - the checked list's digest does not depend on the order things were seen in;
//! - a planted bug of each kind is caught by its invariant (controls);
//! - [`Mounts::resolve`] maps spellings to a root and a canonical path, and refuses an escape.

use core::fmt;

use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, CollectIn, DropWith, LinearGuard, String, Vec};
use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls};

use crate::{
    Digest, Glob, Limits, Mount, Mounts, Outside, PathError, ReadList, ReadListOpts, RelPath, Root, RootId, RootKind, Roots,
    RootsPlant, Seen, Unmounted, normalize_into,
};

#[test]
fn double_stars_are_wildcards_only_outside_escapes_and_classes() {
    for (pattern, name) in [(r"\**", "*name"), ("[**]", "*"), ("[!][:alpha:]**]", "4")] {
        let Ok(glob) = Glob::new(pattern) else { panic!("invalid glob {pattern}") };
        let Ok(path) = RelPath::new(name, 64) else { panic!("invalid path {name}") };
        assert!(glob.matches(path), "{pattern} against {name}");
    }
    for pattern in [r"\\**", r"\***", "[**]**", "[]**]x**", "[a-z]**"] {
        assert_eq!(Glob::new(pattern), Err(crate::GlobError::MixedDoubleStar));
    }
}

#[test]
fn anchored_globs_agree_with_path_patterns_at_component_boundaries() {
    for pattern in ["*", "*é", "*/x", "*é/x", "**/é", "**/é/x", "**", "é/x"] {
        let Ok(glob) = Glob::new(pattern) else { panic!("invalid glob {pattern}") };
        let Ok(oracle) = blaze_glob::path::PathPattern::new(pattern) else { panic!("invalid pattern {pattern}") };
        for name in ["", "x", "é", "aé", "é/x", "aé/x", "a/é", "a/é/x", "a/b/é/x", "a/b/x"] {
            let Ok(path) = RelPath::new(name, 64) else { panic!("invalid path {name}") };
            assert_eq!(glob.matches(path), oracle.matches(name), "{pattern} against {name}");
        }
    }
}

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

const PATHS: [&str; 10] =
    ["", "src", "src/lib.rs", "src/a/b.rs", "build.rs", "abi", "abi/x.json", "abi/x.txt", "abi/y/z.json", "README.md"];

/// The model of the package root's globs `src/**`, `build.rs`, `abi/*.json`, by plain text.
fn model_file(path: &str) -> bool {
    path.starts_with("src/")
        || path == "build.rs"
        || (path.starts_with("abi/") && !path["abi/".len()..].contains('/') && path.ends_with(".json"))
}

fn model_dir(path: &str) -> bool {
    path.is_empty() || path == "src" || path.starts_with("src/") || path == "abi"
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Tree,
    Package,
    Output,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum RootsBroken {
    /// An entry the model refuses was accepted.
    Admitted { path: &'static str },
    /// An entry the model admits was refused, or refused for another reason or entry.
    Refused { expected: Option<(&'static str, &'static str)>, got: (String<Alloc<'static>>, &'static str) },
    /// A path seen two ways was accepted.
    MovedMissed { path: &'static str },
    /// The checked entries are not the model's sorted set.
    Entries,
    /// Two orders of one run's sights gave two digests.
    Digest,
}

impl fmt::Display for RootsBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RootsBroken::Admitted { path } => write!(f, "`{path}` was accepted, and the model refuses it"),
            RootsBroken::Refused { expected, got } => write!(f, "the model expects {expected:?}, the check gave {got:?}"),
            RootsBroken::MovedMissed { path } => write!(f, "`{path}` was seen two ways and accepted"),
            RootsBroken::Entries => f.write_str("the checked entries are not the model's sorted set"),
            RootsBroken::Digest => f.write_str("two orders of one run gave two digests"),
        }
    }
}

blaze_sim::plants! {
    impl RootsPlant breaks RootsBroken {
        None,
        GlobsIgnored => RootsBroken::Admitted { .. },
        OutputReadable => RootsBroken::Admitted { .. },
        MovedKept => RootsBroken::MovedMissed { .. },
    }
}

fn why_name(why: Outside) -> &'static str {
    match why {
        Outside::UnknownRoot { .. } => "unknown root",
        Outside::NotDeclared { .. } => "not declared",
        Outside::OutputRead { .. } => "output read",
        Outside::Moved { .. } => "moved",
    }
}

fn seen_of(tape: &Tape) -> Seen {
    match tape.int_in(0u8..=4, "seen") {
        0 => Seen::Absent,
        1 => Seen::Listing { digest: Digest([1; 32]) },
        4 => Seen::Dir,
        n => Seen::File { digest: Digest([n; 32]), len: u64::from(n) },
    }
}

fn harness(error: impl fmt::Debug) -> Broken<RootsBroken> {
    Broken::Harness(blaze_own::format_in!(heap(), "{error:?}").as_str().into())
}

fn under_roots(tape: &Tape, plant: impl Planted<RootsPlant>) -> Result<(), Broken<RootsBroken>> {
    let globs = [
        Glob::new("src/**").map_err(harness)?,
        Glob::new("build.rs").map_err(harness)?,
        Glob::new("abi/*.json").map_err(harness)?,
    ];
    let mut kinds = tape.vec(1..=3, "roots", |t| match t.int_in(0u8..=2, "kind") {
        0 => Kind::Tree,
        1 => Kind::Package,
        _ => Kind::Output,
    });
    // At most one output: a second is a package.
    let mut seen_output = false;
    for kind in &mut kinds {
        match *kind {
            Kind::Output if seen_output => *kind = Kind::Package,
            Kind::Output => seen_output = true,
            Kind::Tree | Kind::Package => {}
        }
    }
    let root_list = kinds
        .iter()
        .map(|kind| Root {
            name: "drawn",
            kind: match kind {
                Kind::Tree => RootKind::Tree { tree: Digest([7; 32]) },
                Kind::Package => RootKind::Package { globs: &globs },
                Kind::Output => RootKind::Output,
            },
        })
        .collect_in(heap());
    let roots = Roots::new(root_list.as_slice()).map_err(harness)?;
    let reads = tape.vec(0..=8, "reads", |t| {
        let root = u16::from(t.int_in(0u8..=3, "root"));
        let path = PATHS[t.index(PATHS.len(), "path")];
        (root, path, seen_of(t))
    });
    // A path seen twice is mostly seen the same way: a move is rare.
    let mut reads = reads;
    for at in 1..reads.len() {
        if tape.coin("again") {
            let (root, path, seen) = reads[at - 1];
            reads[at] = (root, path, if tape.one_in(4, "moved") { seen_of(tape) } else { seen });
        }
    }
    // The model: the first inadmissible entry in the order pushed, else a move, else the set.
    let admits = |root: u16, path: &str, seen: Seen| -> Result<(), &'static str> {
        match kinds.get(usize::from(root)) {
            None => Err("unknown root"),
            Some(Kind::Output) => Err("output read"),
            Some(Kind::Tree) => Ok(()),
            Some(Kind::Package) => {
                let ok = match seen {
                    Seen::File { .. } => model_file(path),
                    Seen::Absent => model_file(path) || model_dir(path),
                    Seen::Listing { .. } | Seen::Dir => model_dir(path),
                };
                if ok { Ok(()) } else { Err("not declared") }
            }
        }
    };
    let expected_refusal = reads.iter().find_map(|&(root, path, seen)| admits(root, path, seen).err().map(|why| (path, why)));
    let mut set = reads.iter().copied().collect_in(heap());
    set.sort_unstable_by_key(|&(root, path, _)| (root, path.as_bytes()));
    // Two sights of one path agree when equal, or when one lists the directory the other saw.
    let agree = |a: Seen, b: Seen| a == b || matches!((a, b), (Seen::Listing { .. }, Seen::Dir) | (Seen::Dir, Seen::Listing { .. }));
    let moved = set
        .iter()
        .enumerate()
        .find(|&(at, a)| set[..at].iter().any(|b| b.0 == a.0 && b.1 == a.1 && !agree(a.2, b.2)))
        .map(|(_, a)| a.1);
    let mut list = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
    for &(root, path, seen) in &reads {
        list.push(RootId(root), RelPath::new(path, 4096).map_err(harness)?, seen).map_err(harness)?;
    }
    let got = list.under_planted(&roots, plant);
    match (expected_refusal, moved, got) {
        (Some((path, _)), _, Ok(_)) => return Err(Broken::Oracle(RootsBroken::Admitted { path })),
        (None, Some(path), Ok(_)) => return Err(Broken::Oracle(RootsBroken::MovedMissed { path })),
        (None, Some(_), Err(refused)) if matches!(refused.why(), Outside::Moved { .. }) => {
            let returned = refused.into_list();
            for &(root, path, seen) in &reads {
                let expected = reads.iter().filter(|&&read| read == (root, path, seen)).count();
                let actual = returned.entries().filter(|e| (e.root.0, e.path.as_str(), e.seen) == (root, path, seen)).count();
                if actual != expected {
                    return Err(Broken::Oracle(RootsBroken::Entries));
                }
            }
        }
        (expected, _, Err(refused)) => {
            let path = refused.entry().path.as_str();
            let why = why_name(refused.why());
            if expected != Some((path, why)) {
                let got = (String::from_str_in(path, heap()), why);
                return Err(Broken::Oracle(RootsBroken::Refused { expected, got }));
            }
        }
        (None, None, Ok(checked)) => {
            // A listing covers a sight of the same directory; then each path once.
            let listed = set.iter().filter(|e| matches!(e.2, Seen::Listing { .. })).map(|e| (e.0, e.1)).collect_in(heap());
            set.retain(|e| e.2 != Seen::Dir || !listed.contains(&(e.0, e.1)));
            set.dedup();
            let entries = checked.entries().map(|e| (e.root.0, e.path.as_str(), e.seen));
            if !entries.eq(set.iter().copied()) {
                return Err(Broken::Oracle(RootsBroken::Entries));
            }
            // The same sights pushed in reverse give the same digest.
            let mut again = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
            for &(root, path, seen) in reads.iter().rev() {
                again.push(RootId(root), RelPath::new(path, 4096).map_err(harness)?, seen).map_err(harness)?;
            }
            let again = again.under(&roots).map_err(harness)?;
            if again.digest() != checked.digest() {
                return Err(Broken::Oracle(RootsBroken::Digest));
            }
        }
    }
    Ok(())
}

#[test]
fn a_read_list_is_under_its_roots_exactly_when_the_model_says() {
    check(Config::cases(2000), |tape| under_roots(tape, NoPlant));
}

#[test]
fn every_roots_plant_is_caught_by_its_invariant() {
    controls(Config::cases(2000), |tape, plant: RootsPlant| under_roots(tape, plant));
}

#[test]
fn paths_have_one_spelling() {
    assert_eq!(RelPath::new("a/b", 64).map(RelPath::as_str), Ok("a/b"));
    assert_eq!(RelPath::new("/a", 64), Err(PathError::Absolute));
    assert_eq!(RelPath::new("a//b", 64), Err(PathError::EmptySegment));
    assert_eq!(RelPath::new("a/", 64), Err(PathError::EmptySegment));
    assert_eq!(RelPath::new("a/../b", 64), Err(PathError::DotSegment));
    assert_eq!(RelPath::new("abcd", 3), Err(PathError::TooLong { most: 3 }));
    let invalid = RelPath::from_bytes(b"a\xff", 64).map(|_| ());
    assert!(matches!(invalid, Err(PathError::NotUtf8(cause)) if cause.valid_up_to() == 1 && cause.error_len() == Some(1)));
    let mut out = Vec::new_in(heap());
    assert_eq!(normalize_into(b"a\xff", 64, &mut out), invalid);
    assert_eq!(Mounts::NONE.resolve(b"a\xff", 64, &mut out).map(|_| ()), invalid.map_err(Unmounted::Path));
    assert_eq!(normalize_into(b"a/./b//c/../d", 64, &mut out), Ok(()));
    assert_eq!(out.as_slice(), b"a/b/d");
    assert_eq!(normalize_into(b"a/../..", 64, &mut out), Err(PathError::Escapes));
    let mut refused = Vec::new_in(blaze_own::testing::FailAt::at(heap(), 0));
    assert!(matches!(
        normalize_into(b"a", 64, &mut refused),
        Err(PathError::Memory(blaze_own::AllocFailure::Refused { .. }))
    ));
}

#[test]
fn mounts_resolve_by_the_longest_spelling_and_refuse_an_escape() {
    let Ok(glob) = Glob::new("**") else { panic!("invalid glob") };
    let globs = [glob];
    let list = [
        Root { name: "workspace", kind: RootKind::Package { globs: &globs } },
        Root { name: "member", kind: RootKind::Tree { tree: Digest([2; 32]) } },
        Root { name: "out", kind: RootKind::Output },
    ];
    let Ok(roots) = Roots::new(&list) else { panic!("invalid workspace roots") };
    let mounts = [
        Mount { spelling: b"/workspace", root: RootId(0) },
        Mount { spelling: b"/workspace/member", root: RootId(1) },
        Mount { spelling: b"/out", root: RootId(2) },
    ];
    let Ok(mounts) = Mounts::new(&mounts, Some(b"/workspace/member"), &roots) else {
        panic!("invalid workspace mounts")
    };
    let mut out = Vec::new_in(heap());
    assert_eq!(mounts.resolve(b"/workspace/member/src/lib.rs", 64, &mut out), Ok(RootId(1)));
    assert_eq!(out.as_slice(), b"src/lib.rs");
    assert_eq!(mounts.resolve(b"abi/../Cargo.toml", 64, &mut out), Ok(RootId(1)));
    assert_eq!(out.as_slice(), b"Cargo.toml");
    assert_eq!(mounts.resolve(b"../Cargo.lock", 64, &mut out), Ok(RootId(0)));
    assert_eq!(out.as_slice(), b"Cargo.lock");
    assert_eq!(mounts.resolve(b"/workspace", 64, &mut out), Ok(RootId(0)));
    assert_eq!(out.as_slice(), b"");
    assert_eq!(mounts.resolve(b"/workspacex/a", 64, &mut out), Err(Unmounted::Outside));
    assert_eq!(mounts.resolve(b"/etc/passwd", 64, &mut out), Err(Unmounted::Outside));
    assert_eq!(mounts.resolve(b"../../../etc/passwd", 64, &mut out), Err(Unmounted::Path(PathError::Escapes)));
}

#[test]
fn globs_match_by_segments() {
    let path = |p| match RelPath::new(p, 64) {
        Ok(path) => path,
        Err(err) => panic!("invalid path {p}: {err:?}"),
    };
    let Ok(g) = Glob::new("src/**/*.rs") else { panic!("invalid recursive glob") };
    assert!(g.matches(path("src/lib.rs")));
    assert!(g.matches(path("src/a/b/c.rs")));
    assert!(!g.matches(path("src/a/b/c.txt")));
    assert!(!g.matches(path("other/lib.rs")));
    assert!(g.reaches(path("src/a")));
    assert!(!g.reaches(path("other")));
    assert_eq!(Glob::new("a**"), Err(crate::GlobError::MixedDoubleStar));
    assert_eq!(Glob::new("../x"), Err(crate::GlobError::NotRelative));
    // The language is blaze-glob's path patterns: a class, and a class never closed refused.
    let Ok(class) = Glob::new("src/[ab].rs") else { panic!("invalid class glob") };
    assert!(class.matches(path("src/b.rs")));
    assert_eq!(
        Glob::new("src/[ab.rs"),
        Err(crate::GlobError::Pattern(blaze_glob::path::PathPatternError::UnclosedClass { at: 4 }))
    );
    assert_eq!(Glob::new(""), Err(crate::GlobError::Pattern(blaze_glob::path::PathPatternError::Empty)));
}

#[test]
fn roots_and_read_list_handle_more_than_255_roots_and_enforce_cap() {
    with alloc = heap() { check_many_roots() }
}

fn check_many_roots() using alloc: Alloc<'_> {
    let Ok(glob) = Glob::new("**") else { panic!("glob") };
    let globs = [glob];
    let mut list = LinearGuard::new(CapVec::with_capacity(300), |v| v.drop_with(alloc));
    let mut spellings = LinearGuard::new(CapVec::<CapString>::with_capacity(300), |v| v.drop_with_alloc_elems(alloc));
    for idx in 0..298usize {
        list.push(Root { name: "tree", kind: RootKind::Tree { tree: Digest([u8::try_from(idx & 0xff).unwrap_or(0); 32]) } });
        let mut s = CapString::with_capacity(13);
        s.push_str("/sysroot/d");
        let digits = [
            b'0' + u8::try_from((idx / 100) % 10).unwrap_or(0),
            b'0' + u8::try_from((idx / 10) % 10).unwrap_or(0),
            b'0' + u8::try_from(idx % 10).unwrap_or(0),
        ];
        if let Ok(tail) = core::str::from_utf8(&digits) {
            s.push_str(tail);
        }
        spellings.push(s);
    }
    list.push(Root { name: "pkg", kind: RootKind::Package { globs: &globs } });
    spellings.push(CapString::from_str("/pkg"));
    list.push(Root { name: "out", kind: RootKind::Output });
    spellings.push(CapString::from_str("/out"));

    let roots = match Roots::new(list.as_slice()) {
        Ok(roots) => roots,
        Err(err) => panic!("300 roots must succeed: {err:?}"),
    };
    assert_eq!(roots.len(), 300);
    assert_eq!(roots.output(), Some(RootId(299)));
    assert_eq!(roots.iter().count(), 300);
    assert_eq!(roots.iter().nth(256).map(|(id, _)| id), Some(RootId(256)));
    assert_eq!(roots.iter().last().map(|(id, _)| id), Some(RootId(299)));

    // Roots::digest must not clamp root count at 255.
    let Ok(roots_256) = Roots::new(&list.as_slice()[..256]) else { panic!("256 roots") };
    let Ok(roots_257) = Roots::new(&list.as_slice()[..257]) else { panic!("257 roots") };
    assert_ne!(roots_256.digest(), roots_257.digest());
    assert_ne!(roots_257.digest(), roots.digest());

    let mut mount_list = LinearGuard::new(CapVec::with_capacity(spellings.len()), |v| v.drop_with(alloc));
    for (at, spelling) in spellings.iter().enumerate() {
        let Ok(id) = RootId::from_index(at) else { panic!("valid root id") };
        mount_list.push(Mount { spelling: spelling.as_str().as_bytes(), root: id });
    }
    let mounts = match Mounts::new(mount_list.as_slice(), Some(b"/pkg"), &roots) {
        Ok(mounts) => mounts,
        Err(err) => panic!("300 mounts must succeed: {err:?}"),
    };
    let mut rel = Vec::new_in(alloc);
    assert_eq!(mounts.resolve(b"/sysroot/d256/stdio.h", 4096, &mut rel), Ok(RootId(256)));
    assert_eq!(rel.as_slice(), b"stdio.h");
    assert_eq!(mounts.resolve(b"/sysroot/d297/limits.h", 4096, &mut rel), Ok(RootId(297)));
    assert_eq!(rel.as_slice(), b"limits.h");
    mount_list[299].spelling = spellings[255].as_str().as_bytes();
    assert_eq!(
        Mounts::new(mount_list.as_slice(), None, &roots),
        Err(crate::MountsError::Twice { first: 255, second: 299 })
    );
    // A duplicate inside the second block precedes the cross-block collision.
    mount_list[258].spelling = spellings[256].as_str().as_bytes();
    assert_eq!(
        Mounts::new(mount_list.as_slice(), None, &roots),
        Err(crate::MountsError::Twice { first: 256, second: 258 })
    );

    // Checked::digest must distinguish RootId(0) from RootId(256) (no u8 truncation).
    let file = Seen::File { digest: Digest([9; 32]), len: 42 };
    let Ok(path) = RelPath::new("stdio.h", 4096) else { panic!("rel") };
    let mut read_a = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc });
    assert_eq!(read_a.push(RootId(0), path, file), Ok(()), "push 0");
    let Ok(checked_a) = read_a.under(&roots) else { panic!("under 0") };
    let mut read_b = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc });
    assert_eq!(read_b.push(RootId(256), path, file), Ok(()), "push 256");
    let Ok(checked_b) = read_b.under(&roots) else { panic!("under 256") };
    assert_ne!(checked_a.digest(), checked_b.digest());

    // Negative control: MOST_ROOTS + 1 must fail cleanly with RootsError::TooMany.
    assert_eq!(RootId::from_index(crate::MOST_ROOTS), Err(crate::RootsError::TooMany { most: crate::MOST_ROOTS }));
    let mut over = LinearGuard::new(CapVec::with_capacity(crate::MOST_ROOTS + 1), |v| v.drop_with(alloc));
    for _ in 0..=crate::MOST_ROOTS {
        over.push(Root { name: "t", kind: RootKind::Tree { tree: Digest([0; 32]) } });
    }
    assert_eq!(Roots::new(over.as_slice()), Err(crate::RootsError::TooMany { most: crate::MOST_ROOTS }));
}

#[test]
fn mounts_validate_cwd_once_and_report_the_first_duplicate_in_input_order() {
    assert_eq!(
        Mounts::new(&[], Some(b"/bad/.."), &Roots::NONE),
        Err(crate::MountsError::Spelling { at: 0 })
    );
    let list = [
        Root { name: "base", kind: RootKind::Tree { tree: Digest([1; 32]) } },
        Root { name: "nested", kind: RootKind::Tree { tree: Digest([2; 32]) } },
    ];
    let Ok(roots) = Roots::new(&list) else { panic!("invalid nested roots") };
    let paths: [&[u8]; 18] = [
        b"/z", b"/", b"/ab", b"/a", b"/e", b"/g", b"/h", b"/i", b"/j",
        b"/k", b"/l", b"/m", b"/n", b"/o", b"/p", b"/q", b"/r", b"/s",
    ];
    let mut entries = paths.map(|spelling| Mount { spelling, root: RootId(0) });
    entries[3].root = RootId(1);
    let Ok(mounts) = Mounts::new(&entries, Some(b"/"), &roots) else { panic!("invalid mounts") };
    assert_eq!(mounts.spelling_of(RootId(0)), Some(&b"/z"[..]));
    let mut out = Vec::new_in(heap());
    assert_eq!(mounts.resolve(b"//a/b/../", 0, &mut out), Ok(RootId(1)));
    assert!(out.is_empty());
    assert_eq!(mounts.resolve(b"abc/", 3, &mut out), Ok(RootId(0)));
    assert_eq!(out.as_slice(), b"abc");
    entries[15].spelling = b"/z";
    entries[16].spelling = b"/a";
    entries[17].spelling = b"/bad/";
    assert_eq!(
        Mounts::new(&entries, None, &roots),
        Err(crate::MountsError::Twice { first: 0, second: 15 })
    );
}

#[test]
fn read_list_enforces_local_path_limit_and_reclaims_duplicate_text() {
    let limits = Limits { most_entries: 6, most_path: 2, most_text: 5 };
    let mut list = ReadList::new(ReadListOpts { limits, alloc: heap() });
    let id = RootId(0);
    let Ok(long) = RelPath::new("abc", 8) else { panic!("invalid long path") };
    assert_eq!(list.push(id, long, Seen::Absent), Err(crate::Full::Text { most: 2 }));
    assert!(list.is_empty());
    let trees = [Root { name: "tree", kind: RootKind::Tree { tree: Digest([3; 32]) } }];
    let Ok(roots) = Roots::new(&trees) else { panic!("invalid tree roots") };
    for name in ["z", "z", "", "é", "a"] {
        let Ok(path) = RelPath::new(name, 2) else { panic!("invalid path {name}") };
        assert_eq!(list.push(id, path, Seen::Dir), Ok(()));
    }
    let Ok(checked) = list.under(&roots) else { panic!("initial reads refused") };
    let mut list = checked.into_list();
    assert!(list.entries().map(|e| e.path.as_str()).eq(["", "a", "z", "é"]));
    let Ok(b) = RelPath::new("b", 2) else { panic!("invalid path b") };
    let Ok(c) = RelPath::new("c", 2) else { panic!("invalid path c") };
    assert_eq!(list.push(id, b, Seen::Dir), Ok(()));
    assert_eq!(list.push(id, c, Seen::Dir), Err(crate::Full::Text { most: 5 }));
    let Ok(checked) = list.under(&roots) else { panic!("compacted reads refused") };
    assert!(checked.entries().map(|e| e.path.as_str()).eq(["", "a", "b", "z", "é"]));
}

#[test]
fn later_conflict_returns_even_the_duplicates_skipped_during_compaction() {
    let trees = [Root { name: "tree", kind: RootKind::Tree { tree: Digest([3; 32]) } }];
    let Ok(roots) = Roots::new(&trees) else { panic!("invalid tree roots") };
    let mut list = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
    let root = RootId(0);
    let file = Seen::File { digest: Digest([7; 32]), len: 9 };
    let reads = [("a", Seen::Dir), ("a", Seen::Dir), ("b", file), ("c", file), ("c", Seen::Absent)];
    for (name, seen) in reads {
        let Ok(path) = RelPath::new(name, 1) else { panic!("invalid path {name}") };
        assert_eq!(list.push(root, path, seen), Ok(()));
    }
    let refused = match list.under(&roots) {
        Ok(_) => panic!("a file and an absence at c must conflict"),
        Err(refused) => refused,
    };
    assert_eq!(refused.why(), Outside::Moved { root });
    let Ok(path) = RelPath::new("c", 1) else { panic!("invalid path c") };
    assert_eq!(refused.entry(), crate::Entry { root, path, seen: Seen::Absent });
    let returned = refused.into_list();
    assert_eq!(returned.len(), reads.len());
    for (name, seen) in reads {
        let count = returned.entries().filter(|e| e.root == root && e.path.as_str() == name && e.seen == seen).count();
        assert_eq!(count, reads.iter().filter(|&&read| read == (name, seen)).count());
    }
}
