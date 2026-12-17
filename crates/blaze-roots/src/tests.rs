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
use std::{string::String, vec::Vec as StdVec};

use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, DropWith, LinearGuard, Vec};
use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls};

use crate::{
    Digest, Glob, Limits, Mount, Mounts, Outside, PathError, ReadList, ReadListOpts, RelPath, Root, RootId, RootKind, Roots,
    RootsPlant, Seen, Unmounted, normalize_into,
};

#[test]
fn double_stars_are_wildcards_only_outside_escapes_and_classes() {
    let path = |p| RelPath::new(p, 64).unwrap();
    assert!(Glob::new(r"\**").unwrap().matches(path("*name")));
    assert!(Glob::new("[**]").unwrap().matches(path("*")));
    assert!(Glob::new("[!][:alpha:]**]").unwrap().matches(path("4")));
    for pattern in [r"\\**", r"\***", "[**]**", "[]**]x**", "[a-z]**"] {
        assert_eq!(Glob::new(pattern), Err(crate::GlobError::MixedDoubleStar));
    }
}

#[test]
fn anchored_globs_agree_with_path_patterns_at_component_boundaries() {
    for pattern in ["*", "*é", "*/x", "*é/x", "**/é", "**/é/x", "**", "é/x"] {
        let glob = Glob::new(pattern).unwrap();
        let oracle = blaze_glob::path::PathPattern::new(pattern).unwrap();
        for name in ["", "x", "é", "aé", "é/x", "aé/x", "a/é", "a/é/x", "a/b/é/x", "a/b/x"] {
            assert_eq!(glob.matches(RelPath::new(name, 64).unwrap()), oracle.matches(name), "{pattern} against {name}");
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
    Admitted { path: String },
    /// An entry the model admits was refused, or refused for another reason or entry.
    Refused { expected: Option<(String, &'static str)>, got: Option<(String, &'static str)> },
    /// A path seen two ways was accepted.
    MovedMissed { path: String },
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

fn under_roots(tape: &Tape, plant: impl Planted<RootsPlant>) -> Result<(), Broken<RootsBroken>> {
    let globs = [Glob::new("src/**").unwrap(), Glob::new("build.rs").unwrap(), Glob::new("abi/*.json").unwrap()];
    let kinds = tape.vec(1..=3, "roots", |t| match t.int_in(0u8..=2, "kind") {
        0 => Kind::Tree,
        1 => Kind::Package,
        _ => Kind::Output,
    });
    // At most one output: a second is a package.
    let mut seen_output = false;
    let kinds: StdVec<Kind> = kinds
        .into_iter()
        .map(|kind| match kind {
            Kind::Output if seen_output => Kind::Package,
            Kind::Output => {
                seen_output = true;
                Kind::Output
            }
            other => other,
        })
        .collect();
    let root_list: StdVec<Root<'_>> = kinds
        .iter()
        .map(|kind| Root {
            name: "drawn",
            kind: match kind {
                Kind::Tree => RootKind::Tree { tree: Digest([7; 32]) },
                Kind::Package => RootKind::Package { globs: &globs },
                Kind::Output => RootKind::Output,
            },
        })
        .collect();
    let roots = Roots::new(&root_list).map_err(|e| Broken::Harness(std::format!("{e:?}")))?;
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
    let expected_refusal = reads.iter().find_map(|&(root, path, seen)| admits(root, path, seen).err().map(|why| (String::from(path), why)));
    let mut set: StdVec<(u16, &str, Seen)> = reads.clone();
    set.sort_by(|a, b| (a.0, a.1.as_bytes()).cmp(&(b.0, b.1.as_bytes())));
    // Two sights of one path agree when equal, or when one lists the directory the other saw.
    let agree = |a: Seen, b: Seen| a == b || matches!((a, b), (Seen::Listing { .. }, Seen::Dir) | (Seen::Dir, Seen::Listing { .. }));
    let moved = set
        .iter()
        .enumerate()
        .find(|&(at, a)| set[..at].iter().any(|b| b.0 == a.0 && b.1 == a.1 && !agree(a.2, b.2)))
        .map(|(_, a)| String::from(a.1));
    let mut list = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
    for &(root, path, seen) in &reads {
        list.push(RootId(root), RelPath::new(path, 4096).unwrap(), seen).map_err(|e| Broken::Harness(std::format!("{e:?}")))?;
    }
    let got = list.under_planted(&roots, plant);
    match (expected_refusal, &moved, got) {
        (Some(expected), _, Err(refused)) => {
            let got = (String::from(refused.entry().path.as_str()), why_name(refused.why()));
            if got != expected {
                return Err(Broken::Oracle(RootsBroken::Refused { expected: Some(expected), got: Some(got) }));
            }
        }
        (Some((path, _)), _, Ok(_)) => return Err(Broken::Oracle(RootsBroken::Admitted { path })),
        (None, Some(path), Ok(_)) => return Err(Broken::Oracle(RootsBroken::MovedMissed { path: path.clone() })),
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
        (None, _, Err(refused)) => {
            let got = Some((String::from(refused.entry().path.as_str()), why_name(refused.why())));
            return Err(Broken::Oracle(RootsBroken::Refused { expected: None, got }));
        }
        (None, None, Ok(checked)) => {
            // A listing covers a sight of the same directory; then each path once.
            let listed: StdVec<(u16, &str)> = set.iter().filter(|e| matches!(e.2, Seen::Listing { .. })).map(|e| (e.0, e.1)).collect();
            set.retain(|e| e.2 != Seen::Dir || !listed.contains(&(e.0, e.1)));
            set.dedup();
            let entries: StdVec<(u16, String, Seen)> = checked.entries().map(|e| (e.root.0, String::from(e.path.as_str()), e.seen)).collect();
            let model: StdVec<(u16, String, Seen)> = set.iter().map(|&(r, p, s)| (r, String::from(p), s)).collect();
            if entries != model {
                return Err(Broken::Oracle(RootsBroken::Entries));
            }
            // The same sights pushed in reverse give the same digest.
            let mut again = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
            for &(root, path, seen) in reads.iter().rev() {
                again.push(RootId(root), RelPath::new(path, 4096).unwrap(), seen).map_err(|e| Broken::Harness(std::format!("{e:?}")))?;
            }
            let again = again.under(&roots).map_err(|e| Broken::Harness(std::format!("{e:?}")))?;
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
    let globs = [Glob::new("**").unwrap()];
    let list = [
        Root { name: "workspace", kind: RootKind::Package { globs: &globs } },
        Root { name: "member", kind: RootKind::Tree { tree: Digest([2; 32]) } },
        Root { name: "out", kind: RootKind::Output },
    ];
    let roots = Roots::new(&list).unwrap();
    let mounts = [
        Mount { spelling: b"/workspace", root: RootId(0) },
        Mount { spelling: b"/workspace/member", root: RootId(1) },
        Mount { spelling: b"/out", root: RootId(2) },
    ];
    let mounts = Mounts::new(&mounts, Some(b"/workspace/member"), &roots).unwrap();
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
    let path = |p| RelPath::new(p, 64).unwrap();
    let g = Glob::new("src/**/*.rs").unwrap();
    assert!(g.matches(path("src/lib.rs")));
    assert!(g.matches(path("src/a/b/c.rs")));
    assert!(!g.matches(path("src/a/b/c.txt")));
    assert!(!g.matches(path("other/lib.rs")));
    assert!(g.reaches(path("src/a")));
    assert!(!g.reaches(path("other")));
    assert_eq!(Glob::new("a**"), Err(crate::GlobError::MixedDoubleStar));
    assert_eq!(Glob::new("../x"), Err(crate::GlobError::NotRelative));
    // The language is blaze-glob's path patterns: a class, and a class never closed refused.
    assert!(Glob::new("src/[ab].rs").unwrap().matches(path("src/b.rs")));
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
    let globs = [Glob::new("**").expect("glob")];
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

    let roots = Roots::new(list.as_slice()).expect("300 roots must succeed");
    assert_eq!(roots.len(), 300);
    assert_eq!(roots.output(), Some(RootId(299)));
    assert_eq!(roots.iter().count(), 300);
    assert_eq!(roots.iter().nth(256).map(|(id, _)| id), Some(RootId(256)));
    assert_eq!(roots.iter().last().map(|(id, _)| id), Some(RootId(299)));

    // Roots::digest must not clamp root count at 255.
    let roots_256 = Roots::new(&list.as_slice()[..256]).expect("256 roots");
    let roots_257 = Roots::new(&list.as_slice()[..257]).expect("257 roots");
    assert_ne!(roots_256.digest(), roots_257.digest());
    assert_ne!(roots_257.digest(), roots.digest());

    let mut mount_list = LinearGuard::new(CapVec::with_capacity(spellings.len()), |v| v.drop_with(alloc));
    for (at, spelling) in spellings.iter().enumerate() {
        let id = RootId::from_index(at).expect("valid root id");
        mount_list.push(Mount { spelling: spelling.as_str().as_bytes(), root: id });
    }
    let mounts = Mounts::new(mount_list.as_slice(), Some(b"/pkg"), &roots).expect("300 mounts must succeed");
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
    let path = RelPath::new("stdio.h", 4096).expect("rel");
    let mut read_a = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc });
    read_a.push(RootId(0), path, file).expect("push 0");
    let checked_a = read_a.under(&roots).expect("under 0");
    let mut read_b = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc });
    read_b.push(RootId(256), path, file).expect("push 256");
    let checked_b = read_b.under(&roots).expect("under 256");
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
    let roots = Roots::new(&list).unwrap();
    let paths: [&[u8]; 18] = [
        b"/z", b"/", b"/ab", b"/a", b"/e", b"/g", b"/h", b"/i", b"/j",
        b"/k", b"/l", b"/m", b"/n", b"/o", b"/p", b"/q", b"/r", b"/s",
    ];
    let mut entries = paths.map(|spelling| Mount { spelling, root: RootId(0) });
    entries[3].root = RootId(1);
    let mounts = Mounts::new(&entries, Some(b"/"), &roots).unwrap();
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
    assert_eq!(list.push(id, RelPath::new("abc", 8).unwrap(), Seen::Absent), Err(crate::Full::Text { most: 2 }));
    assert!(list.is_empty());
    let trees = [Root { name: "tree", kind: RootKind::Tree { tree: Digest([3; 32]) } }];
    let roots = Roots::new(&trees).unwrap();
    for name in ["z", "z", "", "é", "a"] {
        list.push(id, RelPath::new(name, 2).unwrap(), Seen::Dir).unwrap();
    }
    let mut list = list.under(&roots).unwrap().into_list();
    assert!(list.entries().map(|e| e.path.as_str()).eq(["", "a", "z", "é"]));
    list.push(id, RelPath::new("b", 2).unwrap(), Seen::Dir).unwrap();
    assert_eq!(list.push(id, RelPath::new("c", 2).unwrap(), Seen::Dir), Err(crate::Full::Text { most: 5 }));
    let checked = list.under(&roots).unwrap();
    assert!(checked.entries().map(|e| e.path.as_str()).eq(["", "a", "b", "z", "é"]));
}

#[test]
fn later_conflict_returns_even_the_duplicates_skipped_during_compaction() {
    let trees = [Root { name: "tree", kind: RootKind::Tree { tree: Digest([3; 32]) } }];
    let roots = Roots::new(&trees).unwrap();
    let mut list = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc: heap() });
    let root = RootId(0);
    let file = Seen::File { digest: Digest([7; 32]), len: 9 };
    let reads = [("a", Seen::Dir), ("a", Seen::Dir), ("b", file), ("c", file), ("c", Seen::Absent)];
    for (name, seen) in reads {
        list.push(root, RelPath::new(name, 1).unwrap(), seen).unwrap();
    }
    let refused = match list.under(&roots) {
        Ok(_) => panic!("a file and an absence at c must conflict"),
        Err(refused) => refused,
    };
    assert_eq!(refused.why(), Outside::Moved { root });
    assert_eq!(refused.entry(), crate::Entry { root, path: RelPath::new("c", 1).unwrap(), seen: Seen::Absent });
    let returned = refused.into_list();
    assert_eq!(returned.len(), reads.len());
    for (name, seen) in reads {
        let count = returned.entries().filter(|e| e.root == root && e.path.as_str() == name && e.seen == seen).count();
        assert_eq!(count, reads.iter().filter(|&&read| read == (name, seen)).count());
    }
}
