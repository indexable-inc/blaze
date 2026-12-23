//! The reader over a tree held in memory: what it asks for, how many passes, and that each
//! span is the line it names.

use alloc::borrow::ToOwned;
use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use blaze_own::cap::Vec as CapVec;
use blaze_own::{DropWith, LinearGuard};

use super::{DepKind, Entry, Layout, LayoutError, Need, Pass, Source, Units};

/// The entries of `dir`: every first component under it.
pub(super) fn answer_listing<'f>(layout: &mut Layout<'_>, files: &[(&'f str, &str)], dir: &str) {
    let alloc = layout.alloc;
    let mut out = LinearGuard::new(CapVec::new(), |rows: CapVec<Entry<'f>>| rows.drop_with(alloc));
    for &(path, _) in files {
        let rest = match dir.is_empty() {
            true => path,
            false => match path.strip_prefix(dir).and_then(|rest| rest.strip_prefix('/')) {
                Some(rest) => rest,
                None => continue,
            },
        };
        let (name, is_dir) = match rest.split_once('/') {
            Some((name, _)) => (name, true),
            None => (rest, false),
        };
        if !out.iter().any(|entry| entry.name == name) {
            with alloc = alloc { out.push(Entry { name, is_dir }); }
        }
    }
    layout.listing(dir, if out.is_empty() { None } else { Some(out.as_slice()) });
}

#[test]
fn layout_releases_replaced_and_pending_answers() -> Result<(), String> {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
    let erased = blaze_own::Erased::new(&counting);
    {
        let mut layout = Layout::new("", erased.handle()).map_err(|error| format!("{error}"))?;
        let manifest = "[workspace]\nmembers = ['crates/*']\nexclude = ['vendor/*']\n[package]\nname = 'app'\n[dependencies]\ndep = '1'\n[features]\ndefault = []";
        layout.manifest("Cargo.toml", Some(manifest)).map_err(|error| format!("{error}"))?;
        assert!(layout.manifest("bad/Cargo.toml", Some("[package]\nname='bad'\n[[bin]]\nname='x'\n[[bin]]\nname=1")).is_err());
        let rows = [Entry { name: "lib.rs", is_dir: false }, Entry { name: "lib.rs", is_dir: false }];
        layout.listing("src", Some(&rows));
        assert!(!layout.invalid_listing);
        assert_eq!(layout.listings.get("src").and_then(Option::as_ref).map(|rows| rows.len()), Some(1));
        layout.listing("src", None);
        layout.listing("src", Some(&rows));
    }
    counting.assert_empty();
    Ok(())
}

/// A tree: files with their texts, and directories implied by them.
struct Tree<'f> {
    files: &'f [(&'f str, &'f str)],
}

impl<'f> Tree<'f> {
    fn file(&self, path: &str) -> Option<&'f str> {
        self.files.iter().find(|(p, _)| *p == path).map(|(_, text)| *text)
    }

    /// The layout read from `start`, and the number of passes it took.
    fn read(&self, start: &str) -> Result<(Units<'static>, usize), LayoutError<'static>> {
        self.read_as(start, false)
    }

    /// [`Tree::read`], as the workspace the user builds (`test_targets`) or as a dependency.
    fn read_as(&self, start: &str, test_targets: bool) -> Result<(Units<'static>, usize), LayoutError<'static>> {
        self.read_opts(start, test_targets, false)
    }

    fn read_opts(&self, start: &str, test_targets: bool, path_packages: bool) -> Result<(Units<'static>, usize), LayoutError<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut layout = Layout::new(start, alloc)?;
        if test_targets {
            layout = layout.with_test_targets();
        }
        if path_packages {
            layout = layout.with_path_packages();
        }
        for passes in 1..64 {
            match layout.pass()? {
                Pass::Done(units) => return Ok((units, passes)),
                Pass::Need(needs) => {
                    assert!(!needs.is_empty());
                    for need in needs.iter() {
                        match need {
                            Need::Manifest(path) => layout.manifest(path, self.file(path))?,
                            Need::Listing(dir) => answer_listing(&mut layout, self.files, dir),
                        }
                    }
                }
            }
        }
        panic!("the reader did not finish in 64 passes");
    }
}

const ROOT: &str = "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"crates/skip\"]\n\n[workspace.dependencies]\nshared = { package = \"shared-lib\", path = \"libs/shared\" }\nserde = { version = \"1\", default-features = false }\n";
const APP: &str = "[package]\nname = \"app\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\nshared.workspace = true\nserde = { workspace = true, features = [\"derive\"] }\nother = { path = \"../other\" }\n\n[dev-dependencies]\nrand = \"0.8\"\n\n[features]\nfast = [\"serde/std\"]\n";
const OTHER: &str = "[package]\nname = \"other\"\nedition = \"2021\"\n\n[[bin]]\nname = \"run\"\npath = \"src/run.rs\"\n";
const SHARED: &str = "[package]\nname = \"shared-lib\"\n";
const SKIP: &str = "[package]\nname = \"skip\"\n";

fn tree() -> Tree<'static> {
    Tree {
        files: &[
            ("ws/Cargo.toml", ROOT),
            ("ws/crates/app/Cargo.toml", APP),
            ("ws/crates/app/src/main.rs", ""),
            ("ws/crates/app/src/lib.rs", ""),
            ("ws/crates/app/src/bin/two.rs", ""),
            ("ws/crates/other/Cargo.toml", OTHER),
            ("ws/crates/other/src/run.rs", ""),
            ("ws/crates/skip/Cargo.toml", SKIP),
            ("ws/crates/skip/src/lib.rs", ""),
            ("ws/libs/shared/Cargo.toml", SHARED),
            ("ws/libs/shared/src/lib.rs", ""),
        ],
    }
}

fn manifest_path<'u>(units: &'u Units<'_>, id: super::ManifestId) -> Option<&'u str> {
    let Ok(index) = usize::try_from(id.0) else { return None };
    Some(units.manifests.get(index)?.as_str())
}

/// The text a span covers.
fn spanned<'t>(units: &Units<'_>, tree: &Tree<'t>, span: super::Span) -> Option<&'t str> {
    let path = manifest_path(units, span.manifest)?;
    tree.file(path)?.get(span.range())
}

const EDITIONS: [&str; 6] = ["2015", "2018", "2021", "2024", "blaze-2026.11", "blaze-2027"];

#[test]
fn written_and_inherited_editions_preserve_package_policy() -> Result<(), LayoutError<'static>> {
    use edition::{BlazeEdition, Edition, PackageEdition};

    for (written, syntax, blaze) in [
        ("2015", Edition::Edition2015, None),
        ("2018", Edition::Edition2018, None),
        ("2021", Edition::Edition2021, None),
        ("2024", Edition::Edition2024, None),
        ("blaze-2026.11", Edition::Edition2024, Some(BlazeEdition::Blaze2026_11)),
        ("blaze-2027", Edition::Edition2024, Some(BlazeEdition::Blaze2027)),
    ] {
        let root = format!(
            "[package]\nname = 'root'\nedition = '{written}'\n[workspace]\nmembers = ['app']\n[workspace.package]\nedition = '{written}'\n"
        );
        let tree = Tree {
            files: &[
                ("Cargo.toml", root.as_str()),
                ("src/lib.rs", ""),
                ("app/Cargo.toml", "[package]\nname = 'app'\nedition.workspace = true\n"),
                ("app/src/lib.rs", ""),
            ],
        };
        let (units, _) = tree.read("")?;
        let expected = PackageEdition { syntax, blaze };
        assert_eq!(units.root_edition, Some(expected), "{written}");
        assert_eq!(units.members.len(), 2);
        for member in units.members.iter() {
            let edition = member.edition;
            assert_eq!(edition, expected, "{written}");
            assert_eq!(edition.std_crate(), if blaze.is_some() { "bstd" } else { "std" });
            let policy = [
                edition.is_blaze_safe_by_default(),
                edition.forbids_unsafe_by_default(),
                edition.denies_prod_panics(),
                edition.denies_finite_enum_wildcards(),
                edition.requires_deterministic_collections(),
                edition.enforces_bounded_wire_alloc(),
            ];
            assert_eq!(policy, [blaze.is_some(); 6], "{written}");
        }
    }
    Ok(())
}

#[test]
fn unknown_editions_preserve_the_policy_parser_error() {
    use edition::NoEdition;

    for (written, expected) in [("future", NoEdition::Unknown), ("blaze-2028", NoEdition::UnknownBlaze)] {
        let manifest = format!("[package]\nname = 'app'\nedition = '{written}'\n");
        let tree = Tree { files: &[("Cargo.toml", manifest.as_str()), ("src/lib.rs", "")] };
        assert!(matches!(tree.read(""), Err(LayoutError::Edition { why, .. }) if why == expected), "{written}");
    }
}

#[test]
fn build_scripts_and_proc_macros_are_refused_only_in_blaze_editions() -> Result<(), LayoutError<'static>> {
    let cases = [
        ("", Some("build.rs"), false, "[package]"),
        ("build = true\n", Some("build.rs"), false, "build = true"),
        ("build = \"build.rs\"\n", Some("build.rs"), false, "build = \"build.rs\""),
        ("build = \"gen.rs\"\n", Some("gen.rs"), false, "build = \"gen.rs\""),
        ("build = false\n", None, false, ""),
        ("build = false\n\n[lib]\nproc-macro = true\n", None, true, "[lib]"),
        ("build = false\n\n[lib]\nproc_macro = true\n", None, true, "[lib]"),
        ("build = false\n\n[lib]\ncrate-type = [\"proc-macro\"]\n", None, true, "[lib]"),
        ("build = false\n\n[lib]\ncrate_type = [\"proc-macro\"]\n", None, true, "[lib]"),
    ];
    for (tail, script, proc_macro, line) in cases {
        for edition in EDITIONS {
            let manifest = format!("[package]\nname = \"pkg\"\nedition = \"{edition}\"\n{tail}");
            let tree = Tree {
                files: &[
                    ("Cargo.toml", manifest.as_str()),
                    ("src/lib.rs", ""),
                    ("build.rs", ""),
                    ("gen.rs", ""),
                ],
            };
            let result = tree.read("");
            if edition.starts_with("blaze-") && (script.is_some() || proc_macro) {
                let Err(error) = result else { panic!("expected edition refusal for {manifest}") };
                let message = format!("{error}");
                assert!(message.contains("pkg"), "{message}");
                assert!(message.contains(edition), "{message}");
                assert!(message.contains("stage Scripts"), "{message}");
                assert!(message.contains("2015–2024"), "{message}");
                assert!(message.contains("crates.io"), "{message}");
                match (error, script) {
                    (LayoutError::BlazeEditionBuildScript { package, root, at }, Some(path)) => {
                        assert!(message.contains("package.build"), "{message}");
                        assert!(message.contains(path), "{message}");
                        assert!(message.contains("declarative native build metadata"), "{message}");
                        assert_eq!(package.as_str(), "pkg");
                        assert_eq!(root.as_str(), path);
                        assert_eq!(at.manifest.0, 0);
                        assert_eq!(&manifest[at.range()], line);
                    }
                    (LayoutError::BlazeEditionProcMacro { package, at }, None) => {
                        assert!(message.contains("[lib] proc-macro = true"), "{message}");
                        assert!(message.contains("#[blaze::reflect]"), "{message}");
                        assert!(message.contains("inline for"), "{message}");
                        assert_eq!(package.as_str(), "pkg");
                        assert_eq!(at.manifest.0, 0);
                        assert_eq!(&manifest[at.range()], line);
                    }
                    (other, _) => panic!("unexpected error for {manifest}: {other}"),
                }
            } else {
                let (units, _) = result?;
                let member = &units.members[0];
                assert_eq!(member.build.as_ref().map(|build| build.root.as_str()), script);
                assert_eq!(member.lib.as_ref().map(|lib| lib.proc_macro), Some(proc_macro));
            }
        }
    }
    Ok(())
}

#[test]
fn blaze_checks_both_proc_macro_spellings_while_rust_prefers_the_dashed_key() -> Result<(), LayoutError<'static>> {
    for (keys, dashed) in [
        ("proc-macro = false\nproc_macro = true", false),
        ("proc-macro = true\nproc_macro = false", true),
        ("crate-type = [\"rlib\"]\ncrate_type = [\"proc-macro\"]", false),
        ("crate-type = [\"proc-macro\"]\ncrate_type = [\"rlib\"]", true),
    ] {
        for edition in EDITIONS {
            let manifest = format!("[package]\nname = \"app\"\nedition = \"{edition}\"\n[lib]\n{keys}\n");
            if edition.starts_with("blaze-") {
                let tree = Tree { files: &[("Cargo.toml", &manifest)] };
                let Err(LayoutError::BlazeEditionProcMacro { at, .. }) = tree.read("") else {
                    panic!("expected proc-macro refusal before looking for src/lib.rs in {manifest}");
                };
                assert_eq!(&manifest[at.range()], "[lib]");
            } else {
                let tree = Tree { files: &[("Cargo.toml", &manifest), ("src/lib.rs", "")] };
                let (units, _) = tree.read("")?;
                assert_eq!(units.members[0].lib.as_ref().map(|lib| lib.proc_macro), Some(dashed));
            }
        }
    }
    Ok(())
}

#[test]
fn build_declarations_without_a_script_file() -> Result<(), LayoutError<'static>> {
    for edition in EDITIONS {
        for (build, explicit, rust_target) in [
            ("", None, None),
            ("build = false", None, None),
            ("build = true", Some("build.rs"), None),
            ("build = \"build.rs\"", Some("build.rs"), Some("build.rs")),
            ("build = \"gen.rs\"", Some("gen.rs"), Some("gen.rs")),
        ] {
            let manifest = format!("[package]\nname = \"app\"\nedition = \"{edition}\"\n{build}\n[lib]\nproc-macro = false\n");
            let tree = Tree { files: &[("Cargo.toml", &manifest), ("src/lib.rs", "")] };
            if let (true, Some(path)) = (edition.starts_with("blaze-"), explicit) {
                let Err(LayoutError::BlazeEditionBuildScript { at, root, .. }) = tree.read("") else {
                    panic!("expected script refusal for {manifest}");
                };
                assert_eq!(&manifest[at.range()], build);
                assert_eq!(root.as_str(), path);
            } else {
                let (units, _) = tree.read("")?;
                let member = &units.members[0];
                assert_eq!(member.build.as_ref().map(|target| target.root.as_str()), rust_target);
                assert_eq!(member.lib.as_ref().map(|lib| lib.proc_macro), Some(false));
            }
        }
        let manifest = format!("[package]\nname = \"app\"\nedition = \"{edition}\"\nbuild = 42\n");
        let tree = Tree { files: &[("Cargo.toml", &manifest)] };
        assert!(matches!(tree.read(""), Err(LayoutError::Expected { key: "package.build", kind: "a path or a bool", .. })));
    }
    Ok(())
}

#[test]
fn inherited_blaze_editions_refuse_scripts_and_proc_macros_in_members() {
    for tail in ["", "build = false\n[lib]\nproc_macro = true\n"] {
        let manifest = format!("[package]\nname = \"app\"\nedition.workspace = true\n{tail}");
        for edition in ["blaze-2026.11", "blaze-2027"] {
            let root = format!("[workspace]\nmembers = [\"app\"]\n[workspace.package]\nedition = \"{edition}\"\n");
            let tree = Tree {
                files: &[("Cargo.toml", &root), ("app/Cargo.toml", &manifest), ("app/src/lib.rs", ""), ("app/build.rs", "")],
            };
            match tree.read("app") {
                Err(LayoutError::BlazeEditionBuildScript { package, root, .. }) if tail.is_empty() => {
                    assert_eq!(package.as_str(), "app");
                    assert_eq!(root.as_str(), "app/build.rs");
                }
                Err(LayoutError::BlazeEditionProcMacro { package, .. }) if !tail.is_empty() => {
                    assert_eq!(package.as_str(), "app");
                }
                Err(error) => panic!("unexpected error for {manifest}: {error}"),
                Ok(_) => panic!("expected inherited edition refusal for {manifest}"),
            }
        }
    }
}

#[test]
fn omitted_edition_uses_the_target_extension_before_checking_scripts_and_macros() -> Result<(), LayoutError<'static>> {
    let package = "[package]\nname = \"app\"\n";
    let macros = "[package]\nname = \"app\"\n[lib]\nproc-macro = true\n";
    let rs = Tree { files: &[("Cargo.toml", macros), ("src/lib.rs", ""), ("build.rs", "")] };
    let (units, _) = rs.read("")?;
    let member = &units.members[0];
    assert_eq!(member.edition.syntax, edition::Edition::Edition2015);
    assert!(member.build.is_some());
    assert_eq!(member.lib.as_ref().map(|lib| lib.proc_macro), Some(true));

    let script = Tree { files: &[("Cargo.toml", package), ("src/lib.bl", ""), ("build.rs", "")] };
    assert!(matches!(script.read(""), Err(LayoutError::BlazeEditionBuildScript { .. })));
    let proc_macro = Tree { files: &[("Cargo.toml", macros), ("src/lib.bl", "")] };
    assert!(matches!(proc_macro.read(""), Err(LayoutError::BlazeEditionProcMacro { .. })));
    Ok(())
}

#[test]
fn a_workspace_from_a_member() -> Result<(), LayoutError<'static>> {
    let tree = tree();
    let (units, passes) = tree.read("ws/crates/app")?;
    // The start, the manifests above it, `crates/`, then the members' `src/` and their own
    // `src/bin/`, then the path dependency's `src/`.
    assert!(passes <= 6, "{passes} passes");
    assert_eq!(manifest_path(&units, units.root), Some("ws/Cargo.toml"));
    assert!(units.members.iter().map(|m| m.name.as_str()).eq(["app", "shared-lib", "other"]));

    let app = &units.members[0];
    assert_eq!(app.dir.as_str(), "ws/crates/app");
    assert_eq!(app.edition.std_crate(), "bstd");
    assert_eq!(app.edition_span.and_then(|at| spanned(&units, &tree, at)), Some("edition = \"blaze-2026.11\""));
    assert_eq!(spanned(&units, &tree, app.span), Some("[package]"));
    let Some(lib) = &app.lib else { panic!("missing app library") };
    assert_eq!((lib.name.as_str(), lib.root.as_str(), lib.found), ("app", "ws/crates/app/src/lib.rs", true));
    assert!(app.bins.iter().map(|b| (b.name.as_str(), b.root.as_str())).eq([
        ("app", "ws/crates/app/src/main.rs"), ("two", "ws/crates/app/src/bin/two.rs"),
    ]));

    let deps = &app.dependencies;
    assert_eq!(deps.len(), 4);
    assert!(matches!(deps[0].source, Source::Member(1)));
    assert_eq!(deps[0].package.as_str(), "shared-lib");
    assert_eq!(spanned(&units, &tree, deps[0].span), Some("shared.workspace = true"));
    match &deps[1].source {
        Source::Registry { req: Some(req), registry: None } => assert_eq!(req.as_str(), "1"),
        Source::Member(_) | Source::Path(_) | Source::Registry { req: None, .. } | Source::Registry { req: Some(_), registry: Some(_) } | Source::Git { .. } | Source::Outside(_) => panic!("serde is from the registry"),
    }
    assert!(!deps[1].default_features);
    assert!(deps[1].features.iter().map(|f| f.as_str()).eq(["derive"]));
    assert!(matches!(deps[2].source, Source::Member(2)));
    assert_eq!(spanned(&units, &tree, deps[2].span), Some("other = { path = \"../other\" }"));
    assert_eq!(deps[3].kind, DepKind::Dev);
    assert_eq!(spanned(&units, &tree, deps[3].span), Some("rand = \"0.8\""));
    assert_eq!(spanned(&units, &tree, app.features[0].span), Some("fast = [\"serde/std\"]"));

    let other = &units.members[2];
    assert!(other.lib.is_none());
    assert_eq!(other.bins.len(), 1);
    assert_eq!(spanned(&units, &tree, other.bins[0].span), Some("[[bin]]"));
    assert_eq!(other.bins[0].root.as_str(), "ws/crates/other/src/run.rs");
    let shared = &units.members[1];
    assert_eq!(shared.lib.as_ref().map(|lib| lib.name.as_str()), Some("shared_lib"));
    Ok(())
}

#[test]
fn an_excluded_package_is_its_own_workspace() -> Result<(), LayoutError<'static>> {
    let (units, _) = tree().read("ws/crates/skip")?;
    assert_eq!(units.members.len(), 1);
    assert_eq!(units.members[0].name.as_str(), "skip");
    assert_eq!(manifest_path(&units, units.root), Some("ws/crates/skip/Cargo.toml"));
    Ok(())
}

#[test]
fn git_revisions_fold_only_full_object_names() -> Result<(), LayoutError<'static>> {
    let read = |url: &str, rev: &str| {
        let manifest = format!("[package]\nname = 'a'\n[dependencies]\nb = {{ git = '{url}', rev = '{rev}' }}\n");
        Tree { files: &[("Cargo.toml", manifest.as_str()), ("src/lib.rs", "")] }.read("")
    };
    let url = "https://host/repo";
    for (rev, expected) in [
        ("AB".repeat(20), "ab".repeat(20)),
        ("AC".repeat(32), "ac".repeat(32)),
        ("ABC123".to_owned(), "ABC123".to_owned()),
        ("Release".to_owned(), "Release".to_owned()),
    ] {
        let (units, _) = read(url, &rev)?;
        assert!(matches!(&units.members[0].dependencies[0].source, Source::Git { reference: super::GitRef::Rev(value), .. }
            if value.as_str() == expected.as_str()));
    }
    assert!(read(url, "").is_err());
    Ok(())
}

#[test]
fn git_dependency_urls_check_hosts_and_normalize_local_paths() -> Result<(), LayoutError<'static>> {
    let read = |url: &str| {
        let manifest = format!("[package]\nname = 'a'\n[dependencies]\nb = {{ git = '{url}' }}\n");
        Tree { files: &[("Cargo.toml", manifest.as_str()), ("src/lib.rs", "")] }.read("")
    };
    for bad in [
        "https://host/repo#fragment", "https://host/repo?tag=latest",
        "https://%2F/repo", "https://%00/repo", "https://%20/repo",
        "file:/", "file:///", "file://host", "file://host/", "file:/tmp/%", "file:/tmp/ repo",
        "https://ho%2Fst/repo", "ssh://git@ho%00st/repo", "file://ho%20st/repo",
    ] {
        assert!(read(bad).is_err(), "{bad}");
    }
    for (input, expected) in [
        ("file:/tmp/repo", "file:///tmp/repo"),
        ("file:///tmp/repo", "file:///tmp/repo"),
        ("FILE:/tmp/repo", "file:///tmp/repo"),
        ("file://host/repo", "file://host/repo"),
        ("ssh://a%40b@host/a%20b", "ssh://a%40b@host/a%20b"),
    ] {
        let (units, _) = read(input)?;
        assert!(matches!(&units.members[0].dependencies[0].source, Source::Git { url, .. } if url.as_str() == expected));
    }
    Ok(())
}

#[test]
fn a_path_dependency_out_of_the_anchor_is_outside() -> Result<(), LayoutError<'static>> {
    let tree = Tree {
        files: &[
            ("Cargo.toml", "[package]\nname = \"a\"\n[dependencies]\nb = { path = \"../b\" }\nbstd = { package = \"blaze-std\", path = \"/abs/blaze-std\" }\n"),
            ("src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read("")?;
    assert_eq!(units.members.len(), 1);
    let deps = &units.members[0].dependencies;
    let outside: Vec<&str> = deps
        .iter()
        .map(|dep| match &dep.source {
            Source::Outside(path) => path.as_str(),
            Source::Member(_) | Source::Path(_) | Source::Registry { .. } | Source::Git { .. } => panic!("a path out of the anchor is outside"),
        })
        .collect();
    assert_eq!(outside, ["../b", "/abs/blaze-std"]);
    assert_eq!(deps[1].package.as_str(), "blaze-std");
    assert_eq!(spanned(&units, &tree, deps[1].span), Some("bstd = { package = \"blaze-std\", path = \"/abs/blaze-std\" }"));
    Ok(())
}

#[test]
fn a_target_path_out_of_the_anchor_is_refused() {
    let tree = Tree { files: &[("Cargo.toml", "[package]\nname = \"a\"\n[lib]\npath = \"../x.rs\"\n"), ("src/lib.rs", "")] };
    assert!(matches!(tree.read(""), Err(LayoutError::OutsideAnchor { .. })));
}

/// Integration tests, examples and benches (the Cargo Book, "Cargo Targets", "Target
/// auto-discovery": `tests/<name>.rs` and `tests/<name>/main.rs`, likewise `examples/` and
/// `benches/`; "Setting the keys [..] `autotests`, or `autobenches` to `false` [..] will disable
/// auto-discovery of the corresponding target type"; a `[[test]]` table adds one with its own
/// `path` and `harness`). A dependency read without `with_test_targets` skips these targets.
///
/// A member's bad target (no file, a `path` out of the package, a second of one name) is a
/// finding in `Member::refused_targets`, never a `LayoutError`: the layout is read whole and the
/// member's other targets stay.
#[test]
fn tests_examples_and_benches_are_targets() -> Result<(), LayoutError<'static>> {
    const MANIFEST: &str = "[package]\nname = \"pkg\"\nedition = \"2021\"\n\n[[test]]\nname = \"c\"\npath = \"other/c.rs\"\nharness = false\n";
    const NO_AUTO: &str = "[package]\nname = \"pkg\"\nedition = \"2021\"\nautotests = false\n\n[[test]]\nname = \"c\"\npath = \"other/c.rs\"\nharness = false\n";
    let files = |manifest: &'static str| -> Vec<(&'static str, &'static str)> {
        vec![
            ("pkg/Cargo.toml", manifest),
            ("pkg/src/lib.rs", ""),
            // Listed out of order: the reader sorts by name bytes.
            ("pkg/tests/b/main.rs", ""),
            ("pkg/tests/b/helper.rs", ""),
            ("pkg/tests/a.rs", ""),
            ("pkg/tests/.hidden.rs", ""),
            ("pkg/tests/data.txt", ""),
            ("pkg/examples/e.rs", ""),
            ("pkg/benches/x.rs", ""),
            ("pkg/other/c.rs", ""),
        ]
    };
    let rows = |manifest: &'static str| -> Result<String, LayoutError<'static>> {
        let files = files(manifest);
        let (units, _) = Tree { files: &files }.read_as("pkg", true)?;
        let rows: Vec<String> = units.members[0]
            .extras
            .iter()
            .map(|t| {
                let kind = match t.kind {
                    super::ExtraKind::Test => "test",
                    super::ExtraKind::Example => "example",
                    super::ExtraKind::Bench => "bench",
                };
                let harness = if t.harness { "harness" } else { "no-harness" };
                let how = if t.found { "found" } else { "written" };
                format!("{kind} {} {} {harness} {how}", t.name.as_str(), t.root.as_str())
            })
            .collect();
        Ok(rows.join(" | "))
    };
    let all = rows(MANIFEST)?;
    assert_eq!(
        all,
        "test a pkg/tests/a.rs harness found | test b pkg/tests/b/main.rs harness found | test c pkg/other/c.rs no-harness written | example e pkg/examples/e.rs harness found | bench x pkg/benches/x.rs harness found"
    );
    let no_auto = rows(NO_AUTO)?;
    assert_eq!(no_auto, "test c pkg/other/c.rs no-harness written | example e pkg/examples/e.rs harness found | bench x pkg/benches/x.rs harness found");

    // A dependency (read without `with_test_targets`): no test, example or bench target, and a
    // `[[test]]` whose file its archive left out is no error (cookie-factory 0.3.3's `http`).
    const HTTP: &str = "[package]\nname = \"cookie-factory\"\n\n[[test]]\nname = \"http\"\n";
    let dependency = Tree { files: &[("pkg/Cargo.toml", HTTP), ("pkg/src/lib.rs", "")] };
    let (units, _) = dependency.read("pkg")?;
    assert_eq!(units.members[0].extras.len(), 0, "a dependency's layout lists a test target");
    let doesnt = Tree { files: &[("pkg/Cargo.toml", MANIFEST), ("pkg/src/lib.rs", "")] };
    assert_eq!(doesnt.read("pkg")?.0.members[0].extras.len(), 0, "a dependency's `[[test]]` path was looked for");

    // The same manifests as the workspace the user builds: each bad target is a finding on its
    // member (`refused_targets`, naming the target and the rule), left out of `extras`, and the
    // layout is still read whole: the member's library and its good targets are all there, so
    // one bad `[[example]]` hides nothing else from `check`.
    let refused = |files: &[(&'static str, &'static str)]| -> Result<_, LayoutError<'static>> {
        let (units, _) = (Tree { files }).read_as("pkg", true)?;
        let member = &units.members[0];
        assert!(member.lib.is_some(), "a refused target cost the member its library");
        let good: Vec<String> = member.extras.iter().map(|t| t.name.as_str().to_owned()).collect();
        let found: Vec<(String, super::TargetRefused<'static>)> =
            member.refused_targets.iter().map(|r| (r.target.as_str().to_owned(), r.why.clone())).collect();
        Ok((member.name.as_str().to_owned(), good, found))
    };
    let (package, good, found) = refused(&[("pkg/Cargo.toml", HTTP), ("pkg/src/lib.rs", ""), ("pkg/examples/e.rs", "")])?;
    assert_eq!(good, ["e"], "the good example was dropped with the bad test");
    assert_eq!(found.len(), 1);
    let (target, why) = &found[0];
    assert_eq!((package.as_str(), target.as_str()), ("cookie-factory", "http"));
    assert!(matches!(why, super::TargetRefused::NoFile { .. }));
    let (_, _, found) = refused(&[("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n[[test]]\nname = \"out\"\npath = \"../x.rs\"\n"), ("pkg/src/lib.rs", ""), ("x.rs", "")])?;
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0.as_str(), "out");
    assert!(matches!(found[0].1, super::TargetRefused::OutsidePackage { .. }));
    // Two tables of one kind and name: the first stays, the second is the finding.
    let (_, good, found) = refused(&[("pkg/Cargo.toml", "[package]\nname = \"pkg\"\nedition = \"2021\"\n[[test]]\nname = \"d\"\npath = \"src/lib.rs\"\n[[test]]\nname = \"d\"\npath = \"src/lib.rs\"\n"), ("pkg/src/lib.rs", "")])?;
    assert_eq!(good, ["d"]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0.as_str(), "d");
    assert!(matches!(found[0].1, super::TargetRefused::Duplicate { .. }));
    Ok(())
}

#[test]
fn a_package_under_a_root_that_does_not_list_it() {
    let tree = Tree {
        files: &[
            ("Cargo.toml", "[workspace]\nmembers = [\"a\"]\n"),
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
        ],
    };
    assert!(matches!(tree.read("b"), Err(LayoutError::NotAMember { .. })));
}

#[test]
fn patch_and_transitive_path_packages_outside_members() -> Result<(), LayoutError<'static>> {
    const WS: &str = "\
[workspace]
members = [\"crates/app\"]
exclude = [\"vendor/sub\", \"vendor/helper\", \"vendor/excluded\", \"vendor/unused\"]

[workspace.package]
edition = \"2024\"

[patch.crates-io]
patched = { path = \"vendor/sub/crates/patched\" }
unused-patch = { path = \"vendor/unused\" }
git-patch = { git = \"https://example.com/git-patch.git\" }
";
    const APP_TOML: &str = "\
[package]
name = \"app\"
edition.workspace = true

[dependencies]
patched = \"1.0\"
excluded = { path = \"../../vendor/excluded\" }
";
    const SUB_WS: &str = "\
[workspace]
members = [\"crates/patched\"]

[workspace.package]
version = \"1.2.3\"
edition = \"2021\"
";
    const PATCHED_TOML: &str = "\
[package]
name = \"patched\"
version.workspace = true
edition.workspace = true

[dependencies]
helper = { path = \"../../../helper\" }

[dev-dependencies]
missing-dev = { path = \"../../../does-not-exist\" }
";
    const HELPER_TOML: &str = "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    const EXCLUDED_TOML: &str = "[package]\nname = \"excluded\"\nversion = \"0.2.0\"\nedition = \"2021\"\n";
    const UNUSED_TOML: &str = "[package]\nname = \"unused-patch\"\nversion = \"0.3.0\"\nedition = \"2021\"\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", WS),
            ("crates/app/Cargo.toml", APP_TOML),
            ("crates/app/src/lib.rs", ""),
            ("vendor/sub/Cargo.toml", SUB_WS),
            ("vendor/sub/crates/patched/Cargo.toml", PATCHED_TOML),
            ("vendor/sub/crates/patched/src/lib.rs", ""),
            ("vendor/sub/crates/patched/tests/ignored.rs", ""),
            ("vendor/helper/Cargo.toml", HELPER_TOML),
            ("vendor/helper/src/lib.rs", ""),
            ("vendor/excluded/Cargo.toml", EXCLUDED_TOML),
            ("vendor/excluded/src/lib.rs", ""),
            ("vendor/unused/Cargo.toml", UNUSED_TOML),
            ("vendor/unused/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read_opts("", true, true)?;
    assert!(units.members.iter().map(|m| m.name.as_str()).eq(["app"]));
    assert!(units.path_packages.iter().map(|p| (p.dir.as_str(), p.name.as_str())).eq(
        [
            ("vendor/excluded", "excluded"),
            ("vendor/helper", "helper"),
            ("vendor/sub/crates/patched", "patched"),
            ("vendor/unused", "unused-patch"),
        ]
    ));
    let Some(patched) = units.path_packages.iter().find(|p| p.name.as_str() == "patched") else { panic!("missing patched package") };
    assert_eq!(patched.version.as_ref().map(|v| v.as_str()), Some("1.2.3"), "inherited from vendor/sub workspace");
    assert_eq!(patched.edition.syntax, edition::Edition::Edition2021, "inherited edition from vendor/sub, not root");
    assert!(patched.extras.is_empty(), "non-member path package skips test targets");
    assert!(
        !patched.dependencies.iter().any(|d| d.kind == DepKind::Dev),
        "non-member path package skips dev-dependencies"
    );
    // CONTROL: without `with_path_packages`, no non-member path packages are discovered.
    let (without, _) = tree.read_opts("", true, false)?;
    assert!(without.path_packages.is_empty());
    Ok(())
}

/// A workspace of its own nested in another (`crates/shell`, as `packages/shell` is in
/// blaze's tree), whose dependencies are `path = "../x"`: cargo finds a path package by the
/// `path` of the line naming it, from that manifest's folder. Read from an anchor above both
/// workspaces, `../bgit` (named by the member's manifest) is a path package at `packages/bgit`,
/// and `b64` (named by bgit's `b64.workspace = true`, the outer root's `crates/b64`) is one
/// found through bgit's own manifest and its own workspace's inheritance; both anchor-relative
/// like the member. CONTROL: the same workspace read with the anchor at its own folder (what
/// `blaze check` in `packages/shell` does today) leaves `../bgit` as `Source::Outside` and
/// finds no path package: the anchor is the cause.
#[test]
fn path_packages_of_a_nested_workspace_found_through_manifests() -> Result<(), LayoutError<'static>> {
    const OUTER: &str = "\
[workspace]
members = [\"crates/*\"]
exclude = [\"crates/shell\"]

[workspace.package]
version = \"0.0.7\"
edition = \"2024\"

[workspace.dependencies]
b64 = { path = \"crates/b64\" }
";
    const SHELL: &str = "\
[workspace]

[package]
name = \"shell\"
version = \"0.0.0\"
edition = \"2024\"

[dependencies]
bgit = { path = \"../bgit\" }
";
    const BGIT: &str = "\
[package]
name = \"bgit\"
version.workspace = true
edition.workspace = true

[dependencies]
b64.workspace = true
";
    const B64: &str = "[package]\nname = \"b64\"\nversion.workspace = true\nedition.workspace = true\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", OUTER),
            ("crates/shell/Cargo.toml", SHELL),
            ("crates/shell/src/lib.rs", ""),
            ("packages/bgit/Cargo.toml", BGIT),
            ("packages/bgit/src/lib.rs", ""),
            ("crates/b64/Cargo.toml", B64),
            ("crates/b64/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read_opts("crates/shell", true, true)?;
    assert_eq!(manifest_path(&units, units.root), Some("crates/shell/Cargo.toml"), "the nested workspace is its own root");
    assert!(units.members.iter().map(|m| m.name.as_str()).eq(["shell"]), "a path package outside the root's folder is no member");
    match &units.members[0].dependencies[0].source {
        Source::Path(dir) => assert_eq!(dir.as_str(), "packages/bgit"),
        Source::Member(_) | Source::Outside(_) | Source::Registry { .. } | Source::Git { .. } => panic!("`../bgit` from crates/shell is the path package at packages/bgit"),
    }
    assert!(
        units
            .path_packages
            .iter()
            .map(|p| (p.dir.as_str(), p.name.as_str(), p.version.as_ref().map(|v| v.as_str())))
            .eq([("crates/b64", "b64", Some("0.0.7")), ("packages/bgit", "bgit", Some("0.0.7"))]),
        "bgit by shell's manifest, b64 through bgit's"
    );
    let Some(bgit) = units.path_packages.iter().find(|p| p.name.as_str() == "bgit") else { panic!("missing bgit") };
    assert_eq!(bgit.lib.as_ref().map(|lib| lib.root.as_str()), Some("packages/bgit/src/lib.rs"), "anchor-relative, like a member's");
    match &bgit.dependencies[0].source {
        Source::Path(dir) => assert_eq!(dir.as_str(), "crates/b64", "inherited from bgit's own workspace root, not shell's"),
        Source::Member(_) | Source::Outside(_) | Source::Registry { .. } | Source::Git { .. } => panic!("bgit's `b64.workspace = true` is the outer root's path package"),
    }

    // CONTROL: the anchor at the nested workspace's own folder.
    let own = Tree { files: &[("Cargo.toml", SHELL), ("src/lib.rs", "")] };
    let (units, _) = own.read_opts("", true, true)?;
    match &units.members[0].dependencies[0].source {
        Source::Outside(path) => assert_eq!(path.as_str(), "../bgit"),
        Source::Member(_) | Source::Path(_) | Source::Registry { .. } | Source::Git { .. } => panic!("`../bgit` leaves an anchor at crates/shell"),
    }
    assert!(units.path_packages.is_empty(), "a path package was found outside the anchor");
    Ok(())
}

#[test]
fn unused_patch_with_missing_transitive_path_dep_does_not_fail_layout() -> Result<(), LayoutError<'static>> {
    const ROOT_TOML: &str = r#"[workspace]
members = ["app"]

[patch.crates-io]
unused-patch = { path = "vendor/unused" }
"#;
    const APP_TOML: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    const UNUSED_TOML: &str = r#"[package]
name = "unused-patch"
version = "0.3.0"
edition = "2021"

[dependencies]
absent-dep = { path = "../does-not-exist" }
"#;
    let tree = Tree {
        files: &[
            ("Cargo.toml", ROOT_TOML),
            ("app/Cargo.toml", APP_TOML),
            ("app/src/lib.rs", ""),
            ("vendor/unused/Cargo.toml", UNUSED_TOML),
            ("vendor/unused/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read_opts("", true, true)?;
    assert_eq!(units.members.len(), 1);
    assert_eq!(units.path_packages.len(), 1);
    assert_eq!(units.path_packages[0].name.as_str(), "unused-patch");
    assert_eq!(units.path_packages[0].patched_from.len(), 1);
    assert_eq!(units.path_packages[0].patched_from[0].as_str(), "crates-io");
    Ok(())
}

#[test]
fn patch_crates_io_excluded_vendor_and_outside_anchor_patch_recorded() -> Result<(), LayoutError<'static>> {
    const ROOT_TOML: &str = r#"[package]
name = "app"
version = "0.1.0"
edition = "2021"

[dependencies]
cfg-if = "1"

[workspace]
members = ["."]
exclude = ["vendor/cfg-if"]

[patch.crates-io]
cfg-if = { path = "vendor/cfg-if" }
"#;
    const CFG_IF_TOML: &str = "[package]\nname = \"cfg-if\"\nversion = \"1.0.4\"\nedition = \"2018\"\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", ROOT_TOML),
            ("src/main.rs", "fn main() {}\n"),
            ("vendor/cfg-if/Cargo.toml", CFG_IF_TOML),
            ("vendor/cfg-if/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read_opts("", true, true)?;
    assert_eq!(units.members.len(), 1);
    assert_eq!(units.members[0].name.as_str(), "app");
    assert_eq!(units.path_packages.len(), 1);
    assert_eq!(units.path_packages[0].dir.as_str(), "vendor/cfg-if");
    assert_eq!(units.path_packages[0].name.as_str(), "cfg-if");
    assert_eq!(units.path_packages[0].patched_from.len(), 1);
    assert_eq!(units.path_packages[0].patched_from[0].as_str(), "crates-io");
    assert!(units.outside_patches.is_empty());

    // A second alias for the same source and directory must also match the package.
    for (name, req, expected) in [("wrong", "1", "package"), ("cfg-if", "2", "version")] {
        let root = format!("{ROOT_TOML}alias = {{ package = '{name}', version = '{req}', path = 'vendor/cfg-if' }}\n");
        let bad = Tree {
            files: &[
                ("Cargo.toml", root.as_str()),
                ("src/main.rs", "fn main() {}\n"),
                ("vendor/cfg-if/Cargo.toml", CFG_IF_TOML),
                ("vendor/cfg-if/src/lib.rs", ""),
            ],
        };
        assert!(matches!(bad.read_opts("", true, true), Err(LayoutError::Expected { key, .. }) if key == expected));
    }

    // A `[patch.*]` path leaving the anchor is recorded in `outside_patches`, never quietly dropped.
    const OUTSIDE_PATCH_ROOT: &str = r#"[package]
name = "app"
version = "0.1.0"
edition = "2021"

[dependencies]
cfg-if = "1"

[patch.crates-io]
cfg-if = { path = "../vendor/cfg-if" }
aliased = { package = "real-crate", path = "/abs/real-crate" }
"#;
    let outside_tree = Tree {
        files: &[("Cargo.toml", OUTSIDE_PATCH_ROOT), ("src/main.rs", "fn main() {}\n")],
    };
    let (units, _) = outside_tree.read_opts("", true, true)?;
    assert!(units.path_packages.is_empty());
    assert_eq!(units.outside_patches.len(), 2);
    assert_eq!(
        (units.outside_patches[0].source.as_str(), units.outside_patches[0].package.as_str(), units.outside_patches[0].path.as_str()),
        ("crates-io", "cfg-if", "../vendor/cfg-if")
    );
    assert_eq!(
        (units.outside_patches[1].source.as_str(), units.outside_patches[1].package.as_str(), units.outside_patches[1].path.as_str()),
        ("crates-io", "real-crate", "/abs/real-crate")
    );

    // Security / negative: a missing `[patch.crates-io]` path fails cleanly with `LayoutError::NoManifest`.
    let missing_tree = Tree {
        files: &[("Cargo.toml", ROOT_TOML), ("src/main.rs", "fn main() {}\n")],
    };
    assert!(
        matches!(missing_tree.read_opts("", true, true), Err(LayoutError::NoManifest { ref path }) if path.as_str() == "vendor/cfg-if/Cargo.toml"),
        "missing patch manifest must return NoManifest"
    );
    Ok(())
}

#[test]
fn nested_workspace_member_path_dep_above_workspace_root_and_parent_patch() -> Result<(), LayoutError<'static>> {
    const OUTER_WS: &str = r#"[workspace]
members = ["libs/*"]
exclude = ["workspaces/w"]

[workspace.package]
version = "0.2.0"
edition = "2021"
"#;
    const INNER_TOML: &str = r#"[package]
name = "inner"
version.workspace = true
edition.workspace = true
"#;
    const NESTED_WS: &str = r#"[workspace]
members = ["app"]

[patch.crates-io]
cfg-if = { path = "../../vendor/cfg-if" }
"#;
    const APP_TOML: &str = r#"[package]
name = "app"
version = "0.1.0"
edition = "2021"

[dependencies]
inner = { path = "../../../libs/inner" }
cfg-if = "1"
"#;
    const CFG_IF_TOML: &str = "[package]\nname = \"cfg-if\"\nversion = \"1.0.4\"\nedition = \"2018\"\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", OUTER_WS),
            ("libs/inner/Cargo.toml", INNER_TOML),
            ("libs/inner/src/lib.rs", "pub fn inner() {}\n"),
            ("vendor/cfg-if/Cargo.toml", CFG_IF_TOML),
            ("vendor/cfg-if/src/lib.rs", ""),
            ("workspaces/w/Cargo.toml", NESTED_WS),
            ("workspaces/w/app/Cargo.toml", APP_TOML),
            ("workspaces/w/app/src/lib.rs", "pub fn app() {}\n"),
        ],
    };
    let (units, _) = tree.read_opts("workspaces/w", true, true)?;
    assert_eq!(manifest_path(&units, units.root), Some("workspaces/w/Cargo.toml"));
    assert_eq!(units.members.len(), 1);
    assert_eq!(units.members[0].dir.as_str(), "workspaces/w/app");
    assert!(units.outside_patches.is_empty());
    let mut path_pkgs = Vec::new();
    for pkg in units.path_packages.iter() {
        path_pkgs.push((pkg.dir.as_str(), pkg.name.as_str(), pkg.version.as_ref().map(|v| v.as_str())));
    }
    assert_eq!(
        path_pkgs,
        [("libs/inner", "inner", Some("0.2.0")), ("vendor/cfg-if", "cfg-if", Some("1.0.4"))]
    );
    Ok(())
}

#[test]
fn artifact_dependencies_parse_and_validate() -> Result<(), LayoutError<'static>> {
    use super::ArtifactKind;

    const ROOT_TOML: &str = r#"[workspace]
members = ["app", "tool", "other"]
resolver = "2"

[workspace.dependencies]
ws-tool = { package = "tool", path = "tool", artifact = "bin", target = "target" }
plain-tool = { package = "tool", path = "tool" }
"#;
    const TOOL_TOML: &str = "[package]\nname = \"tool\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    const OTHER_TOML: &str = "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    const APP_TOML: &str = r#"[package]
name = "app"
version = "0.1.0"
edition = "2024"

[build-dependencies]
tool = { path = "../tool", artifact = "bin" }
multi = { package = "tool", path = "../tool", artifact = ["bin:cli", "cdylib", "staticlib"], lib = true, target = "wasm32-unknown-unknown" }
ws-tool.workspace = true
plain-tool = { workspace = true, artifact = "cdylib", lib = false }
"#;
    let tree = Tree {
        files: &[
            ("Cargo.toml", ROOT_TOML),
            ("app/Cargo.toml", APP_TOML),
            ("app/build.rs", "fn main() {}\n"),
            ("app/src/main.rs", "fn main() {}\n"),
            ("tool/Cargo.toml", TOOL_TOML),
            ("tool/src/main.rs", "fn main() {}\n"),
            ("other/Cargo.toml", OTHER_TOML),
            ("other/src/lib.rs", "pub fn ok() {}\n"),
        ],
    };
    let alloc = blaze_own::testing::heap().alloc();
    let (units, _) = tree.read("")?;
    assert_eq!(units.members.len(), 3);
    assert_eq!(units.members[0].name.as_str(), "app");
    assert_eq!(units.members[1].name.as_str(), "tool");
    assert_eq!(units.members[2].name.as_str(), "other");

    let app = &units.members[0];
    assert_eq!(app.dependencies.len(), 4);

    let tool_dep = &app.dependencies[0];
    assert_eq!(tool_dep.name.as_str(), "tool");
    assert_eq!(tool_dep.kind, DepKind::Build);
    let Some(spec) = tool_dep.artifact.as_ref() else { panic!("missing tool artifact spec") };
    assert_eq!(spec.kinds.as_slice(), &[ArtifactKind::Bin]);
    assert!(!spec.lib);
    assert!(spec.target.is_none());
    assert_eq!(spec.describe_in(alloc).as_str(), "artifact = \"bin\"");

    let multi_dep = &app.dependencies[1];
    let Some(multi_spec) = multi_dep.artifact.as_ref() else { panic!("missing multi artifact spec") };
    assert_eq!(multi_spec.kinds.len(), 3);
    assert_eq!(multi_spec.kinds[0].describe_in(alloc).as_str(), "bin:cli");
    assert_eq!(multi_spec.kinds[1], ArtifactKind::Cdylib);
    assert_eq!(multi_spec.kinds[2], ArtifactKind::Staticlib);
    assert!(multi_spec.lib);
    assert_eq!(multi_spec.target.as_ref().map(|s| s.as_str()), Some("wasm32-unknown-unknown"));
    assert_eq!(
        multi_spec.describe_in(alloc).as_str(),
        "artifact = [\"bin:cli\", \"cdylib\", \"staticlib\"], lib = true, target = \"wasm32-unknown-unknown\""
    );

    let ws_dep = &app.dependencies[2];
    let Some(ws_spec) = ws_dep.artifact.as_ref() else { panic!("missing inherited workspace artifact spec") };
    assert_eq!(ws_spec.kinds.as_slice(), &[ArtifactKind::Bin]);
    assert!(!ws_spec.lib);
    assert_eq!(ws_spec.target.as_ref().map(|s| s.as_str()), Some("target"));

    let plain_dep = &app.dependencies[3];
    let Some(plain_spec) = plain_dep.artifact.as_ref() else { panic!("missing member-added artifact spec on ws dep") };
    assert_eq!(plain_spec.kinds.as_slice(), &[ArtifactKind::Cdylib]);
    assert!(!plain_spec.lib);
    assert!(plain_spec.target.is_none());

    // Malformed artifact specs must fail loudly at manifest parse time (Rule 3).
    let invalid_cases: &[(&str, &str)] = &[
        ("unknown kind rlib", "tool = { path = \"../tool\", artifact = \"rlib\" }"),
        ("unknown kind lib", "tool = { path = \"../tool\", artifact = \"lib\" }"),
        ("empty string", "tool = { path = \"../tool\", artifact = \"\" }"),
        ("empty bin name", "tool = { path = \"../tool\", artifact = \"bin:\" }"),
        ("whitespace bin name", "tool = { path = \"../tool\", artifact = \"bin:a b\" }"),
        ("extra colon in bin name", "tool = { path = \"../tool\", artifact = \"bin:a:b\" }"),
        ("wrong type int", "tool = { path = \"../tool\", artifact = 42 }"),
        ("wrong type bool", "tool = { path = \"../tool\", artifact = true }"),
        ("empty array", "tool = { path = \"../tool\", artifact = [] }"),
        ("array with int", "tool = { path = \"../tool\", artifact = [\"bin\", 1] }"),
        ("duplicate kind", "tool = { path = \"../tool\", artifact = [\"bin\", \"bin\"] }"),
        ("bin and bin:name conflict", "tool = { path = \"../tool\", artifact = [\"bin\", \"bin:cli\"] }"),
        ("lib without artifact", "tool = { path = \"../tool\", lib = true }"),
        ("target without artifact", "tool = { path = \"../tool\", target = \"wasm32-unknown-unknown\" }"),
        ("empty target", "tool = { path = \"../tool\", artifact = \"bin\", target = \"\" }"),
        ("lib non-bool", "tool = { path = \"../tool\", artifact = \"bin\", lib = \"yes\" }"),
    ];
    for &(label, dep_line) in invalid_cases {
        let mut bad_manifest = blaze_own::String::from_str_in(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n",
            alloc,
        );
        bad_manifest.push_str(dep_line);
        bad_manifest.push('\n');
        let bad_tree = Tree {
            files: &[
                ("app/Cargo.toml", bad_manifest.as_str()),
                ("app/src/lib.rs", ""),
                ("tool/Cargo.toml", TOOL_TOML),
                ("tool/src/main.rs", ""),
            ],
        };
        let Err(err) = bad_tree.read("app") else { panic!("expected parse refusal for `{label}`") };
        assert!(matches!(err, LayoutError::Expected { .. }), "`{label}` expected LayoutError::Expected, got {err}");
    }

    // Inherited workspace dep without `artifact` must also refuse stray `lib = true`.
    let bad_inherit_tree = Tree {
        files: &[
            ("Cargo.toml", ROOT_TOML),
            ("app/Cargo.toml", "[package]\nname = \"app\"\n[dependencies]\nplain-tool = { workspace = true, lib = true }\n"),
            ("app/src/lib.rs", ""),
            ("tool/Cargo.toml", TOOL_TOML),
            ("tool/src/main.rs", ""),
            ("other/Cargo.toml", OTHER_TOML),
            ("other/src/lib.rs", ""),
        ],
    };
    assert!(
        matches!(bad_inherit_tree.read(""), Err(LayoutError::Expected { key: "lib", .. })),
        "lib = true on inherited dep without artifact must be refused"
    );
    Ok(())
}

#[test]
fn profile_opt_level_settings_overrides_and_inherits() {
    use core::num::NonZeroU32;
    use super::ManifestId;
    use super::profile::{DebugInfo, Lto, OptLevel, PackageScope, ProfileError, Profiles, UnknownProfileError};

    let alloc = blaze_own::testing::heap().alloc();
    let parse = |text: &str| Profiles::parse(text, ManifestId(0), "Cargo.toml", alloc);

    // 1. Defaults when no `[profile]` table is present.
    let empty = match parse("[package]\nname = \"app\"\n") {
        Ok(p) => p,
        Err(err) => panic!("empty profile manifest: {}", err.describe_in(alloc).as_str()),
    };
    assert!(empty.resolve_opt_level("dev", "any") == Ok(OptLevel::Zero));
    assert!(empty.resolve_opt_level("test", "any") == Ok(OptLevel::Zero));
    assert!(empty.resolve_opt_level("release", "any") == Ok(OptLevel::Three));
    assert!(empty.resolve_opt_level("bench", "any") == Ok(OptLevel::Three));
    assert!(empty.resolve_debug("dev", "any") == Ok(DebugInfo::Full));
    assert!(empty.resolve_debug("release", "any") == Ok(DebugInfo::None));
    assert!(empty.resolve_lto("release") == Ok(Lto::ThinLocal));
    assert!(empty.resolve_overflow_checks("dev", "any") == Ok(true));
    assert!(empty.resolve_overflow_checks("release", "any") == Ok(false));
    assert!(empty.resolve_codegen_units("release", "any") == Ok(None));
    assert!(
        empty.resolve_opt_level("nonexistent", "any")
            == Err(UnknownProfileError::UnknownProfile { profile: "nonexistent" })
    );

    // 2. All valid `opt-level` forms (`0..=3`, `"0".."3"`, `"s"`, `"z"`), `debug`, `lto`,
    //    `codegen-units`, per-package overrides, and `inherits` chains.
    const FULL: &str = r#"[workspace]
members = ["app"]

[profile.dev]
opt-level = 1
debug = "limited"
overflow-checks = true
codegen-units = 16

[profile.dev.package."*"]
opt-level = 3
debug = 0

[profile.dev.package.foo]
opt-level = "2"
codegen-units = 1

[profile.release]
opt-level = "s"
debug = "line-tables-only"
lto = "thin"
codegen-units = 4

[profile.release.package."*"]
opt-level = "z"

[profile.release.package.hot-crate]
opt-level = "3"

[profile.fast-dev]
inherits = "dev"
opt-level = "0"
lto = "off"

[profile.fast-dev.package.bar]
opt-level = "1"

[profile.fast-dev-child]
inherits = "fast-dev"
debug = false

[profile.release-fat]
inherits = "release"
lto = true
opt-level = 3
"#;
    let profiles = match parse(FULL) {
        Ok(p) => p,
        Err(err) => panic!("full profiles parse: {}", err.describe_in(alloc).as_str()),
    };

    // `[profile.dev]` + overrides + workspace member vs dependency scope.
    assert!(profiles.resolve_opt_level("dev", "foo") == Ok(OptLevel::Two));
    assert!(profiles.resolve_opt_level("dev", "some-dep") == Ok(OptLevel::Three));
    assert!(profiles.resolve_opt_level_for("dev", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::One));
    assert!(profiles.resolve_opt_level_for("dev", "foo", PackageScope::WorkspaceMember) == Ok(OptLevel::Two));
    assert!(profiles.resolve_debug("dev", "some-dep") == Ok(DebugInfo::None));
    assert!(profiles.resolve_debug_for("dev", "app", PackageScope::WorkspaceMember) == Ok(DebugInfo::Limited));
    assert!(profiles.resolve_codegen_units("dev", "foo") == Ok(NonZeroU32::new(1)));
    assert!(profiles.resolve_codegen_units("dev", "some-dep") == Ok(NonZeroU32::new(16)));

    // Built-in `test` inherits `dev` automatically!
    assert!(profiles.resolve_opt_level("test", "foo") == Ok(OptLevel::Two));
    assert!(profiles.resolve_opt_level("test", "some-dep") == Ok(OptLevel::Three));
    assert!(profiles.resolve_opt_level_for("test", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::One));

    // `[profile.release]` + `"s"` / `"z"` / `"3"` + built-in `bench`.
    assert!(profiles.resolve_opt_level("release", "hot-crate") == Ok(OptLevel::Three));
    assert!(profiles.resolve_opt_level("release", "other-dep") == Ok(OptLevel::MinSize));
    assert!(profiles.resolve_opt_level_for("release", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::Size));
    assert!(profiles.resolve_lto("release") == Ok(Lto::Thin));
    assert!(profiles.resolve_debug("release", "app") == Ok(DebugInfo::LineTablesOnly));
    assert!(profiles.resolve_opt_level("bench", "other-dep") == Ok(OptLevel::MinSize));

    // Multi-level `inherits`: `fast-dev-child -> fast-dev -> dev`.
    assert!(profiles.resolve_opt_level("fast-dev", "bar") == Ok(OptLevel::One));
    assert!(profiles.resolve_opt_level("fast-dev", "foo") == Ok(OptLevel::Two));
    assert!(profiles.resolve_opt_level("fast-dev", "dep") == Ok(OptLevel::Three));
    assert!(profiles.resolve_opt_level_for("fast-dev", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::Zero));
    assert!(profiles.resolve_lto("fast-dev") == Ok(Lto::Off));
    assert!(profiles.resolve_opt_level("fast-dev-child", "bar") == Ok(OptLevel::One));
    assert!(profiles.resolve_opt_level_for("fast-dev-child", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::Zero));
    assert!(profiles.resolve_debug_for("fast-dev-child", "app", PackageScope::WorkspaceMember) == Ok(DebugInfo::None));
    assert!(profiles.resolve_lto("release-fat") == Ok(Lto::Fat));
    assert!(profiles.resolve_opt_level_for("release-fat", "app", PackageScope::WorkspaceMember) == Ok(OptLevel::Three));

    // 3. Loud refusals for invalid values, bad inherits, cycles, and forbidden package keys.
    assert!(matches!(parse("[profile.dev]\nopt-level = 4\n"), Err(ProfileError::InvalidOptLevel { .. })));
    assert!(matches!(parse("[profile.dev]\nopt-level = -1\n"), Err(ProfileError::InvalidOptLevel { .. })));
    assert!(matches!(parse("[profile.dev]\nopt-level = \"fast\"\n"), Err(ProfileError::InvalidOptLevel { .. })));
    assert!(matches!(parse("[profile.dev]\nopt-level = \"S\"\n"), Err(ProfileError::InvalidOptLevel { .. })));
    assert!(matches!(parse("[profile.dev]\nopt-level = true\n"), Err(ProfileError::Layout(_))));
    assert!(matches!(
        parse("[profile.dev.package.foo]\nopt-level = 4\n"),
        Err(ProfileError::InvalidOptLevel { package: Some(ref p), .. }) if p.as_str() == "foo"
    ));
    assert!(matches!(parse("[profile.dev]\ndebug = 3\n"), Err(ProfileError::InvalidDebug { .. })));
    assert!(matches!(parse("[profile.dev]\ndebug = \"verbose\"\n"), Err(ProfileError::InvalidDebug { .. })));
    assert!(matches!(parse("[profile.release]\nlto = \"turbo\"\n"), Err(ProfileError::InvalidLto { .. })));
    assert!(matches!(parse("[profile.release]\ncodegen-units = 0\n"), Err(ProfileError::InvalidCodegenUnits { .. })));
    assert!(matches!(parse("[profile.release]\ncodegen-units = -2\n"), Err(ProfileError::InvalidCodegenUnits { .. })));
    assert!(matches!(parse("[profile.dev]\ninherits = \"release\"\n"), Err(ProfileError::InheritsInRoot { .. })));
    assert!(matches!(parse("[profile.release]\ninherits = \"dev\"\n"), Err(ProfileError::InheritsInRoot { .. })));
    assert!(matches!(parse("[profile.custom]\nopt-level = 2\n"), Err(ProfileError::MissingInherits { .. })));
    assert!(matches!(parse("[profile.custom]\ninherits = \"ghost\"\n"), Err(ProfileError::UnknownInherits { .. })));
    assert!(matches!(
        parse("[profile.a]\ninherits = \"b\"\n[profile.b]\ninherits = \"a\"\n"),
        Err(ProfileError::InheritsCycle { .. })
    ));
    assert!(matches!(
        parse("[profile.selfloop]\ninherits = \"selfloop\"\n"),
        Err(ProfileError::InheritsCycle { .. })
    ));
    assert!(matches!(
        parse("[profile.dev.package.foo]\nlto = \"thin\"\n"),
        Err(ProfileError::ForbiddenInPackageOverride { key: "lto", .. })
    ));
    assert!(matches!(
        parse("[profile.dev.package.foo]\ninherits = \"dev\"\n"),
        Err(ProfileError::ForbiddenInPackageOverride { key: "inherits", .. })
    ));
    assert!(matches!(
        parse("[profile.dev.package.\"\"]\nopt-level = 1\n"),
        Err(ProfileError::EmptyPackageSpec { .. })
    ));
}

#[test]
fn external_normal_dependency_classification_covers_sources_and_kinds() -> Result<(), LayoutError<'static>> {
    let root = "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"crates/vendored\"]\n\n[workspace.dependencies]\nserde = \"1\"\n";
    let app = "[package]\nname = \"app\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\nsibling = { path = \"../sibling\" }\nserde.workspace = true\ntokio = \"1\"\nmy_git = { git = \"https://example.com/my_git.git\" }\nvendored = { path = \"../vendored\" }\n\n[target.'cfg(unix)'.dependencies]\nlibc = \"0.2\"\n\n[dev-dependencies]\nrand = \"0.8\"\n";
    let sibling = "[package]\nname = \"sibling\"\nedition = \"blaze-2026.11\"\n";
    let vendored = "[package]\nname = \"vendored\"\nedition = \"2024\"\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", root),
            ("crates/app/Cargo.toml", app),
            ("crates/app/src/lib.rs", ""),
            ("crates/sibling/Cargo.toml", sibling),
            ("crates/sibling/src/lib.rs", ""),
            ("crates/vendored/Cargo.toml", vendored),
            ("crates/vendored/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read("")?;
    let Some(app_member) = units.members.iter().find(|m| m.name.as_str() == "app") else { panic!("missing app member") };
    let external_normal: Vec<&str> = app_member
        .dependencies
        .iter()
        .filter(|dep| dep.is_external_normal())
        .map(|dep| dep.package.as_str())
        .collect();
    assert_eq!(external_normal, ["serde", "tokio", "my_git", "vendored", "libc"]);

    let Some(sibling_dep) = app_member.dependencies.iter().find(|dep| dep.name.as_str() == "sibling") else { panic!("missing sibling") };
    assert!(!sibling_dep.source.is_external());
    assert!(!sibling_dep.is_external_normal());

    let Some(dev_dep) = app_member.dependencies.iter().find(|dep| dep.name.as_str() == "rand") else { panic!("missing rand") };
    assert!(dev_dep.source.is_external());
    assert!(!dev_dep.is_external_normal());
    Ok(())
}

#[test]
fn warnings_as_errors_from_table_parses_bool_or_reports_span() -> Result<(), blaze_toml::Error> {
    let parse = |manifest: &str| {
        blaze_toml::Document::with_parsed(manifest, blaze_toml::Limits::CARGO, blaze_own::testing::heap().alloc(), |doc| {
            let Some(blaze) = doc.root().get("workspace").and_then(|it| it.get("metadata")).and_then(|it| it.get("blaze")) else {
                panic!("missing workspace.metadata.blaze table");
            };
            super::warnings_as_errors_from_table(&blaze)
        })
    };
    assert_eq!(parse("[workspace.metadata.blaze]\nlock = \"required\"\n")?, Ok(false));
    assert_eq!(parse("[workspace.metadata.blaze]\nwarnings-as-errors = false\n")?, Ok(false));
    assert_eq!(parse("[workspace.metadata.blaze]\nwarnings-as-errors = true\n")?, Ok(true));

    let bad = "[workspace.metadata.blaze]\nwarnings-as-errors = \"yes\"\n";
    let Err(err) = parse(bad)? else { panic!("accepted a string as a bool") };
    assert_eq!(&bad[err.start..err.end], "\"yes\"");
    Ok(())
}

#[test]
fn bl_targets_auto_discover_and_default_to_blaze_edition() -> Result<(), LayoutError<'static>> {
    let tree = Tree {
        files: &[
            ("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n[[test]]\nname = \"explicit\"\npath = \"other/explicit.bl\"\n"),
            ("pkg/src/lib.bl", ""),
            ("pkg/src/main.bl", ""),
            ("pkg/src/bin/two.bl", ""),
            ("pkg/src/bin/three/main.bl", ""),
            ("pkg/tests/a.bl", ""),
            ("pkg/tests/b/main.bl", ""),
            ("pkg/other/explicit.bl", ""),
            ("pkg/examples/e.bl", ""),
            ("pkg/benches/x.bl", ""),
        ],
    };
    let (units, _) = tree.read_as("pkg", true)?;
    let pkg = &units.members[0];
    assert_eq!(pkg.edition, edition::PackageEdition::BLAZE_DEFAULT);
    let Some(lib) = pkg.lib.as_ref() else { panic!("missing lib.bl") };
    assert_eq!((lib.name.as_str(), lib.root.as_str(), lib.found), ("pkg", "pkg/src/lib.bl", true));
    let bins: Vec<(&str, &str)> = pkg.bins.iter().map(|b| (b.name.as_str(), b.root.as_str())).collect();
    assert_eq!(
        bins,
        [
            ("pkg", "pkg/src/main.bl"),
            ("three", "pkg/src/bin/three/main.bl"),
            ("two", "pkg/src/bin/two.bl"),
        ]
    );
    let extras: Vec<(&str, &str)> = pkg.extras.iter().map(|e| (e.name.as_str(), e.root.as_str())).collect();
    assert_eq!(
        extras,
        [
            ("a", "pkg/tests/a.bl"),
            ("b", "pkg/tests/b/main.bl"),
            ("explicit", "pkg/other/explicit.bl"),
            ("e", "pkg/examples/e.bl"),
            ("x", "pkg/benches/x.bl"),
        ]
    );
    assert!(pkg.refused_targets.is_empty());

    // Plain `.rs` package with omitted edition keeps Rust 2015 default unchanged.
    let rs_tree = Tree {
        files: &[("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n"), ("pkg/src/lib.rs", "")],
    };
    let (rs_units, _) = rs_tree.read("pkg")?;
    assert_eq!(rs_units.members[0].edition, edition::PackageEdition::DEFAULT);
    Ok(())
}

#[test]
fn dual_bl_and_rs_targets_are_explicit_ambiguity_errors() -> Result<(), LayoutError<'static>> {
    // Dual src/lib.bl + src/lib.rs
    let dual_lib = Tree {
        files: &[
            ("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n"),
            ("pkg/src/lib.bl", ""),
            ("pkg/src/lib.rs", ""),
        ],
    };
    match dual_lib.read("pkg") {
        Err(LayoutError::AmbiguousTarget { first, second, .. }) => {
            assert_eq!(first.as_str(), "pkg/src/lib.bl");
            assert_eq!(second.as_str(), "pkg/src/lib.rs");
        }
        Ok(_) => panic!("expected AmbiguousTarget for dual lib.bl + lib.rs, got Ok"),
        Err(other) => panic!("expected AmbiguousTarget for dual lib.bl + lib.rs, got {other}"),
    }

    // Dual src/main.bl + src/main.rs
    let dual_main = Tree {
        files: &[
            ("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n"),
            ("pkg/src/main.bl", ""),
            ("pkg/src/main.rs", ""),
        ],
    };
    match dual_main.read("pkg") {
        Err(LayoutError::AmbiguousTarget { first, second, .. }) => {
            assert_eq!(first.as_str(), "pkg/src/main.bl");
            assert_eq!(second.as_str(), "pkg/src/main.rs");
        }
        Ok(_) => panic!("expected AmbiguousTarget for dual main.bl + main.rs, got Ok"),
        Err(other) => panic!("expected AmbiguousTarget for dual main.bl + main.rs, got {other}"),
    }

    // Dual src/bin/foo.bl + src/bin/foo.rs
    let dual_bin = Tree {
        files: &[
            ("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n"),
            ("pkg/src/bin/foo.bl", ""),
            ("pkg/src/bin/foo.rs", ""),
        ],
    };
    match dual_bin.read("pkg") {
        Err(LayoutError::AmbiguousTarget { first, second, .. }) => {
            assert_eq!(first.as_str(), "pkg/src/bin/foo.bl");
            assert_eq!(second.as_str(), "pkg/src/bin/foo.rs");
        }
        Ok(_) => panic!("expected AmbiguousTarget for dual bin foo.bl + foo.rs, got Ok"),
        Err(other) => panic!("expected AmbiguousTarget for dual bin foo.bl + foo.rs, got {other}"),
    }

    // Dual tests/a.bl + tests/a.rs is refused with TargetRefused::Ambiguous naming both files.
    let dual_test = Tree {
        files: &[
            ("pkg/Cargo.toml", "[package]\nname = \"pkg\"\n"),
            ("pkg/src/lib.bl", ""),
            ("pkg/tests/a.bl", ""),
            ("pkg/tests/a.rs", ""),
        ],
    };
    let (units, _) = dual_test.read_as("pkg", true)?;
    let pkg = &units.members[0];
    assert!(pkg.extras.is_empty(), "ambiguous test target must not be emitted");
    assert_eq!(pkg.refused_targets.len(), 1);
    match &pkg.refused_targets[0].why {
        super::TargetRefused::Ambiguous { first, second } => {
            assert_eq!(first.as_str(), "pkg/tests/a.bl");
            assert_eq!(second.as_str(), "pkg/tests/a.rs");
        }
        other => panic!("expected TargetRefused::Ambiguous, got {other}"),
    }
    Ok(())
}

#[test]
fn inherited_path_must_identify_the_declared_package_and_version() -> Result<(), LayoutError<'static>> {
    for (name, req, error) in [
        ("real-lib", "=1.2.3", None),
        ("real_lib", "=1.2.3", Some("package")),
        ("real-lib", "^2", Some("version")),
    ] {
        let root = format!(r#"[workspace]
members = ["app"]
[workspace.package]
version = "1.2.3+local"
[workspace.dependencies]
alias = {{ package = "{name}", version = "{req}", path = "lib", features = ["base"], default-features = false }}
"#);
        let app = r#"[package]
name = "app"
[target.'cfg(unix)'.build-dependencies]
alias = { workspace = true, optional = true, features = ["extra"] }
"#;
        let tree = Tree {
            files: &[
                ("Cargo.toml", root.as_str()),
                ("app/Cargo.toml", app),
                ("app/src/lib.rs", ""),
                ("lib/Cargo.toml", "[package]\nname = \"real-lib\"\nversion.workspace = true\n[features]\nbase = []\nextra = []\n"),
                ("lib/src/lib.rs", ""),
            ],
        };
        let result = tree.read("");
        if let Some(expected) = error {
            assert!(matches!(result, Err(LayoutError::Expected { key, .. }) if key == expected));
        } else {
            let (units, _) = result?;
            let app = &units.members[0];
            let dep = &app.dependencies[0];
            assert_eq!(dep.package.as_str(), "real-lib");
            assert_eq!(dep.kind, DepKind::Build);
            assert_eq!(dep.target.as_ref().map(|target| target.as_str()), Some("cfg(unix)"));
            assert!(dep.optional && !dep.default_features);
            assert_eq!(dep.features.iter().map(|f| f.as_str()).collect::<Vec<_>>(), ["base", "extra"]);
            assert_eq!(app.features[0].enables[0].as_str(), "dep:alias");
        }
    }
    Ok(())
}

#[test]
fn workspace_errors_distinguish_bad_exclusions_and_version_requirements() {
    let bad_glob = Tree { files: &[("Cargo.toml", "[workspace]\nexclude = ['crates/[abc']\n")] };
    assert!(matches!(
        bad_glob.read(""),
        Err(LayoutError::Expected { key: "workspace.exclude", kind, .. }) if kind.contains("closing")
    ));
    let bad_req = Tree {
        files: &[
            ("Cargo.toml", "[workspace]\n[package]\nname = 'app'\n[dependencies]\nx = { path = 'x', version = '01' }\n"),
            ("x/Cargo.toml", "[package]\nname = 'x'\nversion = '1.0.0'\n"),
        ],
    };
    assert!(matches!(
        bad_req.read(""),
        Err(LayoutError::Expected { key: "version", kind, .. }) if kind.contains("leading zeros")
    ));
}

#[test]
fn excluded_path_is_validated_only_when_its_manifest_is_loaded() -> Result<(), LayoutError<'static>> {
    let tree = Tree {
        files: &[
            ("Cargo.toml", "[workspace]\nexclude = [\"vendor\"]\n[package]\nname = \"app\"\n[dependencies]\nx = { path = \"vendor\", version = \"1\" }\n"),
            ("src/lib.rs", ""),
            ("vendor/Cargo.toml", "[package]\nname = \"x\"\nversion = \"2.0.0\"\n"),
            ("vendor/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read("")?;
    assert!(matches!(units.members[0].dependencies[0].source, Source::Path(_)));
    assert!(matches!(tree.read_opts("", false, true), Err(LayoutError::Expected { key: "version", .. })));
    Ok(())
}

#[test]
fn workspace_dependency_respects_member_default_features_override() -> Result<(), LayoutError<'static>> {
    let root = r#"
[workspace]
members = ["crates/app"]

[workspace.dependencies]
ws_default = { path = "libs/ws_default" }
ws_disabled = { path = "libs/ws_disabled", default-features = false }
ws_enabled = { path = "libs/ws_enabled", default-features = true }
ws_keep_on = { path = "libs/ws_keep_on" }
ws_keep_off = { path = "libs/ws_keep_off", default-features = false }
"#;
    let app = r#"
[package]
name = "app"
edition = "2024"

[dependencies]
ws_default = { workspace = true, default-features = false }
ws_disabled = { workspace = true, default-features = true }
ws_enabled = { workspace = true, default-features = false }
ws_keep_on = { workspace = true }
ws_keep_off = { workspace = true }
"#;
    let tree = Tree {
        files: &[
            ("ws/Cargo.toml", root),
            ("ws/crates/app/Cargo.toml", app),
            ("ws/crates/app/src/lib.rs", ""),
            ("ws/libs/ws_default/Cargo.toml", "[package]\nname = \"ws_default\"\n"),
            ("ws/libs/ws_default/src/lib.rs", ""),
            ("ws/libs/ws_disabled/Cargo.toml", "[package]\nname = \"ws_disabled\"\n"),
            ("ws/libs/ws_disabled/src/lib.rs", ""),
            ("ws/libs/ws_enabled/Cargo.toml", "[package]\nname = \"ws_enabled\"\n"),
            ("ws/libs/ws_enabled/src/lib.rs", ""),
            ("ws/libs/ws_keep_on/Cargo.toml", "[package]\nname = \"ws_keep_on\"\n"),
            ("ws/libs/ws_keep_on/src/lib.rs", ""),
            ("ws/libs/ws_keep_off/Cargo.toml", "[package]\nname = \"ws_keep_off\"\n"),
            ("ws/libs/ws_keep_off/src/lib.rs", ""),
        ],
    };
    let (units, _) = tree.read("ws")?;
    let Some(app_member) = units.members.iter().find(|m| m.name.as_str() == "app") else { panic!("missing app member") };
    let flag = |name: &str| {
        app_member
            .dependencies
            .iter()
            .find(|d| d.name.as_str() == name)
            .map(|dep| dep.default_features)
    };
    assert_eq!(flag("ws_default"), Some(false), "member `default-features = false` must override implicit workspace default");
    assert_eq!(flag("ws_disabled"), Some(true), "member `default-features = true` must override workspace `default-features = false`");
    assert_eq!(flag("ws_enabled"), Some(false), "member `default-features = false` must override workspace `default-features = true`");
    assert_eq!(flag("ws_keep_on"), Some(true), "omitted member `default-features` inherits implicit workspace true");
    assert_eq!(flag("ws_keep_off"), Some(false), "omitted member `default-features` inherits workspace `default-features = false`");
    Ok(())
}

#[test]
fn inherited_defaults_stay_with_the_alias_across_versions() -> Result<(), LayoutError<'static>> {
    let root = r#"
[workspace]
members = ["app"]

[workspace.dependencies]
old = { package = "shared", version = "=1.0.0", default-features = true }
new = { package = "shared", version = "=2.0.0", default-features = true }
"#;
    let app = r#"
[package]
name = "app"
edition = "2024"

[dependencies]
new = { workspace = true, default-features = false }
old.workspace = true
"#;
    let tree = Tree {
        files: &[("ws/Cargo.toml", root), ("ws/app/Cargo.toml", app), ("ws/app/src/lib.rs", "")],
    };
    let (units, _) = tree.read("ws")?;
    let deps = &units.members[0].dependencies;
    assert_eq!(deps.len(), 2);
    for (alias, version, defaults) in [("old", "=1.0.0", true), ("new", "=2.0.0", false)] {
        let Some(dep) = deps.iter().find(|d| d.name.as_str() == alias) else { panic!("missing inherited alias") };
        assert_eq!(dep.package.as_str(), "shared");
        let Source::Registry { req: Some(req), .. } = &dep.source else { panic!("expected registry requirement") };
        assert_eq!(req.as_str(), version);
        assert_eq!(dep.default_features, defaults);
    }
    Ok(())
}

#[test]
fn layout_rejects_nonportable_roots_and_invalid_listing_components() -> Result<(), LayoutError<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    for path in ["/pkg", "C:/pkg", "./d:pkg", "x/../C:/pkg", "pkg\\src", "pkg\0name", "../pkg"] {
        assert!(Layout::new(path, alloc).is_err(), "{path:?}");
    }
    for name in ["", ".", "..", "a/b", "a\\b", "bad\0.rs", "D:bad.rs"] {
        let mut layout = Layout::new("", alloc)?;
        layout.listing("src/bin", Some(&[Entry { name, is_dir: false }]));
        assert!(matches!(layout.pass(), Err(LayoutError::Expected { key: "directory listing", .. })));
    }
    for spec in [
        "[lib]\npath = '../pkg'",
        "[lib]\npath = 'D:/lib.rs'",
        "build = 'src\\build.rs'",
        "readme = '../../README.md'",
        "[[bin]]\nname = 'x'\npath = 'src/..'",
    ] {
        let manifest = format!("[package]\nname = 'pkg'\n{spec}\n");
        let tree = Tree { files: &[("pkg/Cargo.toml", manifest.as_str()), ("pkg/src/lib.rs", "")] };
        assert!(tree.read("pkg").is_err(), "{spec}");
    }
    Ok(())
}

#[test]
fn duplicate_written_bins_are_rejected_even_without_discovery() {
    let manifest = "[package]\nname = 'p'\nautobins = false\n[[bin]]\nname = 'run'\npath = 'a.rs'\n[[bin]]\nname = 'run'\npath = 'b.rs'\n";
    let tree = Tree { files: &[("Cargo.toml", manifest)] };
    assert!(matches!(tree.read(""), Err(LayoutError::Expected { key: "bin.name", .. })));
}

#[test]
fn overlapping_members_and_cyclic_paths_preserve_first_discovery() -> Result<(), LayoutError<'static>> {
    let root = "[workspace]\nmembers = ['crates/*', 'crates/*', 'crates/./a']\nexclude = ['crates/skip*']\n[workspace.dependencies]\nb = { path = 'crates/b', features = ['x', 'y'] }\n";
    let a = "[package]\nname = 'a'\nreadme = '../../docs/./README.md'\n[dependencies]\nb = { workspace = true, features = ['y', 'z', 'z'] }\n";
    let b = "[package]\nname = 'b'\n[dependencies]\na = { path = '../a' }\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", root),
            ("crates/a/Cargo.toml", a),
            ("crates/b/Cargo.toml", b),
            ("crates/skip-me/Cargo.toml", "[package]\nname = 'skip-me'\n"),
        ],
    };
    let (units, _) = tree.read("")?;
    assert!(units.members.iter().map(|m| m.name.as_str()).eq(["a", "b"]));
    assert_eq!(units.members[0].meta.vars().readme, "../../docs/README.md");
    assert!(units.members[0].dependencies[0].features.iter().map(|s| s.as_str()).eq(["x", "y", "z"]));
    Ok(())
}

#[test]
fn inheritance_must_reach_an_offering_workspace() {
    for field in ["edition.workspace = true", "version.workspace = true", "[dependencies]\nx.workspace = true"] {
        let text = format!("[package]\nname = 'p'\n{field}\n");
        let tree = Tree { files: &[("Cargo.toml", text.as_str())] };
        assert!(matches!(tree.read(""), Err(LayoutError::NotInherited { .. })), "{field}");
    }
    let cycle = Tree {
        files: &[
            ("a/Cargo.toml", "[package]\nname='a'\nworkspace='../b'"),
            ("b/Cargo.toml", "[package]\nname='b'\nworkspace='../a'"),
        ],
    };
    assert!(matches!(cycle.read("a"), Err(LayoutError::NotARoot { .. })));
    let self_member = Tree {
        files: &[
            ("Cargo.toml", "[workspace]\nmembers=['a']"),
            ("a/Cargo.toml", "[package]\nname='a'\nworkspace='.'"),
        ],
    };
    assert!(matches!(self_member.read(""), Err(LayoutError::Expected { key: "package.workspace", .. })));
}

#[test]
fn target_and_member_paths_stay_under_the_anchor() -> Result<(), LayoutError<'static>> {
    let deep = "../".repeat(4096);
    for text in [
        format!("[workspace]\nmembers=['{deep}pkg']"),
        format!("[package]\nname='p'\nworkspace='{deep}pkg'"),
        format!("[package]\nname='p'\n[lib]\npath='{deep}lib.rs'"),
        "[package]\nname='p'\nbuild='/build.rs'".to_owned(),
        "[package]\nname='p'\n[lib]\npath=\"src/\\u0000.rs\"".to_owned(),
    ] {
        let tree = Tree { files: &[("p/Cargo.toml", text.as_str())] };
        assert!(tree.read("p").is_err());
    }
    let tree = Tree { files: &[("p/Cargo.toml", "[package]\nname='p'\n[lib]\npath='../shared/./lib.rs'")] };
    let (units, _) = tree.read("p")?;
    assert_eq!(units.members[0].lib.as_ref().map(|lib| lib.root.as_str()), Some("shared/lib.rs"));
    Ok(())
}

#[test]
fn discovery_rejects_two_rust_roots_until_one_is_claimed() -> Result<(), LayoutError<'static>> {
    let package = "[package]\nname='p'\nedition='2021'\n";
    let tree = Tree { files: &[("Cargo.toml", package), ("src/bin/x.rs", ""), ("src/bin/x/main.rs", "")] };
    assert!(matches!(tree.read(""), Err(LayoutError::AmbiguousTarget { .. })));
    let renamed = format!("{package}[[bin]]\nname='other'\npath='src/bin/x.rs'\n[[example]]\nname='show'");
    let tree = Tree {
        files: &[
            ("Cargo.toml", renamed.as_str()),
            ("src/bin/x.rs", ""),
            ("src/bin/x/main.rs", ""),
            ("examples/show.rs", ""),
            ("examples/show/main.rs", ""),
        ],
    };
    let (units, _) = tree.read_as("", true)?;
    let member = &units.members[0];
    assert!(member.bins.iter().map(|bin| bin.name.as_str()).eq(["other", "x"]));
    assert_eq!(member.bins[1].root.as_str(), "src/bin/x/main.rs");
    assert!(member.extras.is_empty());
    assert_eq!(member.refused_targets.len(), 1);
    assert!(matches!(member.refused_targets[0].why, super::TargetRefused::Ambiguous { .. }));
    // Pathless tables also need the remaining root, even when the claim comes later.
    let claimed = format!("{package}[[bin]]\nname='x'\n[[bin]]\nname='other'\npath='src/bin/x.rs'\n[[example]]\nname='show'\n[[example]]\nname='alias'\npath='examples/show.rs'");
    let tree = Tree {
        files: &[
            ("Cargo.toml", claimed.as_str()),
            ("src/bin/x.rs", ""),
            ("src/bin/x/main.rs", ""),
            ("examples/show.rs", ""),
            ("examples/show/main.rs", ""),
        ],
    };
    let (units, _) = tree.read_as("", true)?;
    let member = &units.members[0];
    assert_eq!(member.bins[0].root.as_str(), "src/bin/x/main.rs");
    assert!(member.refused_targets.is_empty());
    assert_eq!(member.extras[1].root.as_str(), "examples/show/main.rs");
    let text = format!("{package}[[example]]\nname='show'\npath='a.rs'\n[[example]]\nname='show'\npath='b.rs'");
    let tree = Tree { files: &[("Cargo.toml", text.as_str())] };
    let (units, _) = tree.read_as("", true)?;
    assert_eq!(units.members[0].extras.len(), 1);
    assert!(matches!(units.members[0].refused_targets[0].why, super::TargetRefused::Duplicate { .. }));
    Ok(())
}

#[test]
fn hidden_blaze_files_cannot_change_edition_or_disable_build_scripts() -> Result<(), LayoutError<'static>> {
    let package = "[package]\nname='p'\nautolib=false\nautobins=false\nautoexamples=false\n";
    let tree = Tree {
        files: &[
            ("Cargo.toml", package),
            ("build.rs", ""),
            ("src/lib.bl", ""),
            ("src/main.bl", ""),
            ("src/bin/tool/main.bl", ""),
            ("examples/demo.bl", ""),
        ],
    };
    let (units, _) = tree.read_as("", true)?;
    assert_eq!(units.members[0].edition, edition::PackageEdition::DEFAULT);
    assert!(units.members[0].build.is_some());
    let text = format!("{package}[[bin]]\nname='tool'");
    let tree = Tree { files: &[("Cargo.toml", text.as_str()), ("src/bin/tool/main.bl", "")] };
    let (units, _) = tree.read("")?;
    assert_eq!(units.members[0].edition, edition::PackageEdition::BLAZE_DEFAULT);
    Ok(())
}

#[test]
fn optional_aliases_need_an_activation_even_in_feature_cycles() -> Result<(), LayoutError<'static>> {
    let package = "[package]\nname='p'\n[dependencies]\nx={version='1',optional=true}\ny='1'\n[features]\n";
    for features in [
        "x=[]", "x=['x?/f']", "a=['dep:y']", "a=['y?/f']", "a=['dep:']", "a=['x?/']",
        "a=['dep:x/f']", "a=['x/f/g']", "a=['x','dep:x']", "a=['missing']",
    ] {
        let text = format!("{package}{features}");
        let tree = Tree { files: &[("Cargo.toml", text.as_str())] };
        assert!(tree.read("").is_err(), "{features}");
    }
    for activation in ["dep:x", "x/f"] {
        let text = format!("{package}x=['a']\na=['x','x?/debug','{activation}']");
        let tree = Tree { files: &[("Cargo.toml", text.as_str())] };
        let (units, _) = tree.read("")?;
        assert_eq!(units.members[0].features.len(), 2);
    }
    Ok(())
}

#[test]
fn a_patch_also_required_by_path_cannot_hide_missing_descendants() {
    let app = "[package]\nname = 'app'\n[dependencies]\np = { path = 'p' }\n[patch.crates-io]\np = { path = 'p' }\n";
    let patch = "[package]\nname = 'p'\n[dependencies]\nmissing = { path = '../missing' }\n";
    let tree = Tree { files: &[("Cargo.toml", app), ("p/Cargo.toml", patch)] };
    assert!(matches!(tree.read_opts("", false, true), Err(LayoutError::NoManifest { path }) if path.as_str() == "missing/Cargo.toml"));
}
