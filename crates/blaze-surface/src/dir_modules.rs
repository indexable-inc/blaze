//! Directory modules from a source inventory. No file reads or item key generation.

use blaze_own::Alloc;

use crate::scratch::ScratchVec;

/// One direct child. Paths borrow the inventory, including for directory-only nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirModule<'a> {
    /// Slash-separated module path relative to the crate root, e.g. `foo/bar`.
    pub path: &'a str,
    /// Last component of `path`.
    pub name: &'a str,
    /// Original source path, or `None` for a directory with only descendants.
    pub file: Option<&'a str>,
    parent: &'a str,
}

/// Children grouped by parent, then by name.
pub struct DirModules<'alloc, 'a>(ScratchVec<'alloc, DirModule<'a>>);

impl<'a> DirModules<'_, 'a> {
    /// Direct children in lexical order. Pass `""` for the root or a child's
    /// `path` for its children. Leaves and unknown paths both return an empty slice.
    pub fn children(&self, parent: &str) -> &[DirModule<'a>] {
        let rows = self.0.as_slice();
        let start = rows.partition_point(|row| row.parent < parent);
        let rest = rows.split_at(start).1;
        rest.split_at(rest.partition_point(|row| row.parent == parent)).0
    }
}

/// Invalid source inventory. Both conflicting spellings are retained for diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirModuleError<'a> {
    InvalidPath { file: &'a str },
    InvalidIdentifier { file: &'a str, segment: &'a str },
    Duplicate { path: &'a str, first: &'a str, second: &'a str },
}

/// Check inventory path syntax before deciding which files belong to directory
/// discovery. A root mod.rs is syntactically valid and may be claimed explicitly.
pub fn validate_dir_module_path<'a>(file: &'a str) -> Result<(), DirModuleError<'a>> {
    if file == "src" || file.contains('\\') || file.contains('\0')
        || matches!(file.as_bytes(), [drive, b':', ..] if drive.is_ascii_alphabetic())
        || file.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(DirModuleError::InvalidPath { file });
    }
    Ok(())
}

/// Discover modules relative to the crate root, stripping at most one leading `src/`.
/// Every entry must be a relative file path with forward slashes, no empty,
/// dot or parent components, and no bare `src`. Reject malformed paths even
/// for non-Rust files. Ignore other non-`.rs` files and root `lib.rs` and `main.rs`.
/// Nested `lib.rs` and `main.rs` are modules. Only plain ASCII identifiers
/// are accepted, excluding Rust 2024 strict and reserved keywords and lone `_`.
/// An inner `mod.rs` names its directory. Root `mod.rs` has no directory to name.
/// Both layouts may coexist, but two files naming the same module are a duplicate.
/// Validate files in lexical order before checking for conflicts in parent/name order.
pub fn discover_dir_modules<'alloc, 'a>(
    paths: &[&'a str],
    alloc: Alloc<'alloc>,
) -> Result<DirModules<'alloc, 'a>, DirModuleError<'a>> {
    let mut files = ScratchVec::from_slice_in(paths, alloc);
    files.sort_unstable();
    let mut rows = ScratchVec::with_capacity_in(files.len(), alloc);
    for &file in files.iter() {
        validate_dir_module_path(file)?;
        let relative = file.strip_prefix("src/").unwrap_or(file);
        let Some(stem) = relative.strip_suffix(".rs") else { continue };
        if matches!(stem, "lib" | "main") {
            continue;
        }
        if stem == "mod" {
            return Err(DirModuleError::InvalidPath { file });
        }
        let path = stem.strip_suffix("/mod").map_or(stem, |dir| dir);
        let mut parent = "";
        let ends = path.match_indices('/').map(|(i, _)| i).chain(core::iter::once(path.len()));
        for end in ends {
            let prefix = path.split_at(end).0;
            let name = prefix.rsplit_once('/').map_or(prefix, |(_, last)| last);
            if !module_identifier(name) {
                return Err(DirModuleError::InvalidIdentifier { file, segment: name });
            }
            with alloc = alloc {
                rows.push(DirModule { path: prefix, name, file: (end == path.len()).then_some(file), parent });
            }
            parent = prefix;
        }
    }

    // Keep the file before any placeholders contributed by descendants.
    rows.sort_unstable_by_key(|row| (row.parent, row.name, row.file.is_none(), row.file));
    for (left, right) in rows.iter().zip(rows.iter().skip(1)) {
        if let (Some(first), Some(second)) = (left.file, right.file) {
            if left.path == right.path {
                return Err(DirModuleError::Duplicate { path: left.path, first, second });
            }
        }
    }
    rows.dedup_by(|a, b| a.path == b.path);
    Ok(DirModules(rows))
}

fn module_identifier(name: &str) -> bool {
    let mut bytes = name.bytes();
    matches!(bytes.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        && !matches!(name,
            "_" | "Self" | "abstract" | "as" | "async" | "await" | "become" | "box" | "break"
            | "const" | "continue" | "crate" | "do" | "dyn" | "else" | "enum" | "extern" | "false"
            | "final" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let" | "loop" | "macro"
            | "match" | "mod" | "move" | "mut" | "override" | "priv" | "pub" | "ref" | "return"
            | "self" | "static" | "struct" | "super" | "trait" | "true" | "try" | "type" | "typeof"
            | "unsafe" | "unsized" | "use" | "virtual" | "where" | "while" | "yield"
        )
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use crate::{DirModuleError, discover_dir_modules, validate_dir_module_path};

    #[test]
    fn directory_nodes_and_files_share_one_ordered_tree() {
        let alloc = heap().alloc();
        for (source, child) in [
            ("src/foo.rs", "src/foo/bar.rs"),
            ("src/foo/mod.rs", "src/foo/bar.rs"),
            ("foo.rs", "foo/bar.rs"),
            ("foo/mod.rs", "foo/bar.rs"),
        ] {
            let mut files = [
                child, "src/main.rs", "a/b/c.rs", "src/lib.rs", "main.rs", "lib.rs",
                "src/a/b/_d2.rs", "foo/lib.rs", "src/foo/main.rs", source,
                "README.md", "src/notes.txt", "Cargo.toml", "src/bad-name.txt",
            ];
            let Ok(tree) = discover_dir_modules(&files, alloc) else { panic!("valid inventory") };
            files.reverse();
            let Ok(reversed) = discover_dir_modules(&files, alloc) else { panic!("valid inventory") };
            for parent in ["", "a", "a/b", "foo"] {
                assert_eq!(tree.children(parent), reversed.children(parent));
            }
            let [a, foo] = tree.children("") else { panic!("two root children") };
            assert_eq!((a.name, a.path, a.file), ("a", "a", None));
            assert_eq!((foo.name, foo.path, foo.file), ("foo", "foo", Some(source)));
            assert!(foo.file.is_some_and(|file| core::ptr::eq(file, source)));
            let [b] = tree.children(a.path) else { panic!("one intermediate directory") };
            assert_eq!((b.name, b.path, b.file), ("b", "a/b", None));
            let [d, c] = tree.children(b.path) else { panic!("two leaves") };
            assert_eq!((d.name, d.file), ("_d2", Some("src/a/b/_d2.rs")));
            assert_eq!((c.path, c.file), ("a/b/c", Some("a/b/c.rs")));
            let [bar, lib, main] = tree.children(foo.path) else { panic!("three foo children") };
            assert_eq!((bar.path, bar.file), ("foo/bar", Some(child)));
            assert_eq!((lib.name, lib.file), ("lib", Some("foo/lib.rs")));
            assert_eq!((main.name, main.file), ("main", Some("src/foo/main.rs")));
            assert!(tree.children(bar.path).is_empty());
            assert!(tree.children("absent").is_empty());
        }
    }

    #[test]
    fn only_the_first_src_is_a_layout_prefix() {
        let files = ["src/src/foo.rs", "foo.rs"];
        let Ok(tree) = discover_dir_modules(&files, heap().alloc()) else { panic!("distinct paths") };
        let [foo, src] = tree.children("") else { panic!("two root children") };
        assert_eq!((foo.path, foo.file), ("foo", Some("foo.rs")));
        assert_eq!((src.path, src.file), ("src", None));
        let [inner] = tree.children(src.path) else { panic!("one nested module") };
        assert_eq!((inner.path, inner.file), ("src/foo", Some("src/src/foo.rs")));
    }

    #[test]
    fn conflicts_report_both_sources_in_stable_order() {
        let alloc = heap().alloc();
        for (first, second) in [
            ("src/foo.rs", "src/foo.rs"),
            ("src/foo.rs", "src/foo/mod.rs"),
            ("foo.rs", "foo/mod.rs"),
            ("foo.rs", "src/foo.rs"),
            ("foo/mod.rs", "src/foo.rs"),
        ] {
            for files in [[first, second, "src/foo/bar.rs"], [second, "src/foo/bar.rs", first]] {
                assert_eq!(
                    discover_dir_modules(&files, alloc).err(),
                    Some(DirModuleError::Duplicate { path: "foo", first, second }),
                );
            }
        }
    }

    #[test]
    fn invalid_segments_and_paths_are_distinct() {
        let alloc = heap().alloc();
        for (file, segment) in [
            ("src/foo-bar.rs", "foo-bar"), ("src/123.rs", "123"), ("src/type.rs", "type"),
            ("src/mod/x.rs", "mod"), ("src/crate.rs", "crate"), ("src/self.rs", "self"),
            ("src/super.rs", "super"), ("src/Self.rs", "Self"), ("src/_.rs", "_"),
            ("foo-bar.rs", "foo-bar"), ("123.rs", "123"), ("type.rs", "type"),
            ("src/.rs", ""), ("src/é.rs", "é"), ("src/gen.rs", "gen"),
        ] {
            assert_eq!(
                discover_dir_modules(&[file], alloc).err(),
                Some(DirModuleError::InvalidIdentifier { file, segment }),
            );
        }
        for file in [
            "", "src", "src/", "/foo.rs", "./foo.rs", "foo//bar.rs", "../foo.rs",
            r"foo\bar.rs", "foo/bar/", "src/a//b.rs", "src/../x.rs",
            r"src\foo.rs", r"src/a\b.rs", "/src/foo.rs", "src/foo/./bar.rs", "foo\0.rs",
            "/README.md", "src/../notes.txt", r"src\notes.txt", "a//b.txt", "./Cargo.toml",
            "C:/README.md", "C:/src/foo.rs", "C:foo.rs", "c:foo.rs",
        ] {
            assert_eq!(validate_dir_module_path(file), Err(DirModuleError::InvalidPath { file }));
            assert_eq!(discover_dir_modules(&[file], alloc).err(), Some(DirModuleError::InvalidPath { file }));
        }
        for file in ["mod.rs", "src/mod.rs"] {
            assert_eq!(validate_dir_module_path(file), Ok(()));
            assert_eq!(discover_dir_modules(&[file], alloc).err(), Some(DirModuleError::InvalidPath { file }));
        }
    }
}
