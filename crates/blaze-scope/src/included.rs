//! Where an `include!` reads, and where the modules its file writes are found.
//!
//! The rules. The pinned library, core `macros/mod.rs`, `include!`: "Parses a file as an
//! expression or an item according to the context. The file is located relative to the current
//! file (similarly to how modules are found)." The Reference, "Modules", "Module Source
//! Filenames": "A module without a body is loaded from an external file. When the module does
//! not have a `path` attribute, the path to the file mirrors the logical module path. Ancestor
//! module path components are directories, and the module's contents are in a file with the
//! name of the module plus the `.rs` extension."
//!
//! The Reference has no sentence for a `mod x;` an INCLUDED file writes. What real crates rest
//! on (libp2p-identity 0.2: `mod proto { include!("generated/mod.rs"); .. }` in `src/lib.rs`,
//! whose `generated/mod.rs` writes `pub mod keys_proto;` beside itself, at
//! `src/generated/keys_proto.rs`) is that the included file is the current file of what it
//! writes: its folder is where its `mod x;` is looked for (`x.rs`, then `x/mod.rs`) and what
//! its `#[path]` is relative to, whatever module the `include!` call stands in. An inline
//! `mod y { mod z; }` in the included file then looks under that folder's `y/`, as in any file.

use blaze_expand::seen::SeenRoot;
use blaze_own::Alloc;
use crate::guarded::GuardedString;

/// The path from [`crate::include_place::include_place`] in the reader's path space.
/// A relative path starts in the folder of `calling`, even when an earlier include reached
/// a sibling package. An absolute path must start under the crate's visible manifest directory.
///
/// [`crate::include_place::served_tree`] anchors paths at the package for registry crates,
/// the repository for Git dependencies, and the workspace for members. Only members can
/// climb above that tree with relative paths (#1638). A refused path gives `None`.
pub fn included_file<'a>(package: &str, seen: Option<SeenRoot<'_>>, calling: &str, written: &str, alloc: Alloc<'a>) -> Option<GuardedString<'a>> {
    crate::include_place::include_place(package, seen, calling, written, alloc).map(|place| place.path)
}

/// One successful token read. Keep the spelling to distinguish the outer
/// builtin's input from an eager include in the argument of a virtual file.
#[derive(Clone, Copy)]
pub(crate) struct TokenSource<'a> {
    pub written: &'a str,
    pub path: &'a str,
    pub bytes: &'a [u8],
}

impl TokenSource<'_> {
    pub fn supplied(&self, reads: &blaze_expand::Reads<'_>) -> bool {
        reads.list().iter().any(|read| {
            read.kind == blaze_expand::ReadKind::IncludeStr && reads.subject(read) == self.written
        })
    }
}
