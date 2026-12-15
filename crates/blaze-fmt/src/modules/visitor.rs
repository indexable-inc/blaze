// Follows `src/tools/rustfmt/src/modules/visitor.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use crate::ast;
use crate::attr::MetaVisitor;
use crate::span::sym;

/// Extracts `path = "foo.rs"` from attributes.
#[derive(Default)]
pub(crate) struct PathVisitor {
    /// A list of path defined in attributes.
    paths: Vec<String>,
}

impl PathVisitor {
    pub(crate) fn paths(self) -> Vec<String> {
        self.paths
    }
}

impl<'ast> MetaVisitor<'ast> for PathVisitor {
    fn visit_meta_name_value(
        &mut self,
        meta_item: &'ast ast::MetaItem,
        lit: &'ast ast::MetaItemLit,
    ) {
        if meta_item.has_name(sym::path) {
            if let Some(symbol) = lit.kind.str() {
                #[cfg(windows)]
                self.paths.push(symbol.as_str().replace("/", "\\"));
                #[cfg(not(windows))]
                self.paths.push(symbol.to_string());
            }
        }
    }
}
