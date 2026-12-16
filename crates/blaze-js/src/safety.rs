//! Fail-closed safety gate for Blaze -> ES2024 JS emission (Rules 3, 73, 74).
//!
//! Verifies once that the parsed CST contains zero `unsafe` blocks/items, zero raw pointer
//! types/casts (`*const T`, `*mut T`), zero inline assembly (`asm!`, `global_asm!`,
//! `naked_asm!`), zero C-style untagged `union` declarations, and zero `extern` blocks.
//!
//! Only this module can construct [`VerifiedSafeTree`], so downstream codegen cannot run on
//! unverified input.

#![blaze::sans_io]

use parser::SyntaxKind;

use crate::JsEmitError;
use crate::cst::{Cst, NodeId};
use crate::types::{last_path_segment, seg_ident_name};

/// Proof wrapper certifying that every node in the wrapped [`Cst`] passed the fail-closed
/// safe-JS gate (Rule 74: verify-once).
pub(crate) struct VerifiedSafeTree<'a, 'src> {
    cst: &'a Cst<'src>,
}

impl<'a, 'src> VerifiedSafeTree<'a, 'src> {
    #[inline]
    pub(crate) fn cst(&self) -> &'a Cst<'src> {
        self.cst
    }
}

/// Scans every node in `cst` iteratively (O(N), zero recursion) and returns a
/// [`VerifiedSafeTree`] proof if and only if no disallowed low-level construct appears.
pub(crate) fn verify_safe_for_js<'a, 'src>(
    cst: &'a Cst<'src>,
) -> Result<VerifiedSafeTree<'a, 'src>, JsEmitError> {
    let nodes = cst.all_nodes();
    let mut idx = 0usize;
    while idx < nodes.len() {
        let node = &nodes[idx];
        let kind = node.kind;
        if kind == SyntaxKind::UNSAFE_KW {
            return Err(JsEmitError::UnsupportedUnsafe {
                byte_offset: node.start,
            });
        } else if kind == SyntaxKind::PTR_TYPE {
            return Err(JsEmitError::RawPointerNotAllowedInJs {
                byte_offset: node.start,
            });
        } else if kind == SyntaxKind::ASM_EXPR {
            return Err(JsEmitError::InlineAsmNotAllowedInJs {
                byte_offset: node.start,
            });
        } else if kind == SyntaxKind::UNION {
            return Err(JsEmitError::UntaggedUnionNotAllowedInJs {
                byte_offset: node.start,
            });
        } else if kind == SyntaxKind::EXTERN_BLOCK {
            return Err(JsEmitError::ExternBlockNotAllowedInJs {
                byte_offset: node.start,
            });
        } else if kind == SyntaxKind::MACRO_CALL {
            let segment = node.first_child
                .and_then(|first| find_direct_path(cst, first))
                .and_then(|path| last_path_segment(cst, path));
            if let Some(seg) = segment {
                let name = seg_ident_name(cst, seg);
                let ident = name.strip_prefix("r#").unwrap_or(name);
                if matches!(ident, "asm" | "global_asm" | "naked_asm") {
                    return Err(JsEmitError::InlineAsmNotAllowedInJs {
                        byte_offset: node.start,
                    });
                }
            }
        } else if kind == SyntaxKind::ERROR {
            return Err(JsEmitError::ParseError {
                byte_offset: node.start,
            });
        }
        idx += 1;
    }

    Ok(VerifiedSafeTree { cst })
}

fn find_direct_path(cst: &Cst<'_>, first_child: NodeId) -> Option<NodeId> {
    let mut cur = Some(first_child);
    while let Some(id) = cur {
        let n = cst.node(id);
        if n.kind == SyntaxKind::PATH {
            return Some(id);
        }
        cur = n.next_sibling;
    }
    None
}
