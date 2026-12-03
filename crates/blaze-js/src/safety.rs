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

/// Proof wrapper certifying that every node in the wrapped [`Cst`] passed the fail-closed
/// safe-JS gate (Rule 74: verify-once).
pub(crate) struct VerifiedSafeTree<'a, 'src, 'alloc> {
    cst: &'a Cst<'src, 'alloc>,
}

impl<'a, 'src, 'alloc> VerifiedSafeTree<'a, 'src, 'alloc> {
    #[inline]
    pub(crate) fn cst(&self) -> &'a Cst<'src, 'alloc> {
        self.cst
    }
}

/// Scans every node in `cst` iteratively (O(N), zero recursion) and returns a
/// [`VerifiedSafeTree`] proof if and only if no disallowed low-level construct appears.
pub(crate) fn verify_safe_for_js<'a, 'src, 'alloc>(
    cst: &'a Cst<'src, 'alloc>,
) -> Result<VerifiedSafeTree<'a, 'src, 'alloc>, JsEmitError> {
    let nodes = cst.all_nodes();
    let mut idx = 0usize;
    while idx < nodes.len() {
        let node = &nodes[idx];
        match node.kind {
            SyntaxKind::UNSAFE_KW => {
                return Err(JsEmitError::UnsupportedUnsafe {
                    byte_offset: node.start,
                });
            }
            SyntaxKind::PTR_TYPE => {
                return Err(JsEmitError::RawPointerNotAllowedInJs {
                    byte_offset: node.start,
                });
            }
            SyntaxKind::ASM_EXPR => {
                return Err(JsEmitError::InlineAsmNotAllowedInJs {
                    byte_offset: node.start,
                });
            }
            SyntaxKind::UNION => {
                return Err(JsEmitError::UntaggedUnionNotAllowedInJs {
                    byte_offset: node.start,
                });
            }
            SyntaxKind::EXTERN_BLOCK => {
                return Err(JsEmitError::ExternBlockNotAllowedInJs {
                    byte_offset: node.start,
                });
            }
            SyntaxKind::MACRO_CALL => {
                if let Ok(raw_idx) = u32::try_from(idx) {
                    let _ = raw_idx;
                }
                if let Some(path_id) = node.first_child.and_then(|first| {
                    find_direct_path(cst, first)
                }) {
                    let path_text = cst.trimmed_text(path_id);
                    if is_asm_macro_path(path_text) {
                        return Err(JsEmitError::InlineAsmNotAllowedInJs {
                            byte_offset: node.start,
                        });
                    }
                }
            }
            SyntaxKind::ERROR => {
                return Err(JsEmitError::ParseError {
                    byte_offset: node.start,
                });
            }
            _ => {}
        }
        idx += 1;
    }

    Ok(VerifiedSafeTree { cst })
}

fn find_direct_path(cst: &Cst<'_, '_>, first_child: NodeId) -> Option<NodeId> {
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

fn is_asm_macro_path(path: &str) -> bool {
    let last = match path.rsplit("::").next() {
        Some(seg) => seg.trim(),
        None => path.trim(),
    };
    matches!(last, "asm" | "global_asm" | "naked_asm")
}
