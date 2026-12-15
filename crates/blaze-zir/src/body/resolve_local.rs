//! Lookup through the items declared in a body's own block scopes.

use super::form::{BadRow, RowIdx, ScopeId};
use super::view::ZirBodyView;

/// The item a one-segment path names among the body's own, through its scope chain.
pub(crate) fn local_item(
    v: &ZirBodyView<'_>,
    scope: Option<ScopeId>,
    name: u64,
) -> Result<Option<RowIdx>, BadRow> {
    let mut at = scope;
    // A chain is at most as long as the scopes column: a cycle is a malformed record.
    for _ in 0..=v.scopes.len() {
        let Some(s) = at else { return Ok(None) };
        let scope = v.scope(s)?;
        for i in scope.items.start..scope.items.start + scope.items.len {
            let item = v.local_item(v.row(RowIdx(i))?)?;
            if let Some(n) = item.name {
                if v.name(n)? == name {
                    return Ok(Some(RowIdx(i)));
                }
            }
        }
        at = scope.parent;
    }
    Err(BadRow { column: "scopes", tag: u16::MAX })
}
