//! Publication boundary between verification and execution. Unchanged executable bodies
//! borrow both records. Compaction builds a new pair before replacing either original.

use blaze_own::{Alloc, Box, Vec};
use crate::zir::{Guarded, TypeckBody};
use crate::{BodyView, CheckError, Checked, ExprId, FnMode, Malformed, PTys, PatId, StmtId};

mod metadata;
mod nodes;

struct Remap<'a> {
    exprs: Vec<Option<ExprId>, Alloc<'a>>,
    pats: Vec<Option<PatId>, Alloc<'a>>,
    stmts: Vec<Option<StmtId>, Alloc<'a>>,
    units: Vec<ExprId, Alloc<'a>>,
}

/// The verifier reads original IDs, clauses, diagnostics and logical locals together.
#[derive(Clone, Copy)]
pub struct VerificationBody<'a> {
    pub body: BodyView<'a>,
    pub checked: &'a Checked<'a>,
}

struct Compact<'a> {
    body: Guarded<'a, TypeckBody>,
    checked: Checked<'a>,
    ids: Remap<'a>,
}

/// Evidence that both columns have crossed the execution boundary together.
pub struct CheckedExecBody<'a> {
    source: VerificationBody<'a>,
    compact: Option<Box<Compact<'a>, Alloc<'a>>>,
}

fn clean(body: &BodyView<'_>, checked: &Checked<'_>) -> bool {
    checked.diags.is_empty() && body.exprs.len() == checked.expr_ty.len()
        && body.pats.len() == checked.pat_ty.len() && body.pats.len() == checked.local_ty.len()
}

impl<'a> CheckedExecBody<'a> {
    /// Revalidate a previously published pair, including a cache hit, without allocating.
    pub fn from_published(body: &BodyView<'a>, checked: &'a Checked<'a>) -> Option<Self> {
        if body.fn_mode != FnMode::Exec || body.needs_erasure() || !clean(body, checked) {
            return None;
        }
        with alloc = checked.types.alloc() {
            project_exec(body, checked).expect("published pair requires no compaction")
        }
    }

    /// The pair supplied to this projection, with logical code intact on a fresh check.
    pub fn verification(&self) -> VerificationBody<'a> {
        self.source
    }

    pub fn body(&self) -> BodyView<'_> {
        let source = self.source.body;
        match &self.compact {
            Some(rows) => {
                let mut view = rows.body.view(source.types);
                view.blaze_edition = source.blaze_edition;
                view
            }
            None => source,
        }
    }

    pub fn checked(&self) -> &Checked<'_> {
        match &self.compact {
            Some(rows) => &rows.checked,
            None => self.source.checked,
        }
    }

    /// Translate an entry point supplied in the input body's numbering.
    pub fn expr(&self, old: ExprId) -> Option<ExprId> {
        match &self.compact {
            Some(rows) => rows.ids.exprs.get(old.ix()).copied().flatten(),
            None => self.source.body.exprs.get(old.ix()).map(|_| old),
        }
    }
}

fn compact<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    original: Option<&TypeckBody>,
) -> Result<Option<Compact<'a>>, CheckError>
using alloc: Alloc<'a> {
    if body.fn_mode != FnMode::Exec {
        return Ok(None);
    }
    if !clean(body, checked) {
        return Err(CheckError::Malformed(Malformed::ExecProjection { owner: body.owner }));
    }
    if !body.needs_erasure() {
        return Ok(None);
    }
    let (runtime, ids) = nodes::compact(body, original);
    let checked = metadata::compact(body, checked, &ids)?;
    Ok(Some(Compact { body: runtime, checked, ids }))
}

/// A non-executable owner has no projection. A failed check cannot publish a runtime body.
pub fn project_exec<'a>(
    body: &BodyView<'a>,
    checked: &'a Checked<'a>,
) -> Result<Option<CheckedExecBody<'a>>, CheckError> using alloc: Alloc<'a> {
    if body.fn_mode != FnMode::Exec {
        return Ok(None);
    }
    let rows = compact(body, checked, None)?;
    Ok(Some(CheckedExecBody {
        source: VerificationBody { body: *body, checked },
        compact: rows.map(|pair| Box::new_in(pair, alloc)),
    }))
}

/// Publish in storage that outlives the checking round. Call after verification consumers
/// have read the original pair. A false result excludes the owner from executable tables.
pub fn project_owned<'a>(
    body: &mut Guarded<'a, TypeckBody>,
    types: PTys<'_>,
    checked: &mut Checked<'a>,
    alloc: Alloc<'a>,
) -> Result<bool, CheckError> {
    let rows = with alloc = alloc { compact(&body.view(types), checked, Some(body)) };
    let rows = rows?;
    if let Some(pair) = rows {
        *body = pair.body;
        *checked = pair.checked;
    }
    Ok(body.fn_mode == FnMode::Exec)
}

/// Recreate the body side of a cached executable record with the same deterministic walk.
pub fn project_owned_body<'a>(body: &mut Guarded<'a, TypeckBody>, alloc: Alloc<'a>) -> bool {
    if body.fn_mode != FnMode::Exec {
        return false;
    }
    let view = body.view(PTys::EMPTY);
    if view.needs_erasure() {
        let (runtime, _) = with alloc = alloc { nodes::compact(&view, Some(body)) };
        *body = runtime;
    }
    true
}
