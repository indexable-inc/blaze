//! Publication boundary between verification and execution. Unchanged executable bodies
//! borrow both records. Compaction builds a new pair before replacing either original.

use blaze_own::{Alloc, DropWith};
use blaze_own::cap::{Box, Vec};
use crate::zir::{Guarded, TypeckBody};
use crate::{BodyView, CheckError, Checked, ExprId, FnMode, Malformed, PTys, PatId, StmtId};

mod metadata;
mod nodes;

#[blaze::linear]
struct Remap {
    exprs: Vec<Option<ExprId>>,
    pats: Vec<Option<PatId>>,
    stmts: Vec<Option<StmtId>>,
    units: Vec<ExprId>,
}

impl DropWith<Alloc<'_>> for Remap {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.exprs.drop_with(alloc);
        self.pats.drop_with(alloc);
        self.stmts.drop_with(alloc);
        self.units.drop_with(alloc);
    }
}

impl Remap {
    fn expr(&self, id: ExprId) -> Result<Option<ExprId>, CheckError> {
        self.exprs.get(id.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(id)))
    }

    fn operation(&self, id: ExprId) -> Result<Option<ExprId>, CheckError> {
        Ok(self.expr(id)?.filter(|_| self.units.binary_search(&id).is_err()))
    }

    fn pat(&self, id: PatId) -> Result<Option<PatId>, CheckError> {
        self.pats.get(id.ix()).copied().ok_or(CheckError::Malformed(Malformed::Pat(id)))
    }

    fn stmt(&self, id: StmtId) -> Result<Option<StmtId>, CheckError> {
        self.stmts.get(id.ix()).copied().ok_or(CheckError::Malformed(Malformed::Stmt(id)))
    }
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
    ids: Guarded<'a, Remap>,
}

/// Evidence that both columns have crossed the execution boundary together.
pub struct CheckedExecBody<'a> {
    source: VerificationBody<'a>,
    compact: Option<Guarded<'a, Box<Compact<'a>>>>,
}

fn valid_source(body: &BodyView<'_>) -> bool {
    body.root.ix() < body.exprs.len()
        && (body.source_exprs.is_empty() || body.source_exprs.len() == body.exprs.len())
        && (body.source_pats.is_empty() || body.source_pats.len() == body.pats.len())
}

fn clean(body: &BodyView<'_>, checked: &Checked<'_>) -> bool {
    valid_source(body) && checked.diags.is_empty() && body.exprs.len() == checked.expr_ty.len()
        && body.pats.len() == checked.pat_ty.len() && body.pats.len() == checked.local_ty.len()
}

impl<'a> CheckedExecBody<'a> {
    /// Revalidate a previously published pair, including a cache hit, without allocating.
    pub fn from_published(body: &BodyView<'a>, checked: &'a Checked<'a>) -> Option<Self> {
        if body.fn_mode != FnMode::Exec || body.needs_erasure() || !clean(body, checked) {
            return None;
        }
        Some(Self { source: VerificationBody { body: *body, checked }, compact: None })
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
    let (runtime, ids) = nodes::compact(body, original)?;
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
        compact: match rows {
            Some(pair) => Some(Guarded::new(Box::try_new(pair).map_err(|r| crate::error::table_alloc(r.why))?, alloc)),
            None => None,
        },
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
    if !valid_source(&view) {
        return false;
    }
    if view.needs_erasure() {
        let projected = with alloc = alloc { nodes::compact(&view, Some(body)) };
        let Ok((runtime, _)) = projected else { return false };
        *body = runtime;
    }
    true
}
