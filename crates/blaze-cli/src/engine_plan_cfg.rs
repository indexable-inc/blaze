//! Decode CLI outline records and memoize the driver's cfg decisions for one plan.

use blaze_drive::{Kind, Locate, Name};
use blaze_ids::ContentId;
use blaze_own::Alloc;

use crate::engine_tasks::Outlined;
use crate::guarded::Scratch;
pub(crate) use blaze_driver::plan_cfg::{Cut, FileCuts, cuts_of_view, hash_cfg_tokens, test_atom};

/// A planned outline cannot supply its cfg cuts.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CutError {
    pub(crate) file: Name,
    pub(crate) what: &'static str,
}

impl From<CutError> for crate::engine_check::EngineCheckError {
    fn from(error: CutError) -> Self {
        Self::OutlineCfg { file: error.file, what: error.what }
    }
}

/// A data file or failed outline has no parts to plan. A planned file must
/// supply both a verified items record and a recognized edition.
pub(crate) fn file_cuts<'g>(one: &Outlined<'_>, g: Alloc<'g>) -> Result<Option<FileCuts<'g>>, CutError> {
    let Ok(record) = &one.made else { return Ok(None) };
    let planned = record.parts.iter().any(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)) | (_, Locate::File { .. })));
    if !planned {
        return Ok(None);
    }
    let refused = |what| CutError { file: one.name, what };
    let view = crate::engine_tasks::outline_items(record).map_err(|why| match why {
        crate::engine_tasks::DataDigestError::Released(_) => refused("its outline payload was already released"),
        crate::engine_tasks::DataDigestError::Outline { .. } => refused("its outline payload is not a valid FileItems record"),
    })?;
    let edition = crate::work::FileEdition::from_byte(one.edition).ok_or_else(|| refused("unknown outline edition"))?;
    Ok(Some(cuts_of_view(&view, edition.syntax, g)))
}

/// The cut of the body `part` of the outline whose cuts are `cuts` ([`file_cuts`]):
/// [`Cut::HOLDS`] for a file with none.
pub(crate) fn part_cut(cuts: Option<&FileCuts<'_>>, part: &blaze_drive::record::Part) -> Cut {
    cuts.map_or(Cut::HOLDS, |cuts| cuts.of(part.place))
}

/// The cumulative cfg-attribute digest of the body `part` of the outline whose cuts are `cuts`
/// ([`file_cuts`]): `None` when neither the file, any enclosing ancestor, nor the entry has a
/// `#[cfg]` / `#[cfg_attr]`.
pub(crate) fn part_cfg(cuts: Option<&FileCuts<'_>>, part: &blaze_drive::record::Part) -> Option<ContentId> {
    cuts.and_then(|cuts| cuts.cfg_of(part.place))
}

/// Each outline's cuts ([`file_cuts`]), computed lazily by index on first ask: made once for a
/// walk of many module trees over one slice (engine_body_plan.rs `Reach::walk`, engine_bodies.rs
/// `groups`), so no unvisited file's outline payload is read or lexed (rule 77).
pub(crate) struct PlanCuts<'o, 'h, 'g> {
    outlined: &'o [Outlined<'h>],
    files: Scratch<'g, core::cell::OnceCell<Result<Option<FileCuts<'g>>, CutError>>>,
    alloc: Alloc<'g>,
}

impl<'o, 'h, 'g> PlanCuts<'o, 'h, 'g> {
    /// A lazy cut table over `outlined`, in `g`: allocates only empty slots until a file is asked.
    pub(crate) fn of(outlined: &'o [Outlined<'h>], g: Alloc<'g>) -> PlanCuts<'o, 'h, 'g> {
        let files = with alloc = g {
            let mut files = Scratch::with_capacity(outlined.len());
            files.extend_from_iter((0..outlined.len()).map(|_| core::cell::OnceCell::new()));
            files
        };
        PlanCuts { outlined, files, alloc: g }
    }

    /// The cuts of the outline at `at` in the slice they were made from; `None` for one with
    /// none ([`file_cuts`]).
    pub(crate) fn file(&self, at: usize) -> Result<Option<&FileCuts<'g>>, CutError> {
        let Some(slot) = self.files.get(at) else { return Ok(None) };
        let Some(one) = self.outlined.get(at) else { return Ok(None) };
        match slot.get_or_init(|| file_cuts(one, self.alloc)) {
            Ok(cuts) => Ok(cuts.as_ref()),
            Err(error) => Err(*error),
        }
    }
}
