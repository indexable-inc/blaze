//! Apply CLI finding policy and adapt typed store and CAS keys to the BRF2 wire format.

use core::alloc::Allocator;

use blaze_driver::body_facts::{self, BodyFactsRecord};
pub(crate) use blaze_driver::body_facts::{BodyFactsError, Class};
use blaze_own::Vec;

/// A body's run facts as [`read`] gives them: the class, covered items' keys, typed record key,
/// Stage A `BZAIR01` body IR CAS key, and content-addressed `BSD1` semantic-deps key in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct BodyFacts<'a> {
    pub(crate) class: Class,
    /// The checker keys of the items the task covers (16 big-endian bytes each, the form
    /// `work::body_payload` holds), sorted, one each.
    pub(crate) covers: &'a [[u8; 16]],
    /// The store key of the body's typed record (engine_body_record.rs `typed_key`): `None`
    /// when its check kept none (findings, stalled goals, not checked whole).
    pub(crate) typed: Option<blaze_drive::Key>,
    /// The CAS key of the body's Stage A `BZAIR01` record: `None` when no
    /// Stage A IR record was persisted for this body.
    pub(crate) body_ir: Option<blaze_cas::Key>,
    /// The content-addressed CAS key of this checked body's `BSD1` semantic dependency-prefix
    /// record (Form 5, Rule 21): `None` when the body was not checked whole.
    pub(crate) semantic_deps: Option<blaze_drive::Key>,
}

impl<'a> BodyFacts<'a> {
    #[cfg(test)]
    pub(crate) const fn new(
        class: Class,
        covers: &'a [[u8; 16]],
        typed: Option<blaze_drive::Key>,
        body_ir: Option<blaze_cas::Key>,
        semantic_deps: Option<blaze_drive::Key>,
    ) -> BodyFacts<'a> {
        BodyFacts { class, covers, typed, body_ir, semantic_deps }
    }

    /// The covered checker keys as the old request's payload gives them (`BodyPayload::covered`).
    pub(crate) fn covered(&self) -> impl ExactSizeIterator<Item = blaze_typeck::ItemKey> + '_ {
        body_facts::covered(self.covers)
    }
}

/// Why the Bodies put could not make a task's facts: each names the body in the caller's error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MakeError {
    /// The task was entered and the Bodies stage holds no result for it.
    NotRan,
    /// The merged answer holds no row for it.
    NoRow,
    /// Its bytes cannot be written.
    Bytes(BodyFactsError),
}

impl core::fmt::Display for MakeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MakeError::NotRan => f.write_str("the task was entered and the Bodies stage has no result for it, so no run facts can be made (engine_bodies.rs `write_facts`)"),
            MakeError::NoRow => f.write_str("the task was entered and the merged answer has no row for it (engine_check.rs, the Bodies put)"),
            MakeError::Bytes(error) => write!(f, "{error}"),
        }
    }
}

/// Whether a finding of `rule` says the body's types were not checked whole: its types were not
/// checked to the end, or it was not run. Such a body is `Untyped` whatever else it has.
pub(crate) fn is_untyped(rule: u16) -> bool {
    rule == crate::body_types::TYPES_NOT_CHECKED || rule == crate::work::NOT_RUN
}

/// The class the rules of a task's findings give: a rule of the not-typed kind ([`is_untyped`])
/// gives `Untyped`, at the first such; else the rules `crate::every_rule` calls errors are
/// counted, and the first is kept (`Errors`); else `BORROWS_NOT_CHECKED` (types whole, no error,
/// the borrow check refused or not run) gives `Typed`; none is `Clean`. Whether a `Typed` body
/// runs is the reader's (borrows are notes until `BORROWS_ARE_ERRORS`), never this record's.
pub(crate) fn class_of(rules: impl IntoIterator<Item = u16>) -> Class {
    body_facts::class_of(rules, is_untyped, crate::body_types::BORROWS_NOT_CHECKED, crate::every_rule)
}

/// The facts record's payload for (`class`, `covers`, `typed`) onto `into` with `body_ir: None`
/// and `semantic_deps: None`: `covers` sorted, one each (checked here: a refusal writes nothing).
pub(crate) fn write<A: Allocator>(
    class: Class,
    covers: &[[u8; 16]],
    typed: Option<blaze_drive::Key>,
    into: &mut Vec<u8, A>,
) -> Result<(), BodyFactsError> {
    write_with_body_ir(class, covers, typed, None, None, into)
}

/// The Form 5 facts record's payload for (`class`, `covers`, `typed`, `body_ir`, `semantic_deps`)
/// onto `into`: `covers` sorted, one each (checked here: a refusal writes nothing). The bytes are
/// a function of the five inputs alone (rule 25).
pub(crate) fn write_with_body_ir<A: Allocator>(
    class: Class,
    covers: &[[u8; 16]],
    typed: Option<blaze_drive::Key>,
    body_ir: Option<blaze_cas::Key>,
    semantic_deps: Option<blaze_drive::Key>,
    into: &mut Vec<u8, A>,
) -> Result<(), BodyFactsError> {
    let record = BodyFactsRecord {
        class,
        covers,
        typed: typed.map(|key| key.0),
        body_ir: body_ir.map(|key| key.0),
        semantic_deps: semantic_deps.map(|key| key.0),
    };
    body_facts::write(record, into)
}

/// `bytes` as a body's run facts, every length and order checked here, once (rule 74), the keys
/// read in place.
pub(crate) fn read(bytes: &[u8]) -> Result<BodyFacts<'_>, BodyFactsError> {
    let record = body_facts::read(bytes)?;
    Ok(BodyFacts {
        class: record.class,
        covers: record.covers,
        typed: record.typed.map(blaze_drive::Key),
        body_ir: record.body_ir.map(blaze_cas::Key),
        semantic_deps: record.semantic_deps.map(blaze_drive::Key),
    })
}
