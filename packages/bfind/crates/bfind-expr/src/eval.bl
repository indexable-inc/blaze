//! Sans-IO boolean AST evaluator (`eval_bool_expr`) and bounded DNF/positive-term/trigram
//! extractor (`extract_positive_terms`) for SIMD & trigram index prefilters.

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};

use crate::{GuardedVec, ParseError};

use crate::ast::{FieldKind, FileKind, QueryExpr, pick_rarest_byte_index};
use crate::range::RangeFilter;

/// Maximum DNF conjunction clauses expanded by [`extract_positive_terms`] (rule 18: bounded progress).
pub const MAX_DNF_CLAUSES: usize = 64;

/// A single evaluated leaf predicate handed to the caller's callback in [`eval_bool_expr`].
///
/// Any enclosing [`QueryExpr::Field`] scope (e.g. `fn:(walk OR scan)`) is propagated into
/// the `field` slot of its leaf predicates automatically.
#[derive(Debug)]
pub enum LeafPred<'q, 'a> {
    Term {
        field: Option<FieldKind>,
        raw: &'q str,
        lower: &'q str,
        anchor_idx: usize,
        anchor_lo: u8,
        anchor_hi: u8,
        fuzzy_max_dist: u8,
        boost: f32,
    },
    Phrase {
        field: Option<FieldKind>,
        words: &'q [OwnString<SharedAlloc<'a>>],
        raw: &'q str,
        raw_lower: &'q str,
        max_slop: u16,
        boost: f32,
    },
    Regex {
        field: Option<FieldKind>,
        pattern: &'q str,
        case_insensitive: bool,
    },
    Range(RangeFilter),
    SimilarTo {
        path: &'q str,
    },
}

impl<'q, 'a> LeafPred<'q, 'a> {
    /// Returns the active [`FieldKind`] scope for this leaf, if any.
    #[inline]
    pub const fn field(&self) -> Option<FieldKind> {
        match *self {
            Self::Term { field, .. } | Self::Phrase { field, .. } | Self::Regex { field, .. } => field,
            Self::Range(_) | Self::SimilarTo { .. } => None,
        }
    }

    /// If this leaf is a `kind:<k>` term, returns its parsed [`FileKind`].
    #[inline]
    pub fn as_file_kind(&self) -> Option<FileKind> {
        match *self {
            Self::Term { field: Some(FieldKind::Kind), lower, .. } => FileKind::parse(lower),
            Self::Term { .. } | Self::Phrase { .. } | Self::Regex { .. }
            | Self::Range(_) | Self::SimilarTo { .. } => None,
        }
    }
}

/// Immutable tree for callers that repeatedly evaluate one query.
#[derive(Debug)]
pub struct ValidatedExpr<'a>(QueryExpr<'a>);

impl<'a> ValidatedExpr<'a> {
    pub fn new(expr: QueryExpr<'a>) -> Result<Self, ParseError> {
        expr.validate()?;
        Ok(Self(expr))
    }

    pub fn eval_bool_expr<'q>(&'q self, predicate: impl Fn(&LeafPred<'q, 'a>) -> bool) -> bool {
        eval_inner(&self.0, None, &predicate)
    }
}

impl<'a> core::ops::Deref for ValidatedExpr<'a> {
    type Target = QueryExpr<'a>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Evaluates `expr` as a short-circuiting boolean formula over any caller-supplied leaf predicate.
pub fn eval_bool_expr<'q, 'a>(
    expr: &'q QueryExpr<'a>,
    predicate: impl Fn(&LeafPred<'q, 'a>) -> bool,
) -> Result<bool, ParseError> {
    expr.validate()?;
    Ok(eval_inner(expr, None, &predicate))
}

fn eval_inner<'q, 'a, F>(
    expr: &'q QueryExpr<'a>,
    active_field: Option<FieldKind>,
    predicate: &F,
) -> bool
where
    F: Fn(&LeafPred<'q, 'a>) -> bool,
{
    match expr {
        QueryExpr::And(items) => items.iter().all(|item| eval_inner(item, active_field, predicate)),
        QueryExpr::Or(items) => items.iter().any(|item| eval_inner(item, active_field, predicate)),
        QueryExpr::Not(inner) => !eval_inner(inner, active_field, predicate),
        QueryExpr::Field { field, inner } => eval_inner(inner, Some(*field), predicate),
        QueryExpr::Term {
            raw,
            lower,
            anchor_idx,
            anchor_lo,
            anchor_hi,
            fuzzy_max_dist,
            boost,
        } => predicate(&LeafPred::Term {
            field: active_field,
            raw: raw.as_str(),
            lower: lower.as_str(),
            anchor_idx: *anchor_idx,
            anchor_lo: *anchor_lo,
            anchor_hi: *anchor_hi,
            fuzzy_max_dist: *fuzzy_max_dist,
            boost: *boost,
        }),
        QueryExpr::Phrase { words, raw, raw_lower, max_slop, boost } => predicate(&LeafPred::Phrase {
            field: active_field,
            words: words.as_slice(),
            raw: raw.as_str(),
            raw_lower: raw_lower.as_str(),
            max_slop: *max_slop,
            boost: *boost,
        }),
        QueryExpr::Regex { pattern, case_insensitive } => predicate(&LeafPred::Regex {
            field: active_field,
            pattern: pattern.as_str(),
            case_insensitive: *case_insensitive,
        }),
        QueryExpr::Range(filter) => predicate(&LeafPred::Range(*filter)),
        QueryExpr::SimilarTo { path } => predicate(&LeafPred::SimilarTo { path: path.as_str() }),
    }
}

/// A positive literal extracted from an arbitrary nested [`QueryExpr`] for SIMD/index prefiltering.
#[derive(Clone, Debug, PartialEq)]
pub struct PositiveLiteral<'a> {
    pub field: Option<FieldKind>,
    pub lower: OwnString<SharedAlloc<'a>>,
    pub anchor_idx: usize,
    pub anchor_lo: u8,
    pub anchor_hi: u8,
    pub fuzzy_max_dist: u8,
    pub boost: f32,
    /// True if every satisfying assignment must match this literal (lies on the unconditional AND spine).
    pub required: bool,
}

impl PositiveLiteral<'_> {
    /// Fast SIMD `memchr2` scan for this literal's rarest anchor byte (case-insensitive) inside `haystack`.
    #[inline]
    pub fn find_anchor_in(&self, haystack: &[u8]) -> Option<usize> {
        if self.lower.is_empty() {
            return Some(0);
        }
        blaze_memchr::memchr2(self.anchor_lo, self.anchor_hi, haystack)
    }
}

/// Positive literals, sorted unique 3-byte trigrams, and bounded DNF clauses extracted from a [`QueryExpr`].
#[derive(Debug, PartialEq)]
pub struct PositiveTerms<'a> {
    /// Positive literals (from positive-polarity `Term`s and `Phrase` words), deduplicated in deterministic order.
    pub literals: GuardedVec<'a, PositiveLiteral<'a>>,
    /// Sorted, deduplicated 3-byte ASCII lowercase trigrams from exact (`fuzzy_max_dist == 0`) positive literals.
    pub trigrams: GuardedVec<'a, [u8; 3]>,
    /// Bounded DNF expansion. Excessive clause counts fail before extraction.
    /// Each clause is a sorted deduplicated list of indices into `literals` forming one positive conjunction.
    pub dnf_clauses: GuardedVec<'a, GuardedVec<'a, usize>>,
}

/// Extracts all positive-polarity literals, exact 3-byte trigrams, and bounded DNF clauses from `expr`.
///
/// Respects De Morgan polarity through nested `Not`, `And`, `Or`, and `Field` nodes:
/// - `!install` excludes `install` from positive literals and trigrams.
/// - `!(!insta)` restores positive polarity for `insta`.
/// - `!(a OR b)` becomes `!a AND !b` (both negative).
/// - `!(a AND !b)` becomes `!a OR b` (`b` is positive, non-required!).
pub fn extract_positive_terms<'a>(
    expr: &QueryExpr<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<PositiveTerms<'a>, ParseError> {
    expr.validate()?;
    extract_inner(expr, alloc).map_err(|source| ParseError::AllocationFailed { offset: 0, source })
}

fn extract_inner<'a>(
    expr: &QueryExpr<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<PositiveTerms<'a>, AllocFailure> {
    let mut literals: GuardedVec<'a, PositiveLiteral<'a>> = GuardedVec::new_in(alloc);
    let mut trigram_set: Set<[u8; 3], FixedState, SharedAlloc<'a>> =
        Set::try_new(SetOpts { hasher: FixedState, alloc, capacity: None })?;

    let dnf_clauses = collect_positive(
        expr,
        None,
        false,
        true,
        alloc,
        &mut literals,
        &mut trigram_set,
    )?;

    let mut trigrams = GuardedVec::try_with_capacity_in(trigram_set.len(), alloc)?;
    for tri in trigram_set.iter() {
        trigrams.try_push(*tri).map_err(|err| err.why)?;
    }
    trigrams.sort_unstable();

    Ok(PositiveTerms { literals, trigrams, dnf_clauses })
}

type Dnf<'a> = GuardedVec<'a, GuardedVec<'a, usize>>;

/// Recursively collects positive literals/trigrams after checking the full expansion.
fn collect_positive<'a>(
    expr: &QueryExpr<'_>,
    active_field: Option<FieldKind>,
    negated: bool,
    on_required_spine: bool,
    alloc: SharedAlloc<'a>,
    literals: &mut GuardedVec<'a, PositiveLiteral<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Result<Dnf<'a>, AllocFailure> {
    match expr {
        QueryExpr::Not(inner) => collect_positive(
            inner,
            active_field,
            !negated,
            on_required_spine,
            alloc,
            literals,
            trigram_set,
        ),
        QueryExpr::Field { field, inner } => collect_positive(
            inner,
            Some(*field),
            negated,
            on_required_spine,
            alloc,
            literals,
            trigram_set,
        ),
        // By De Morgan's law:
        //   positive AND  / negative OR  -> conjunction
        //   positive OR   / negative AND -> disjunction
        QueryExpr::And(items) | QueryExpr::Or(items) => {
            if matches!(expr, QueryExpr::And(_)) != negated {
                collect_conjunction(
                    items.as_slice(),
                    active_field,
                    negated,
                    on_required_spine,
                    alloc,
                    literals,
                    trigram_set,
                )
            } else {
                collect_disjunction(items.as_slice(), active_field, negated, alloc, literals, trigram_set)
            }
        }
        QueryExpr::Term { lower, anchor_idx, anchor_lo, anchor_hi, fuzzy_max_dist, boost, .. } => {
            if negated {
                return trivial_true_dnf(alloc);
            }
            let copy = lower.try_clone_in(alloc)?;
            let lit_idx = intern_literal(
                literals,
                PositiveLiteral {
                    field: active_field,
                    lower: copy,
                    anchor_idx: *anchor_idx,
                    anchor_lo: *anchor_lo,
                    anchor_hi: *anchor_hi,
                    fuzzy_max_dist: *fuzzy_max_dist,
                    boost: *boost,
                    required: on_required_spine,
                },
            )?;
            if *fuzzy_max_dist == 0 {
                add_trigrams(lower.as_bytes(), trigram_set)?;
            }
            single_literal_dnf(lit_idx, alloc)
        }
        QueryExpr::Phrase { words, raw_lower, boost, .. } => {
            if negated {
                return trivial_true_dnf(alloc);
            }
            let mut clause = GuardedVec::new_in(alloc);
            for w in words.iter() {
                let lower = w.try_clone_in(alloc)?;
                let bytes = w.as_bytes();
                let anchor_idx = pick_rarest_byte_index(bytes);
                let anchor_lo = bytes.get(anchor_idx).copied().unwrap_or(0);
                let anchor_hi = anchor_lo.to_ascii_uppercase();
                let lit_idx = intern_literal(
                    literals,
                    PositiveLiteral {
                        field: active_field,
                        lower,
                        anchor_idx,
                        anchor_lo,
                        anchor_hi,
                        fuzzy_max_dist: 0,
                        boost: *boost,
                        required: on_required_spine,
                    },
                )?;
                push_unique_sorted(&mut clause, lit_idx)?;
                add_trigrams(bytes, trigram_set)?;
            }
            add_trigrams(raw_lower.as_bytes(), trigram_set)?;
            let mut dnf = GuardedVec::new_in(alloc);
            dnf.try_push(clause).map_err(|err| err.why)?;
            Ok(dnf)
        }
        QueryExpr::Regex { .. } | QueryExpr::Range(_) | QueryExpr::SimilarTo { .. } => {
            trivial_true_dnf(alloc)
        }
    }
}

fn collect_conjunction<'a>(
    items: &[QueryExpr<'_>],
    active_field: Option<FieldKind>,
    negated: bool,
    on_required_spine: bool,
    alloc: SharedAlloc<'a>,
    literals: &mut GuardedVec<'a, PositiveLiteral<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Result<Dnf<'a>, AllocFailure> {
    let mut acc = trivial_true_dnf(alloc)?;

    for item in items {
        let child_dnf = collect_positive(
            item,
            active_field,
            negated,
            on_required_spine,
            alloc,
            literals,
            trigram_set,
        )?;
        // Extend each existing clause in place for a flat AND instead of
        // repeatedly copying the entire growing prefix into fresh storage.
        if let [clause] = child_dnf.as_slice() {
            for existing in acc.iter_mut() {
                for &id in clause.iter() {
                    push_unique_sorted(existing, id)?;
                }
            }
        } else {
            acc = cross_conjunction(&acc, &child_dnf, alloc)?;
        }
    }

    Ok(acc)
}

fn collect_disjunction<'a>(
    items: &[QueryExpr<'_>],
    active_field: Option<FieldKind>,
    negated: bool,
    alloc: SharedAlloc<'a>,
    literals: &mut GuardedVec<'a, PositiveLiteral<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Result<Dnf<'a>, AllocFailure> {
    let mut acc = GuardedVec::new_in(alloc);

    for item in items {
        let child_dnf = collect_positive(
            item,
            active_field,
            negated,
            false,
            alloc,
            literals,
            trigram_set,
        )?;
        for clause in child_dnf {
            acc.try_push(clause).map_err(|err| err.why)?;
        }
    }

    Ok(acc)
}

fn trivial_true_dnf<'a>(
    alloc: SharedAlloc<'a>,
) -> Result<Dnf<'a>, AllocFailure> {
    let mut dnf = GuardedVec::new_in(alloc);
    dnf.try_push(GuardedVec::new_in(alloc)).map_err(|err| err.why)?;
    Ok(dnf)
}

fn single_literal_dnf<'a>(
    lit_idx: usize,
    alloc: SharedAlloc<'a>,
) -> Result<Dnf<'a>, AllocFailure> {
    let mut clause = GuardedVec::new_in(alloc);
    clause.try_push(lit_idx).map_err(|err| err.why)?;
    let mut dnf = GuardedVec::new_in(alloc);
    dnf.try_push(clause).map_err(|err| err.why)?;
    Ok(dnf)
}

fn cross_conjunction<'a>(
    lhs: &[GuardedVec<'a, usize>],
    rhs: &[GuardedVec<'a, usize>],
    alloc: SharedAlloc<'a>,
) -> Result<Dnf<'a>, AllocFailure> {
    let mut out = GuardedVec::new_in(alloc);
    for lc in lhs {
        for rc in rhs {
            let mut merged = GuardedVec::new_in(alloc);
            for &id in lc.iter() {
                push_unique_sorted(&mut merged, id)?;
            }
            for &id in rc.iter() {
                push_unique_sorted(&mut merged, id)?;
            }
            out.try_push(merged).map_err(|err| err.why)?;
        }
    }
    Ok(out)
}

fn intern_literal<'a>(
    literals: &mut GuardedVec<'a, PositiveLiteral<'a>>,
    candidate: PositiveLiteral<'a>,
) -> Result<usize, AllocFailure> {
    if let Some((idx, existing)) = literals.iter_mut().enumerate().find(|(_, item)| {
        item.field == candidate.field
            && item.lower.as_str() == candidate.lower.as_str()
            && item.fuzzy_max_dist == candidate.fuzzy_max_dist
    }) {
        existing.required |= candidate.required;
        if candidate.boost > existing.boost {
            existing.boost = candidate.boost;
        }
        return Ok(idx);
    }
    let idx = literals.len();
    literals.try_push(candidate).map_err(|err| err.why)?;
    Ok(idx)
}

fn push_unique_sorted<'a>(vec: &mut GuardedVec<'a, usize>, val: usize) -> Result<(), AllocFailure> {
    if let Err(pos) = vec.binary_search(&val) {
        // binary_search returns an insertion position in 0..=len.
        vec.try_push(val).map_err(|err| err.why)?;
        if let Some(tail) = vec.get_mut(pos..) {
            tail.rotate_right(1);
        }
    }
    Ok(())
}

fn add_trigrams<'a>(
    bytes: &[u8],
    set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Result<(), AllocFailure> {
    for window in bytes.windows(3) {
        if let Ok(tri) = <[u8; 3]>::try_from(window) {
            set.try_get_or_insert_with(&tri, |key| *key)?;
        }
    }
    Ok(())
}
