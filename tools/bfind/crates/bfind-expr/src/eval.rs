//! Sans-IO boolean AST evaluator (`eval_bool_expr`) and bounded DNF/positive-term/trigram
//! extractor (`extract_positive_terms`) for SIMD & trigram index prefilters.

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};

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

/// Evaluates `expr` as a short-circuiting boolean formula over any caller-supplied leaf predicate.
pub fn eval_bool_expr<'q, 'a>(
    expr: &'q QueryExpr<'a>,
    predicate: impl Fn(&LeafPred<'q, 'a>) -> bool,
) -> bool {
    eval_inner(expr, None, &predicate)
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
        QueryExpr::Phrase { words, raw_lower, max_slop, boost } => predicate(&LeafPred::Phrase {
            field: active_field,
            words: words.as_slice(),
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
#[derive(Clone, Debug, PartialEq)]
pub struct PositiveTerms<'a> {
    /// Positive literals (from positive-polarity `Term`s and `Phrase` words), deduplicated in deterministic order.
    pub literals: OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>>,
    /// Sorted, deduplicated 3-byte ASCII lowercase trigrams from exact (`fuzzy_max_dist == 0`) positive literals.
    pub trigrams: OwnVec<[u8; 3], SharedAlloc<'a>>,
    /// Bounded DNF expansion (`None` if clause count or allocation capacity is exceeded):
    /// each clause is a sorted deduplicated list of indices into `literals` forming one positive conjunction.
    pub dnf_clauses: Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>>,
}

/// Extracts all positive-polarity literals, exact 3-byte trigrams, and bounded DNF clauses from `expr`.
///
/// Respects De Morgan polarity through arbitrarily nested `Not`, `And`, `Or`, and `Field` nodes:
/// - `!install` excludes `install` from positive literals and trigrams.
/// - `!(!insta)` restores positive polarity for `insta`.
/// - `!(a OR b)` becomes `!a AND !b` (both negative).
/// - `!(a AND !b)` becomes `!a OR b` (`b` is positive, non-required!).
pub fn extract_positive_terms<'a>(
    expr: &QueryExpr<'_>,
    alloc: SharedAlloc<'a>,
) -> PositiveTerms<'a> {
    let mut literals: OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut trigram_set: Set<[u8; 3], FixedState, SharedAlloc<'a>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });

    let dnf_clauses = collect_positive(
        expr,
        None,
        false,
        true,
        alloc,
        &mut literals,
        &mut trigram_set,
    );

    let mut trigrams = OwnVec::new_in(alloc);
    for tri in trigram_set.iter() {
        // A partial list is not a valid prefilter. Disable it as a whole
        // on exhaustion and retain the independently computed literals.
        if trigrams.try_push(*tri).is_err() {
            trigrams.clear();
            break;
        }
    }
    trigrams.sort_unstable();

    PositiveTerms { literals, trigrams, dnf_clauses }
}

/// Recursively collects positive literals/trigrams and builds bounded DNF clauses (`None` if overflowed).
fn collect_positive<'a>(
    expr: &QueryExpr<'_>,
    active_field: Option<FieldKind>,
    negated: bool,
    on_required_spine: bool,
    alloc: SharedAlloc<'a>,
    literals: &mut OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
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
            let Ok(copy) = lower.try_clone_in(alloc) else { return None };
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
                add_trigrams(lower.as_bytes(), trigram_set);
            }
            single_literal_dnf(lit_idx, alloc)
        }
        QueryExpr::Phrase { words, raw_lower, boost, .. } => {
            if negated {
                return trivial_true_dnf(alloc);
            }
            let mut clause = Some(OwnVec::new_in(alloc));
            for w in words.iter() {
                let Ok(lower) = w.try_clone_in(alloc) else { return None };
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
                // Only the DNF depends on successful clause construction.
                clause = clause.and_then(|mut indices| {
                    push_unique_sorted(&mut indices, lit_idx)?;
                    Some(indices)
                });
                add_trigrams(bytes, trigram_set);
            }
            add_trigrams(raw_lower.as_bytes(), trigram_set);
            let mut dnf = OwnVec::new_in(alloc);
            if dnf.try_push(clause?).is_err() {
                return None;
            }
            Some(dnf)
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
    literals: &mut OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
    let mut acc: Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> =
        trivial_true_dnf(alloc);

    for item in items {
        let child_dnf = collect_positive(
            item,
            active_field,
            negated,
            on_required_spine,
            alloc,
            literals,
            trigram_set,
        );
        acc = match (acc, child_dnf) {
            (Some(lhs), Some(rhs)) => cross_conjunction(&lhs, &rhs, alloc),
            (None, _) | (Some(_), None) => None,
        };
    }

    acc
}

fn collect_disjunction<'a>(
    items: &[QueryExpr<'_>],
    active_field: Option<FieldKind>,
    negated: bool,
    alloc: SharedAlloc<'a>,
    literals: &mut OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>>,
    trigram_set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
    let mut acc: Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> =
        Some(OwnVec::new_in(alloc));

    for item in items {
        let child_dnf = collect_positive(
            item,
            active_field,
            negated,
            false,
            alloc,
            literals,
            trigram_set,
        );
        acc = match (acc, child_dnf) {
            (Some(lhs), Some(rhs)) => {
                if lhs.len().saturating_add(rhs.len()) > MAX_DNF_CLAUSES {
                    None
                } else {
                    rhs.into_iter().try_fold(lhs, |mut clauses, clause| {
                        if clauses.try_push(clause).is_err() {
                            return None;
                        }
                        Some(clauses)
                    })
                }
            }
            (None, _) | (Some(_), None) => None,
        };
    }

    acc
}

fn trivial_true_dnf<'a>(
    alloc: SharedAlloc<'a>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
    let mut dnf = OwnVec::new_in(alloc);
    if dnf.try_push(OwnVec::new_in(alloc)).is_err() {
        return None;
    }
    Some(dnf)
}

fn single_literal_dnf<'a>(
    lit_idx: usize,
    alloc: SharedAlloc<'a>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
    let mut clause = OwnVec::new_in(alloc);
    if clause.try_push(lit_idx).is_err() {
        return None;
    }
    let mut dnf = OwnVec::new_in(alloc);
    if dnf.try_push(clause).is_err() {
        return None;
    }
    Some(dnf)
}

fn cross_conjunction<'a>(
    lhs: &[OwnVec<usize, SharedAlloc<'a>>],
    rhs: &[OwnVec<usize, SharedAlloc<'a>>],
    alloc: SharedAlloc<'a>,
) -> Option<OwnVec<OwnVec<usize, SharedAlloc<'a>>, SharedAlloc<'a>>> {
    let product = lhs.len().checked_mul(rhs.len())?;
    if product > MAX_DNF_CLAUSES {
        return None;
    }
    let mut out = OwnVec::new_in(alloc);
    for lc in lhs {
        for rc in rhs {
            let mut merged = OwnVec::new_in(alloc);
            for &id in lc.iter() {
                push_unique_sorted(&mut merged, id)?;
            }
            for &id in rc.iter() {
                push_unique_sorted(&mut merged, id)?;
            }
            if out.try_push(merged).is_err() {
                return None;
            }
        }
    }
    Some(out)
}

fn intern_literal<'a>(
    literals: &mut OwnVec<PositiveLiteral<'a>, SharedAlloc<'a>>,
    candidate: PositiveLiteral<'a>,
) -> Option<usize> {
    if let Some((idx, existing)) = literals.iter_mut().enumerate().find(|(_, item)| {
        item.field == candidate.field
            && item.lower.as_str() == candidate.lower.as_str()
            && item.fuzzy_max_dist == candidate.fuzzy_max_dist
    }) {
        existing.required |= candidate.required;
        if candidate.boost > existing.boost {
            existing.boost = candidate.boost;
        }
        return Some(idx);
    }
    let idx = literals.len();
    if literals.try_push(candidate).is_err() {
        return None;
    }
    Some(idx)
}

fn push_unique_sorted<'a>(vec: &mut OwnVec<usize, SharedAlloc<'a>>, val: usize) -> Option<()> {
    if let Err(pos) = vec.binary_search(&val) {
        // binary_search returns an insertion position in 0..=len.
        if vec.try_insert_slice_shift(pos, &[val]).is_err() {
            return None;
        }
    }
    Some(())
}

fn add_trigrams<'a>(
    bytes: &[u8],
    set: &mut Set<[u8; 3], FixedState, SharedAlloc<'a>>,
) {
    for window in bytes.windows(3) {
        if let Ok(tri) = <[u8; 3]>::try_from(window) {
            set.insert(tri);
        }
    }
}
