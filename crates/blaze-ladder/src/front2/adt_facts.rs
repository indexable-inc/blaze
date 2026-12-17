//! THE HEAD FACTS OF ADTS THE BORROW CHECK TAKES, computed per strongly connected group (D190
//! point 2): the variance of every parameter (adt_variance.rs) and the outlives requirements,
//! declared and inferred (adt_outlives.rs, RFC 2093). An ADT's facts are a function of its own
//! head (its fields' types and region columns, its declared outlives bounds, its lang item)
//! and of the facts of the ADTs its fields name: a fixed point over each group of ADTs that
//! name each other, the groups solved in dependency order (Tarjan's order: every group after
//! the groups it names). The same table answers a fn's implied bounds (RFC 1214):
//! [`AdtFactsTable::implied`].
//!
//! THE KEY (rules 21, 65). Each ADT's input digest hashes what the computation reads of its
//! head: its key, lang item, parameter counts, each field's laid nodes and column, each
//! declared bound. A group's key hashes its members' input digests (in key order) and the
//! result digest of every ADT outside the group a member names. A member's result digest
//! hashes the group key, its key and its answers. An edit to an unrelated item moves no
//! digest; an edit to a field type of an ADT moves its input digest, so its group's key, so
//! every group naming it. The body reads each ADT the computation read through a `BorrowAdt`
//! row of detail [`ADT_FACTS_DETAIL`] answered by its input digest (borrows.rs
//! `gather_facts_planted`).
//!
//! The core is sans-IO: [`AdtFactsInput`] is filled by the driver (borrows.rs
//! `adt_facts_of`), then [`AdtFactsInput::solve`] makes the [`AdtFactsTable`].

use crate::guarded::OwnedVec;
use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_typeck as tc;
use tc::{ContentHash, StableHasher};
use tc::regions::{Arity, Region};

use crate::guarded::{Covariant, guard};

use super::adt_outlives::{Mode, OutlivesBuf, OutlivesRefusal, Required, Requirements, declared, requirements_of};
use super::adt_variance::{AdtLang, LaidError, LaidNode, Solving, VarianceOf, VarianceRefusal, constrain_field, lang_variances, lay_out};
use super::borrow_reads::hash_text;
use super::borrows_unmade::AdtUnmade;

/// The version of the facts' form and rules: in every domain below, so a change of either
/// moves every digest.
pub const ADT_FACTS_VERSION: u32 = 5;

/// The `detail` of a `BorrowAdt` read row that says an ADT's head was read by the group
/// computation (detail 0 is borrow_reads.rs `adt_read`'s).
pub const ADT_FACTS_DETAIL: u64 = 7;

/// The most ADTs one table is computed over (rule 18): more is a typed refusal of the rest.
pub const MOST_ADTS: usize = 1 << 14;

const INPUT_DOMAIN: &str = "blaze-ladder front2 adt facts input v3";
const GROUP_DOMAIN: &str = "blaze-ladder front2 adt facts group v3";
const RESULT_DOMAIN: &str = "blaze-ladder front2 adt facts result v3";

/// Why an ADT has no facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdtFactsRefusal {
    /// Its head was not made.
    Unmade(AdtUnmade),
    /// A field's region column, or its clauses' regions, were not read.
    Regions(tc::region_facts::RegionsUnread),
    /// A field's type could not be laid over its column.
    Laid(LaidError),
    /// A field's variance constraints could not be taken.
    Variance(VarianceRefusal),
    /// Its outlives requirements could not be taken.
    Outlives(OutlivesRefusal),
    /// Past [`MOST_ADTS`].
    TooMany,
}

/// One ADT as given to the computation.
#[derive(Clone, Copy, Debug)]
struct InRow {
    key: u128,
    lang: AdtLang,
    lifetimes: u32,
    generics: u32,
    declared: (usize, usize),
    /// Its fields in `fields`.
    fields: (usize, usize),
    input: StableHasher,
    /// Why it has no facts at all.
    refused: Option<AdtFactsRefusal>,
    /// Why it has no outlives requirements (a declared bound not read): its variances stand.
    orefused: Option<AdtFactsRefusal>,
}

/// One field: its laid nodes in `laid`, its column.
#[derive(Clone, Copy, Debug)]
struct FieldIn<'s> {
    laid: (usize, usize),
    col: &'s [Region],
}

/// One declared outlives bound of an ADT (`owner`), in the order given (`seq`).
#[derive(Clone, Copy, Debug)]
struct Decl<'s> {
    owner: u128,
    seq: usize,
    kind: DeclKind<'s>,
}

#[derive(Clone, Copy, Debug)]
enum DeclKind<'s> {
    /// `subject: region`, the subject laid in `laid` over `col`.
    Type { laid: (usize, usize), col: &'s [Region], region: Region },
    /// `'long: 'short`.
    Region { long: Region, short: Region },
}

/// What the computation is given, filled one ADT at a time: [`AdtFactsInput::adt`], then its
/// fields with [`AdtFactsInput::field`] (a lang ADT gets none) and its declared bounds with
/// [`AdtFactsInput::declared_type`] and [`AdtFactsInput::declared_region`]; or
/// [`AdtFactsInput::refused`].
pub struct AdtFactsInput<'s, 'a> {
    rows: Covariant<'a, Vec<InRow>>,
    declared: Covariant<'a, Vec<Solving>>,
    fields: Covariant<'a, Vec<FieldIn<'s>>>,
    decls: Covariant<'a, Vec<Decl<'s>>>,
    laid: Covariant<'a, Vec<LaidNode>>,
    alloc: Alloc<'a>,
}

impl<'s, 'a> AdtFactsInput<'s, 'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        AdtFactsInput {
            rows: Covariant::new(Vec::new(), alloc),
            declared: Covariant::new(Vec::new(), alloc),
            fields: Covariant::new(Vec::new(), alloc),
            decls: Covariant::new(Vec::new(), alloc),
            laid: Covariant::new(Vec::new(), alloc),
            alloc,
        }
    }

    /// Begins ADT `key`: `lifetimes` lifetime parameters, `generics` others, `lang`.
    pub fn adt(&mut self, key: u128, lang: AdtLang, lifetimes: u32, generics: u32) {
        let mut h = StableHasher::new(INPUT_DOMAIN);
        h.u32(ADT_FACTS_VERSION);
        h.u128(key);
        h.tag(match lang {
            AdtLang::Plain => 0,
            AdtLang::PhantomData => 1,
            AdtLang::UnsafeCell => 2,
        });
        h.u32(lifetimes);
        h.u32(generics);
        let at = self.fields.len();
        let refused = (self.rows.len() >= MOST_ADTS).then_some(AdtFactsRefusal::TooMany);
        h.tag(u8::from(refused.is_some()));
        with alloc = self.alloc {
            self.rows.push(InRow { key, lang, lifetimes, generics, declared: (0, 0), fields: (at, at), input: h, refused, orefused: None });
        }
    }

    /// ADT `key` has no facts, for `why`.
    pub fn refused(&mut self, key: u128, why: AdtFactsRefusal) {
        let mut h = StableHasher::new(INPUT_DOMAIN);
        h.u32(ADT_FACTS_VERSION);
        h.u128(key);
        h.tag(0xff);
        hash_refusal(&mut h, why);
        let at = self.fields.len();
        with alloc = self.alloc {
            self.rows.push(InRow { key, lang: AdtLang::Plain, lifetimes: 0, generics: 0, declared: (0, 0), fields: (at, at), input: h, refused: Some(why), orefused: None });
        }
    }

    /// Lays `ty` over `col` for the ADT begun last, its nodes and column hashed into its input
    /// digest alongside the target region (if a declared bound), even on refusal.
    fn lay<F: Arity + ?Sized>(&mut self, tys: tc::PTys<'_>, arity: &F, ty: tc::PTy, col: Result<&'s [Region], tc::region_facts::RegionsUnread>, target: Option<Region>) -> Option<Result<((usize, usize), &'s [Region]), AdtFactsRefusal>> {
        let row = self.rows.last_mut()?;
        let h = &mut row.input;
        match target {
            None => h.tag(0xfe),
            Some(region) => {
                h.tag(0xfd);
                hash_region(h, region);
            }
        }
        Some(match col {
            Err(u) => {
                h.tag(0);
                hash_failed_type(h, tys, ty, self.alloc);
                hash_unread(h, u);
                Err(AdtFactsRefusal::Regions(u))
            }
            Ok(c) => {
                h.tag(1);
                let lo = self.laid.len();
                let result = lay_hashed(h, tys, ty, arity, c, &mut self.laid, self.alloc);
                result.map(|()| ((lo, self.laid.len()), c)).map_err(AdtFactsRefusal::Laid)
            }
        })
    }

    /// Whether the ADT begun last is refused (`outlives`: or its requirements are).
    fn last_refused(&self, outlives: bool) -> bool {
        match self.rows.last() {
            None => true,
            Some(row) => row.refused.is_some() || (outlives && row.orefused.is_some()),
        }
    }

    /// The next field of the ADT begun last: its type `ty` and column `col` (or why the column
    /// was not read), laid by the one region counter's `arity`.
    pub fn field<F: Arity + ?Sized>(&mut self, tys: tc::PTys<'_>, arity: &F, ty: tc::PTy, col: Result<&'s [Region], tc::region_facts::RegionsUnread>) {
        if self.last_refused(false) {
            return;
        }
        let Some(laid) = self.lay(tys, arity, ty, col, None) else { return };
        let fields = &mut self.fields;
        let Some(row) = self.rows.last_mut() else { return };
        match laid {
            Ok((laid, col)) => {
                with alloc = self.alloc {
                    fields.push(FieldIn { laid, col });
                }
                row.fields.1 = fields.len();
            }
            Err(why) => row.refused = Some(why),
        }
    }

    /// A declared `subject: region` of the ADT begun last (its head's clause, `Outlives::Type`),
    /// the subject's type `ty` and column `col` as its clause column lays them. One that cannot
    /// be laid refuses the ADT's requirements, not its variances.
    pub fn declared_type<F: Arity + ?Sized>(&mut self, tys: tc::PTys<'_>, arity: &F, ty: tc::PTy, col: Result<&'s [Region], tc::region_facts::RegionsUnread>, region: Region) {
        if self.last_refused(true) {
            return;
        }
        let Some(laid) = self.lay(tys, arity, ty, col, Some(region)) else { return };
        let decls = &mut self.decls;
        let Some(row) = self.rows.last_mut() else { return };
        match laid {
            Ok((laid, col)) => {
                let seq = decls.len();
                with alloc = self.alloc {
                    decls.push(Decl { owner: row.key, seq, kind: DeclKind::Type { laid, col, region } });
                }
            }
            Err(why) => row.orefused = Some(why),
        }
    }

    /// The ADT begun last has no requirements, for `why` (a declared bound not read).
    pub fn outlives_refused(&mut self, why: AdtFactsRefusal) {
        let Some(row) = self.rows.last_mut() else { return };
        if row.orefused.is_none() {
            row.input.tag(0xfb);
            hash_refusal(&mut row.input, why);
            row.orefused = Some(why);
        }
    }

    /// A declared `'long: 'short` of the ADT begun last.
    pub fn declared_region(&mut self, long: Region, short: Region) {
        if self.last_refused(true) {
            return;
        }
        let Some(row) = self.rows.last_mut() else { return };
        row.input.tag(0xfc);
        hash_region(&mut row.input, long);
        hash_region(&mut row.input, short);
        let owner = row.key;
        let seq = self.decls.len();
        with alloc = self.alloc {
            self.decls.push(Decl { owner, seq, kind: DeclKind::Region { long, short } });
        }
    }

    /// Both declaration assertions and borrow checking read the same field columns.
    pub(super) fn head_fields(
        &mut self, key: tc::ItemKey, row: &super::heads::AdtRow, tys: tc::PTys<'_>,
        arity: &impl Arity, reader: &'s impl tc::region_facts::RegionFacts,
    ) -> &[LaidNode] {
        if !row.declared_variance.is_empty() && let Some(current) = self.rows.last_mut() {
            use blaze_zir::TypeParamVariance;
            let from = self.declared.len();
            current.input.tag(0xfa);
            with alloc = self.alloc {
                for declared in row.declared_variance.iter() {
                    let constraint = match declared {
                        TypeParamVariance::Inferred => Solving::Bi,
                        TypeParamVariance::Covariant => Solving::Co,
                        TypeParamVariance::Contravariant => Solving::Contra,
                        TypeParamVariance::Invariant => Solving::In,
                    };
                    current.input.tag(constraint.tag());
                    self.declared.push(constraint);
                }
            }
            current.declared = (from, self.declared.len());
        }
        let start = self.laid.len();
        for (vi, v) in row.variants.iter().enumerate() {
            let Some(fields) = row.fields.as_slice().get(v.fields.range()) else {
                if let Some(current) = self.rows.last_mut() {
                    let unread = tc::region_facts::RegionsUnread {
                        item: key, why: tc::region_facts::UnreadWhy::Refused { what: "ADT variant field range" },
                    };
                    current.refused = Some(AdtFactsRefusal::Regions(unread));
                    current.input.tag(0xf8);
                    hash_unread(&mut current.input, unread);
                }
                break;
            };
            for (j, f) in fields.iter().enumerate() {
                let (Ok(vi), Ok(j)) = (u32::try_from(vi), u32::try_from(j)) else {
                    if let Some(current) = self.rows.last_mut() {
                        current.refused = Some(AdtFactsRefusal::TooMany);
                        current.input.tag(0xf9);
                    }
                    return self.laid.as_slice().get(start..).unwrap_or(&[]);
                };
                let col = match reader.field(key, vi, j) {
                    Ok(c) if c.ty() == f.ty => Ok(c.as_slice()),
                    Ok(c) => {
                        // Preserve the rejected column before field() records the expected type.
                        if !self.last_refused(false) {
                            if let Some(current) = self.rows.last_mut() {
                                let h = &mut current.input;
                                h.tag(0xfa);
                                hash_failed_type(h, tys, c.ty(), self.alloc);
                                h.u64(blaze_own::Int::widen_to::<u64>(c.as_slice().len()));
                                for &r in c.as_slice() {
                                    hash_region(h, r);
                                }
                            }
                        }
                        Err(tc::region_facts::RegionsUnread { item: key, why: tc::region_facts::UnreadWhy::Refused { what: "a field's region column is laid over another type than the field's" } })
                    }
                    Err(u) => Err(u),
                };
                self.field(tys, arity, f.ty, col);
            }
        }
        self.laid.as_slice().get(start..).unwrap_or(&[])
    }

    /// The facts of every ADT given.
    pub fn solve(mut self) -> AdtFactsTable<'a> {
        self.solve_asserted()
    }

    /// Retain the laid fields for a diagnostic if a covariance assertion fails.
    pub(super) fn solve_asserted(&mut self) -> AdtFactsTable<'a> {
        let alloc = self.alloc;
        with alloc = alloc {
            self.solve_inner()
        }
    }

    /// Replay only the failing ADT against the settled variances. The first
    /// prefix that rules out covariance ends at a witnessing field, even if
    /// later fields meet contravariance down to invariance.
    pub(super) fn offending_field(&self, table: &AdtFactsTable<'a>, key: u128, slot: usize) -> Option<usize> {
        let at = self.rows.binary_search_by_key(&key, |row| row.key).ok()?;
        let row = self.rows.as_slice().get(at)?;
        let fields = self.fields.as_slice().get(row.fields.0..row.fields.1)?;
        let look = Look { rows: &self.rows, table };
        with alloc = self.alloc {
            let mut ctx = guard(Vec::new(), self.alloc);
            let mut out = guard(Vec::new(), self.alloc);
            out.0.resize(table.variances(key)?.len(), Solving::Bi);
            for (index, field) in fields.iter().enumerate() {
                let laid = self.laid.as_slice().get(field.laid.0..field.laid.1)?;
                constrain_field(laid, field.col, row.lifetimes, row.generics, &look, &mut ctx.0, &mut out.0).ok()?;
                if matches!(*out.0.as_slice().get(slot)?, Solving::In | Solving::Contra) {
                    return Some(index);
                }
            }
        }
        None
    }

    fn solve_inner(&mut self) -> AdtFactsTable<'a> using alloc: Alloc<'a> {
        self.rows.sort_unstable_by_key(|r| r.key);
        let mut previous = None;
        self.rows.retain_mut(|row| previous.replace(row.key) != Some(row.key));
        self.decls.sort_unstable_by_key(|d| (d.owner, d.seq));
        let mut table = AdtFactsTable {
            rows: Covariant::new(Vec::with_capacity(self.rows.len().min(MOST_ADTS)), alloc),
            variances: Covariant::new(Vec::new(), alloc),
            params: Covariant::new(Vec::new(), alloc),
            regions: Covariant::new(Vec::new(), alloc),
        };
        for row in self.rows.iter() {
            let input = row.input.finish();
            table.rows.push(FactsRow { key: row.key, input, state: RowState::Pending, at: (0, 0), ostate: RowState::Pending, oat: ((0, 0), (0, 0)), result: 0 });
        }
        // An unrepresentable graph or a missing slot invalidates the whole fixed point.
        if self.solve_groups(&mut table).is_none() {
            // All refusals depend on the entire input when grouping fails.
            let mut group = StableHasher::new(GROUP_DOMAIN);
            group.u32(ADT_FACTS_VERSION);
            group.tag(0xff);
            for row in table.rows.iter() {
                group.u128(row.key);
                group.u64(row.input);
            }
            let group_key = group.finish();
            for row in table.rows.iter_mut() {
                row.state = RowState::Refused(AdtFactsRefusal::TooMany);
                row.ostate = row.state;
                let mut result = StableHasher::new(RESULT_DOMAIN);
                result.u32(ADT_FACTS_VERSION);
                result.u64(group_key);
                result.u128(row.key);
                result.tag(0); // No variances.
                result.tag(0); // No outlives requirements.
                row.result = result.finish();
            }
        }
        table
    }

    fn solve_groups(&self, table: &mut AdtFactsTable<'a>) -> Option<()> using alloc: Alloc<'a> {
        let n = self.rows.len().min(MOST_ADTS);
        // Each ADT's edges: the given ADTs its fields name, sorted, no repeats.
        let mut edge_at = guard(Vec::with_capacity(n), alloc);
        let mut edges = guard(Vec::new(), alloc);
        for row in self.rows.iter() {
            let lo = edges.0.len();
            for f in self.fields.as_slice().get(row.fields.0..row.fields.1)? {
                for l in self.laid.as_slice().get(f.laid.0..f.laid.1)? {
                    if let tc::PNode::Adt(k, _) = l.node {
                        if let Ok(at) = self.rows.binary_search_by_key(&k.0, |r| r.key) {
                            edges.0.push(u32::try_from(at).ok()?);
                        }
                    }
                }
            }
            let tail = edges.0.as_mut_slice().get_mut(lo..)?;
            tail.sort_unstable();
            let mut w = 0;
            let mut prev = None;
            for i in 0..tail.len() {
                let edge = *tail.get(i)?;
                if prev.replace(edge) != Some(edge) {
                    *tail.get_mut(w)? = edge;
                    w += 1;
                }
            }
            edges.0.truncate(lo + w);
            edge_at.0.push((u32::try_from(lo).ok()?, u32::try_from(edges.0.len()).ok()?));
        }
        let groups = tarjan(&edge_at.0, &edges.0)?;
        let mut ctx = guard(Vec::new(), alloc);
        let mut next = guard(Vec::new(), alloc);
        for g in groups.groups.iter() {
            let members = groups.members.as_slice().get(usize::try_from(g.0).ok()?..usize::try_from(g.1).ok()?)?;
            let group_key = self.group_key(members, &edge_at.0, &edges.0, table)?;
            self.solve_variances(members, table, &mut ctx.0, &mut next.0)?;
            self.solve_outlives(members, table)?;
            for &m in members.iter() {
                let result = table.result_digest(usize::try_from(m).ok()?, group_key)?;
                table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?.result = result;
            }
        }
        Some(())
    }

    /// The group's key: its members' inputs, and every outside ADT a member names.
    fn group_key(&self, members: &[u32], edge_at: &[(u32, u32)], edges: &[u32], table: &AdtFactsTable<'a>) -> Option<u64> {
        let mut key = StableHasher::new(GROUP_DOMAIN);
        key.u32(ADT_FACTS_VERSION);
        for &m in members.iter() {
            let row = table.rows.as_slice().get(usize::try_from(m).ok()?)?;
            key.u128(row.key);
            key.u64(row.input);
        }
        for &m in members.iter() {
            let &(lo, hi) = edge_at.get(usize::try_from(m).ok()?)?;
            for &e in edges.get(usize::try_from(lo).ok()?..usize::try_from(hi).ok()?)? {
                if members.binary_search(&e).is_err() {
                    let o = table.rows.as_slice().get(usize::try_from(e).ok()?)?;
                    key.u128(o.key);
                    key.u64(o.result);
                }
            }
        }
        Some(key.finish())
    }

    /// The variances of a group: the fixed point from all-bivariant down (Jacobi rounds: each
    /// round reads the last round's answers). A member whose constraints cannot be taken is
    /// refused and the rounds start again without it: at most one restart per member.
    fn solve_variances(&self, members: &[u32], table: &mut AdtFactsTable<'a>, ctx: &mut Vec<Solving>, next: &mut Vec<Solving>) -> Option<()> using alloc: Alloc<'a> {
        for &m in members.iter() {
            let row = self.rows.as_slice().get(usize::try_from(m).ok()?)?;
            let lo = u32::try_from(table.variances.len()).ok()?;
            let slots = row.lifetimes.checked_add(row.generics)?;
            let hi = lo.checked_add(slots)?;
            table.variances.resize(usize::try_from(hi).ok()?, Solving::Bi);
            let t = table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?;
            t.at = (lo, hi);
            t.state = match row.refused {
                Some(why) => RowState::Refused(why),
                None => RowState::Solving,
            };
        }
        let mut params = 0u32;
        for &m in members {
            let t = table.rows.as_slice().get(usize::try_from(m).ok()?)?;
            params = params.checked_add(t.at.1 - t.at.0)?;
        }
        let most_rounds = params.saturating_mul(2).saturating_add(2);
        'restart: for _ in 0..=members.len() {
            for &m in members.iter() {
                let t = *table.rows.as_slice().get(usize::try_from(m).ok()?)?;
                if t.state == RowState::Solving {
                    for v in table.variances.as_mut_slice().get_mut(usize::try_from(t.at.0).ok()?..usize::try_from(t.at.1).ok()?)? {
                        *v = Solving::Bi;
                    }
                }
            }
            let mut rounds = 0;
            loop {
                if rounds >= most_rounds {
                    for &m in members.iter() {
                        let t = table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?;
                        if t.state == RowState::Solving {
                            t.state = RowState::Refused(AdtFactsRefusal::Variance(VarianceRefusal::Rounds { rounds }));
                        }
                    }
                    break 'restart;
                }
                rounds += 1;
                next.clear();
                let mut failed = None;
                for &m in members.iter() {
                    let t = *table.rows.as_slice().get(usize::try_from(m).ok()?)?;
                    if t.state != RowState::Solving {
                        continue;
                    }
                    let row = self.rows.as_slice().get(usize::try_from(m).ok()?)?;
                    let from = next.len();
                    let len = usize::try_from(t.at.1.checked_sub(t.at.0)?).ok()?;
                    next.resize(from.checked_add(len)?, Solving::Bi);
                    match lang_variances(row.lang, row.lifetimes, row.generics) {
                        Err(why) => {
                            failed = Some((m, why));
                            break;
                        }
                        Ok(Some(fixed)) => {
                            for v in next.as_mut_slice().get_mut(from..)? {
                                *v = fixed;
                            }
                            continue;
                        }
                        Ok(None) => {}
                    }
                    let look = Look { rows: &self.rows, table: &*table };
                    let output = next.as_mut_slice().get_mut(from..)?;
                    // An explicit contract also constrains unused parameters and
                    // participates in recursive constraints from the first round.
                    let types = output.get_mut(blaze_own::blaze_int::idx(row.lifetimes)..)?;
                    let declared = self.declared.as_slice().get(row.declared.0..row.declared.1)?;
                    types.get_mut(..declared.len())?.copy_from_slice(declared);
                    for f in self.fields.as_slice().get(row.fields.0..row.fields.1)? {
                        let laid = self.laid.as_slice().get(f.laid.0..f.laid.1)?;
                        if let Err(why) = constrain_field(laid, f.col, row.lifetimes, row.generics, &look, ctx, output) {
                            failed = Some((m, why));
                            break;
                        }
                    }
                    if failed.is_some() {
                        break;
                    }
                }
                if let Some((m, why)) = failed {
                    table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?.state = RowState::Refused(AdtFactsRefusal::Variance(why));
                    continue 'restart;
                }
                // Write the round back; settled when nothing moved.
                let mut moved = false;
                let mut from = 0usize;
                for &m in members.iter() {
                    let t = *table.rows.as_slice().get(usize::try_from(m).ok()?)?;
                    if t.state != RowState::Solving {
                        continue;
                    }
                    let len = usize::try_from(t.at.1.checked_sub(t.at.0)?).ok()?;
                    let now = table.variances.as_mut_slice().get_mut(usize::try_from(t.at.0).ok()?..usize::try_from(t.at.1).ok()?)?;
                    let updated = next.as_slice().get(from..from + len)?;
                    if *now != *updated {
                        moved = true;
                        now.copy_from_slice(updated);
                    }
                    from += len;
                }
                if !moved {
                    break 'restart;
                }
            }
        }
        for &m in members.iter() {
            let t = table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?;
            t.state = match t.state {
                RowState::Solving | RowState::Made => RowState::Made,
                RowState::Refused(why) => RowState::Refused(why),
                // Every member was Solving or Refused here: a bug of the driver, refused by
                // name rather than answered.
                RowState::Pending => RowState::Refused(AdtFactsRefusal::Variance(VarianceRefusal::Rounds { rounds: 0 })),
            };
        }
        Some(())
    }

    /// The outlives requirements of a group (declared and inferred): the fixed point from the
    /// empty set up (Jacobi rounds; the sets only grow), a member that cannot be read refused
    /// and the rounds started again without it.
    fn solve_outlives(&self, members: &[u32], table: &mut AdtFactsTable<'a>) -> Option<()> using alloc: Alloc<'a> {
        let capacity = members.len().min(MOST_ADTS);
        let mut old = guard(Vec::with_capacity(capacity), alloc);
        let mut new = guard(Vec::with_capacity(capacity), alloc);
        let mut most_rounds = 2u32;
        for &m in members.iter() {
            old.0.push(OutlivesBuf::new_in(alloc));
            new.0.push(OutlivesBuf::new_in(alloc));
            let row = self.rows.as_slice().get(usize::try_from(m).ok()?)?;
            // Each round adds at least one requirement, of at most this many.
            let regions = row.lifetimes.saturating_add(1);
            most_rounds = most_rounds.saturating_add(row.lifetimes.saturating_add(row.generics).saturating_mul(regions));
            table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?.ostate = match row.refused.or(row.orefused) {
                Some(why) => RowState::Refused(why),
                None => RowState::Solving,
            };
        }
        'restart: for _ in 0..=members.len() {
            for b in old.0.iter_mut() {
                b.clear();
            }
            let mut rounds = 0;
            loop {
                if rounds >= most_rounds {
                    for &m in members.iter() {
                        let t = table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?;
                        if t.ostate == RowState::Solving {
                            t.ostate = RowState::Refused(AdtFactsRefusal::Outlives(OutlivesRefusal::Rounds { rounds }));
                        }
                    }
                    break 'restart;
                }
                rounds += 1;
                let mut failed = None;
                {
                    let look = OLook { rows: &self.rows, table: &*table, members, old: &old.0 };
                    for (j, &m) in members.iter().enumerate() {
                        let out = new.0.as_mut_slice().get_mut(j)?;
                        out.clear();
                        if table.rows.as_slice().get(usize::try_from(m).ok()?)?.ostate != RowState::Solving {
                            continue;
                        }
                        let row = self.rows.as_slice().get(usize::try_from(m).ok()?)?;
                        for d in self.decls_of(row.key).iter() {
                            match d.kind {
                                DeclKind::Type { laid, col, region } => {
                                    declared(self.laid.as_slice().get(laid.0..laid.1)?, col, region, out);
                                }
                                DeclKind::Region { long, short } => out.region(long, short),
                            }
                        }
                        for f in self.fields.as_slice().get(row.fields.0..row.fields.1)? {
                            let laid = self.laid.as_slice().get(f.laid.0..f.laid.1)?;
                            if let Err(why) = requirements_of(laid, f.col, Mode::Adt, &look, out) {
                                failed = Some((m, why));
                                break;
                            }
                        }
                        if failed.is_some() {
                            break;
                        }
                    }
                }
                if let Some((m, why)) = failed {
                    table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?.ostate = RowState::Refused(AdtFactsRefusal::Outlives(why));
                    continue 'restart;
                }
                let moved = old.0.iter().zip(new.0.iter()).any(|(o, n)| o.params.as_slice() != n.params.as_slice() || o.regions.as_slice() != n.regions.as_slice());
                core::mem::swap(&mut old, &mut new);
                if !moved {
                    break 'restart;
                }
            }
        }
        for (j, &m) in members.iter().enumerate() {
            let t = table.rows.as_mut_slice().get_mut(usize::try_from(m).ok()?)?;
            match t.ostate {
                RowState::Solving | RowState::Made => {
                    let bounds = old.0.as_slice().get(j)?;
                    let p = u32::try_from(table.params.len()).ok()?;
                    table.params.extend_from_slice(&bounds.params);
                    let r = u32::try_from(table.regions.len()).ok()?;
                    table.regions.extend_from_slice(&bounds.regions);
                    t.oat = ((p, u32::try_from(table.params.len()).ok()?), (r, u32::try_from(table.regions.len()).ok()?));
                    t.ostate = RowState::Made;
                }
                RowState::Refused(_) => {}
                RowState::Pending => t.ostate = RowState::Refused(AdtFactsRefusal::Outlives(OutlivesRefusal::Rounds { rounds: 0 })),
            }
        }
        Some(())
    }

    /// The declared bounds of ADT `key`, in the order given.
    fn decls_of(&self, key: u128) -> &[Decl<'s>] {
        let lo = self.decls.partition_point(|d| d.owner < key);
        let hi = self.decls.partition_point(|d| d.owner <= key);
        self.decls.as_slice().get(lo..hi).unwrap_or(&[])
    }
}

/// The fixed point's view of the variances: a member's as the last round left them, an
/// outside ADT's as its group settled them.
struct Look<'t, 'a> {
    rows: &'t [InRow],
    table: &'t AdtFactsTable<'a>,
}

impl VarianceOf for Look<'_, '_> {
    fn variance(&self, adt: u128, index: u32) -> Result<Solving, VarianceRefusal> {
        let unsolved = VarianceRefusal::Unsolved { adt, index };
        let at = self.rows.binary_search_by_key(&adt, |r| r.key).map_err(|_| unsolved)?;
        let t = self.table.rows.as_slice().get(at).ok_or(unsolved)?;
        match t.state {
            RowState::Made | RowState::Solving => {
                if index >= t.at.1 - t.at.0 {
                    return Err(unsolved);
                }
                self.table.variances.as_slice().get(usize::try_from(t.at.0.checked_add(index).ok_or(unsolved)?).map_err(|_| unsolved)?).copied().ok_or(unsolved)
            }
            RowState::Pending | RowState::Refused(_) => Err(unsolved),
        }
    }
}

/// The fixed point's view of the requirements: a member's as the last round left them
/// (`old`, by its place in `members`), an outside ADT's as its group settled them.
struct OLook<'t, 'a> {
    rows: &'t [InRow],
    table: &'t AdtFactsTable<'a>,
    members: &'t [u32],
    old: &'t [OutlivesBuf<'a>],
}

impl Required for OLook<'_, '_> {
    fn required(&self, adt: u128) -> Result<Requirements<'_>, OutlivesRefusal> {
        let unsolved = OutlivesRefusal::Unsolved { adt };
        let at = self.rows.binary_search_by_key(&adt, |r| r.key).map_err(|_| unsolved)?;
        match self.members.binary_search(&u32::try_from(at).map_err(|_| unsolved)?) {
            Ok(j) => {
                let t = self.table.rows.as_slice().get(at).ok_or(unsolved)?;
                let b = self.old.get(j).ok_or(unsolved)?;
                match t.ostate {
                    RowState::Solving => Ok(Requirements { params: &b.params, regions: &b.regions }),
                    RowState::Made | RowState::Pending | RowState::Refused(_) => Err(unsolved),
                }
            }
            Err(_) => self.table.required(adt),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RowState {
    Pending,
    Solving,
    Made,
    Refused(AdtFactsRefusal),
}

#[derive(Clone, Copy, Debug)]
struct FactsRow {
    key: u128,
    /// The input digest: what was read of the ADT's head.
    input: u64,
    /// Its variances, in the table's list at `at`.
    state: RowState,
    at: (u32, u32),
    /// Its requirements, in the table's `params` and `regions` at `oat`.
    ostate: RowState,
    oat: ((u32, u32), (u32, u32)),
    /// The result digest: its group's key and its answers.
    result: u64,
}

/// The facts of a set of ADTs, by checker key: a record of the computation, read in place.
pub struct AdtFactsTable<'a> {
    rows: Covariant<'a, Vec<FactsRow>>,
    variances: Covariant<'a, Vec<Solving>>,
    params: Covariant<'a, Vec<(u32, Region)>>,
    regions: Covariant<'a, Vec<(Region, Region)>>,
}

impl<'a> AdtFactsTable<'a> {
    fn row(&self, adt: u128) -> Option<&FactsRow> {
        let at = self.rows.binary_search_by_key(&adt, |r| r.key).ok()?;
        self.rows.as_slice().get(at)
    }

    /// The variance of each of `adt`'s parameters, lifetimes first then its other generics in
    /// order; `None` where its facts were refused or not given.
    pub fn variances(&self, adt: u128) -> Option<&[Solving]> {
        let r = self.row(adt)?;
        match r.state {
            RowState::Made => self.variances.as_slice().get(usize::try_from(r.at.0).ok()?..usize::try_from(r.at.1).ok()?),
            RowState::Pending | RowState::Solving | RowState::Refused(_) => None,
        }
    }

    /// `adt`'s outlives requirements, declared and inferred, in its own numbering; `None`
    /// where they were refused or not given.
    pub fn outlives(&self, adt: u128) -> Option<Requirements<'_>> {
        let r = self.row(adt)?;
        match r.ostate {
            RowState::Made => {
                let ((p0, p1), (r0, r1)) = r.oat;
                Some(Requirements {
                    params: self.params.as_slice().get(usize::try_from(p0).ok()?..usize::try_from(p1).ok()?)?,
                    regions: self.regions.as_slice().get(usize::try_from(r0).ok()?..usize::try_from(r1).ok()?)?,
                })
            }
            RowState::Pending | RowState::Solving | RowState::Refused(_) => None,
        }
    }

    /// Why `adt` has no variances, then why it has no requirements (`None`: it has them, or
    /// was not given).
    pub fn refused(&self, adt: u128) -> (Option<AdtFactsRefusal>, Option<AdtFactsRefusal>) {
        let Some(r) = self.row(adt) else { return (None, None) };
        let why = |s: RowState| match s {
            RowState::Refused(why) => Some(why),
            RowState::Pending | RowState::Solving | RowState::Made => None,
        };
        (why(r.state), why(r.ostate))
    }

    /// The result digest of `adt`'s facts.
    pub fn digest(&self, adt: u128) -> Option<u64> {
        self.row(adt).map(|r| r.result)
    }

    /// Every ADT the computation read, by key, and its input digest: one `BorrowAdt` row of
    /// detail [`ADT_FACTS_DETAIL`] each (rule 21).
    pub fn reads(&self) -> impl Iterator<Item = (u128, u64)> + '_ {
        self.rows.iter().map(|r| (r.key, r.input))
    }

    /// The bounds a signature's or an impl header's type implies (RFC 1214), laid as `laid`
    /// over `col` in the fn's numbering: every reference's and every ADT's requirements
    /// anywhere in it, `'static` included, into `out`. An ADT it names whose requirements are
    /// not known refuses the whole answer, by name.
    pub fn implied(&self, laid: &[LaidNode], col: &[Region], out: &mut OutlivesBuf<'_>) -> Result<(), OutlivesRefusal> {
        requirements_of(laid, col, Mode::Fn, self, out)
    }

    fn result_digest(&self, at: usize, group_key: u64) -> Option<u64> {
        let t = self.rows.as_slice().get(at)?;
        let mut h = StableHasher::new(RESULT_DOMAIN);
        h.u32(ADT_FACTS_VERSION);
        h.u64(group_key);
        h.u128(t.key);
        match self.variances(t.key) {
            Some(vs) => {
                h.tag(1);
                for v in vs.iter() {
                    h.tag(v.tag());
                }
            }
            None => h.tag(0),
        }
        match self.outlives(t.key) {
            Some(req) => {
                h.tag(1);
                h.u32(u32::try_from(req.params.len()).ok()?);
                for &(p, r) in req.params.iter() {
                    h.u32(p);
                    hash_region(&mut h, r);
                }
                h.u32(u32::try_from(req.regions.len()).ok()?);
                for &(l, s) in req.regions.iter() {
                    hash_region(&mut h, l);
                    hash_region(&mut h, s);
                }
            }
            None => h.tag(0),
        }
        Some(h.finish())
    }
}

impl Required for AdtFactsTable<'_> {
    fn required(&self, adt: u128) -> Result<Requirements<'_>, OutlivesRefusal> {
        self.outlives(adt).ok_or(OutlivesRefusal::Unsolved { adt })
    }
}

/// Why a fn's implied bounds are not known: none are then assumed beyond its declared ones.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImpliedRefusal {
    /// A signature's or an impl header's column was not read.
    Regions(tc::region_facts::RegionsUnread),
    /// Its type could not be laid over its column.
    Laid(LaidError),
    /// An ADT it names has no requirements known, or one could not be instantiated.
    Outlives(OutlivesRefusal),
}

/// The types a fn assumes well-formed (RFC 1214): its signature's (inputs and output, laid
/// over `FnPtr(inputs.., output)`) and, for a member of an impl, the impl header's (the self
/// type, the trait reference), each laid over its column in the fn's numbering. Filled before
/// the ADT facts are computed ([`ImpliedInput::adts`] names the ADTs they need), then answered
/// by [`ImpliedInput::solve`].
pub struct ImpliedInput<'a> {
    laid: Covariant<'a, Vec<LaidNode>>,
    cols: Covariant<'a, Vec<Region>>,
    /// Each piece: its range in `laid`, its range in `cols`.
    pieces: Covariant<'a, Vec<((usize, usize), (usize, usize))>>,
    refused: Option<ImpliedRefusal>,
    /// Per item a piece was read of (the fn, its impl), in the order first given: what was
    /// read of it ([`ImpliedInput::reads`]).
    whos: Covariant<'a, Vec<(u128, StableHasher)>>,
    alloc: Alloc<'a>,
}

/// The `detail` of the `BorrowHead` row of what the implied bounds read of an item (its
/// signature's or impl header's types over their columns): [`ImpliedInput::reads`].
pub const IMPLIED_DETAIL: u64 = 8;

const IMPLIED_DOMAIN: &str = "blaze-ladder front2 implied v1";

impl<'a> ImpliedInput<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        ImpliedInput {
            laid: Covariant::new(Vec::new(), alloc),
            cols: Covariant::new(Vec::new(), alloc),
            pieces: Covariant::new(Vec::new(), alloc),
            refused: None,
            whos: Covariant::new(Vec::new(), alloc),
            alloc,
        }
    }

    /// A type the fn assumes well-formed whose column was not read, of item `who`: the
    /// answer's refusal.
    pub fn unread(&mut self, who: u128, u: tc::region_facts::RegionsUnread) {
        let at = self.who(who);
        let Some((_, h)) = self.whos.as_mut_slice().get_mut(at) else {
            self.refused = Some(ImpliedRefusal::Regions(u));
            return;
        };
        h.tag(0xfe);
        hash_unread(h, u);
        if self.refused.is_none() {
            self.refused = Some(ImpliedRefusal::Regions(u));
        }
    }

    /// The place of `who` in `whos`, added on first sight.
    fn who(&mut self, who: u128) -> usize {
        match self.whos.iter().position(|w| w.0 == who) {
            Some(at) => at,
            None => {
                let mut h = StableHasher::new(IMPLIED_DOMAIN);
                h.u32(ADT_FACTS_VERSION);
                h.u128(who);
                with alloc = self.alloc {
                    self.whos.push((who, h));
                }
                self.whos.len() - 1
            }
        }
    }

    /// One type the fn assumes well-formed, read of item `who`: `ty` over `col`.
    pub fn piece<F: Arity + ?Sized>(&mut self, who: u128, tys: tc::PTys<'_>, arity: &F, ty: tc::PTy, col: &[Region]) {
        let at = self.who(who);
        let Some((_, h)) = self.whos.as_mut_slice().get_mut(at) else {
            self.refused = Some(ImpliedRefusal::Laid(LaidError::Bound { ty }));
            return;
        };
        if self.refused.is_some() {
            h.tag(0xff);
            return;
        }
        let lo = self.laid.len();
        h.tag(1);
        if let Err(e) = lay_hashed(h, tys, ty, arity, col, &mut self.laid, self.alloc) {
            self.refused = Some(ImpliedRefusal::Laid(e));
            return;
        }
        let c0 = self.cols.len();
        with alloc = self.alloc {
            self.cols.extend_from_slice(col);
            self.pieces.push(((lo, self.laid.len()), (c0, self.cols.len())));
        }
    }

    /// Each item a piece was read of, and the digest of what was read: one `BorrowHead` row
    /// of detail [`IMPLIED_DETAIL`] each (rule 21). The ADTs' requirements are the table's
    /// rows ([`AdtFactsTable::reads`]).
    pub fn reads(&self) -> impl Iterator<Item = (u128, u64)> + '_ {
        self.whos.iter().map(|&(k, h)| (k, h.finish()))
    }

    /// The ADTs the pieces name: the roots the ADT facts must be computed for.
    pub fn adts(&self) -> impl Iterator<Item = u128> + '_ {
        use tc::PNode as N;
        self.laid.iter().filter_map(|n| match n.node {
            N::Adt(k, _) => Some(k.0),
            N::Tuple(..) | N::Record(..) | N::Union(..) | N::FnDef(..) | N::FnPtr(..) | N::Opaque(..) | N::Alias { .. }
            | N::Dynamic(..) | N::ExTrait(..) | N::Ref(..) | N::OutRef(..) | N::Ptr(..) | N::Slice(..) | N::Array(..)
            | N::Pat(..) | N::ExProj { .. } | N::Infer | N::Closure { .. } | N::Future(..) | N::Coroutine { .. } | N::Bool
            | N::Char | N::Int(..) | N::Uint(..) | N::Float(..) | N::Str | N::Never | N::Param(..) | N::Error
            | N::ConstValue { .. } | N::ConstParam(..) | N::ExAuto(..) | N::Foreign(..) => None,
        })
    }

    /// The bounds the pieces imply, by `table`'s requirements, into `out` (cleared first).
    pub fn solve(&self, table: &AdtFactsTable<'_>, out: &mut OutlivesBuf<'_>) -> Result<(), ImpliedRefusal> {
        out.clear();
        if let Some(why) = self.refused {
            return Err(why);
        }
        for &((l0, l1), (c0, c1)) in self.pieces.iter() {
            let laid = self.laid.as_slice().get(l0..l1).unwrap_or(&[]);
            let col = self.cols.as_slice().get(c0..c1).unwrap_or(&[]);
            table.implied(laid, col, out).map_err(ImpliedRefusal::Outlives)?;
        }
        Ok(())
    }
}

/// Tarjan's strongly connected components over `n` nodes: each group's members (sorted) in
/// `members`, the groups in the order Tarjan emits them, every group after the groups it
/// reaches.
struct Groups<'a> {
    members: Covariant<'a, Vec<u32>>,
    groups: Covariant<'a, Vec<(u32, u32)>>,
}

const UNSEEN: u32 = u32::MAX;

fn tarjan<'a>(edge_at: &[(u32, u32)], edges: &[u32]) -> Option<Groups<'a>> using alloc: Alloc<'a> {
    let n = edge_at.len();
    let mut index = Covariant::new(Vec::from_elem(UNSEEN, n), alloc);
    let mut low = Covariant::new(Vec::from_elem(0u32, n), alloc);
    let mut on = Covariant::new(Vec::from_elem(false, n), alloc);
    let mut stack = Covariant::new(Vec::new(), alloc);
    let mut calls = Covariant::new(Vec::new(), alloc);
    let mut out = Groups {
        members: Covariant::new(Vec::new(), alloc),
        groups: Covariant::new(Vec::new(), alloc),
    };
    let mut next = 0u32;
    for root in 0..u32::try_from(n).ok()? {
        if *index.as_slice().get(usize::try_from(root).ok()?)? != UNSEEN {
            continue;
        }
        calls.push((root, edge_at.get(usize::try_from(root).ok()?)?.0));
        *index.as_mut_slice().get_mut(usize::try_from(root).ok()?)? = next;
        *low.as_mut_slice().get_mut(usize::try_from(root).ok()?)? = next;
        next += 1;
        stack.push(root);
        *on.as_mut_slice().get_mut(usize::try_from(root).ok()?)? = true;
        while let Some(&(v, pos)) = calls.last() {
            let hi = edge_at.get(usize::try_from(v).ok()?)?.1;
            if pos < hi {
                let w = *edges.get(usize::try_from(pos).ok()?)?;
                if let Some(top) = calls.last_mut() {
                    top.1 = pos + 1;
                }
                let seen = index.as_mut_slice().get_mut(usize::try_from(w).ok()?)?;
                if *seen == UNSEEN {
                    *seen = next;
                    *low.as_mut_slice().get_mut(usize::try_from(w).ok()?)? = next;
                    next += 1;
                    stack.push(w);
                    *on.as_mut_slice().get_mut(usize::try_from(w).ok()?)? = true;
                    calls.push((w, edge_at.get(usize::try_from(w).ok()?)?.0));
                } else if *on.as_slice().get(usize::try_from(w).ok()?)? {
                    let node_low = low.as_mut_slice().get_mut(usize::try_from(v).ok()?)?;
                    *node_low = (*node_low).min(*seen);
                }
                continue;
            }
            calls.pop();
            let node_low = *low.as_slice().get(usize::try_from(v).ok()?)?;
            if let Some(&(p, _)) = calls.last() {
                let parent_low = low.as_mut_slice().get_mut(usize::try_from(p).ok()?)?;
                *parent_low = (*parent_low).min(node_low);
            }
            if node_low == *index.as_slice().get(usize::try_from(v).ok()?)? {
                let lo = out.members.len();
                while let Some(w) = stack.pop() {
                    *on.as_mut_slice().get_mut(usize::try_from(w).ok()?)? = false;
                    out.members.push(w);
                    if w == v {
                        break;
                    }
                }
                out.members.as_mut_slice().get_mut(lo..)?.sort_unstable();
                out.groups.push((u32::try_from(lo).ok()?, u32::try_from(out.members.len()).ok()?));
            }
        }
    }
    Some(out)
}

/// Commit both the column and the observed layout before rolling back partial output.
fn lay_hashed<F: Arity + ?Sized>(
    h: &mut StableHasher, tys: tc::PTys<'_>, ty: tc::PTy, arity: &F,
    col: &[Region], laid: &mut Vec<LaidNode>, alloc: Alloc<'_>,
) -> Result<(), LaidError> {
    h.u64(blaze_own::Int::widen_to::<u64>(col.len()));
    for &r in col {
        hash_region(h, r);
    }
    let lo = laid.len();
    let len = u32::try_from(col.len()).unwrap_or(u32::MAX);
    let result = with alloc = alloc { lay_out(tys, ty, arity, len, laid) };
    h.u64(blaze_own::Int::widen_to::<u64>(laid.len() - lo));
    for node in laid.as_slice().get(lo..).ok_or(LaidError::Bound { ty })? {
        hash_node(h, node);
    }
    match result {
        Ok(()) => h.tag(1),
        Err(e) => {
            h.tag(0);
            hash_failed_type(h, tys, ty, alloc);
            hash_laid_error(h, e);
            laid.truncate(lo);
        }
    }
    result
}

/// A failed layout may have emitted no nodes. Walk only this root, numbering shared
/// nodes by discovery order so unrelated table entries cannot move a digest.
fn hash_failed_type(h: &mut StableHasher, tys: tc::PTys<'_>, root: tc::PTy, alloc: Alloc<'_>) {
    let mut stack = OwnedVec::new_in(alloc);
    let mut seen = blaze_hash::HashMap::new_in(alloc);
    stack.push_in(root);
    while let Some(ty) = stack.pop() {
        if let Some(&ordinal) = seen.get(&ty.0) {
            h.tag(0);
            h.u64(ordinal);
        } else if let Some(&node) = tys.get(ty) {
            h.tag(1);
            let ordinal = blaze_own::Int::widen_to::<u64>(seen.len());
            seen.insert(ty.0, ordinal);
            tc::PTys::flat(&[tc::node_shape(node)], &[]).hash_into(h);
            if matches!(node, tc::PNode::Record(..)) {
                h.u64(tys.record_defaults_tag(ty));
            }
            let start = stack.len();
            match tys.children_of(node, &mut stack) {
                Ok(()) => h.tag(1),
                Err(error) => {
                    h.tag(0);
                    hash_table_error(h, error);
                }
            }
            h.u64(blaze_own::Int::widen_to::<u64>(stack.len() - start));
            if let Some(children) = stack.as_mut_slice().get_mut(start..) {
                children.reverse();
            }
        } else {
            // Only dangling references have no content to name them.
            h.tag(2);
            h.u32(ty.0);
        }
    }
}

fn hash_table_error(h: &mut StableHasher, error: tc::CheckError) {
    // PTys::node and PTys::list report exactly these malformed accesses.
    if let tc::CheckError::Malformed(tc::Malformed::List { start, len, .. }) = error {
        h.tag(0);
        h.u32(start);
        h.u32(len);
    } else if let tc::CheckError::Malformed(tc::Malformed::TypeOrder { node, child }) = error {
        h.tag(1);
        h.u32(node);
        h.u32(child);
    } else {
        h.tag(2);
    }
}

fn hash_laid_error(h: &mut StableHasher, error: LaidError) {
    use tc::regions::Unknown;
    match error {
        LaidError::Table(e) => { h.tag(0); hash_table_error(h, e); }
        LaidError::Count(n) => match n.what {
            Unknown::AdtLifetimes(k) => { h.tag(1); h.u128(k.0); }
            Unknown::OpaqueCaptures(k) => { h.tag(2); h.u128(k.0); }
            Unknown::AliasLifetimes { trait_, name } => { h.tag(3); h.u128(trait_.0); h.u64(name.0); }
            Unknown::TraitLifetimes(k) => { h.tag(4); h.u128(k.0); }
        },
        LaidError::BodyType { .. } => h.tag(5),
        LaidError::Column { want, got, .. } => { h.tag(6); h.u32(want); h.u32(got); }
        LaidError::Bound { .. } => h.tag(7),
    }
}

fn hash_unread(h: &mut StableHasher, u: tc::region_facts::RegionsUnread) {
    use tc::region_facts::UnreadWhy;
    h.u128(u.item.0);
    match u.why {
        UnreadWhy::NoHead => h.tag(0),
        UnreadWhy::HeadRefused => h.tag(1),
        UnreadWhy::RecordForm { found } => { h.tag(2); h.u32(found); }
        UnreadWhy::Refused { what } => { h.tag(3); hash_text(h, what); }
    }
}

fn hash_refusal(h: &mut StableHasher, why: AdtFactsRefusal) {
    use super::borrows_unmade::{HeadClass, WhyClass};
    match why {
        AdtFactsRefusal::Unmade(AdtUnmade::NoLibraryKey) => h.tag(0),
        AdtFactsRefusal::Unmade(AdtUnmade::NoRow) => h.tag(1),
        AdtFactsRefusal::Unmade(AdtUnmade::Head(class)) => {
            h.tag(2);
            match class {
                HeadClass::NoText => h.tag(0),
                HeadClass::Cfg => h.tag(1),
                HeadClass::NotAHead(s) => { h.tag(2); hash_text(h, s); }
                HeadClass::Cycle => h.tag(3),
                HeadClass::NeedMade => h.tag(4),
                HeadClass::KeyClash => h.tag(5),
                HeadClass::Seed => h.tag(6),
                HeadClass::Filed(s) => { h.tag(7); hash_text(h, s); }
                HeadClass::Item { why, at } => {
                    h.tag(8);
                    match why {
                        WhyClass::Need => h.tag(0),
                        WhyClass::Unsupported(s) => { h.tag(1); hash_text(h, s); }
                        WhyClass::Program => h.tag(2),
                        WhyClass::Resolve => h.tag(3),
                        WhyClass::NoCheckerType => h.tag(4),
                        WhyClass::AssocNotFound => h.tag(5),
                        WhyClass::AssocAmbiguous => h.tag(6),
                        WhyClass::TwoPrincipals => h.tag(7),
                        WhyClass::TypeMacro => h.tag(8),
                        WhyClass::PatternType => h.tag(9),
                        WhyClass::ConstPath => h.tag(10),
                        WhyClass::NeedConst => h.tag(11),
                        WhyClass::Regions => h.tag(12),
                        WhyClass::Infrastructure => h.tag(13),
                    }
                    h.tag(u8::from(at.is_some()));
                    if let Some((lo, hi)) = at { h.u32(lo); h.u32(hi); }
                }
            }
        }
        AdtFactsRefusal::Regions(u) => { h.tag(3); hash_unread(h, u); }
        AdtFactsRefusal::Laid(e) => { h.tag(4); hash_laid_error(h, e); }
        AdtFactsRefusal::Variance(v) => {
            h.tag(5);
            match v {
                VarianceRefusal::ParamPast { index, count } => { h.tag(0); h.u32(index); h.u32(count); }
                VarianceRefusal::Unsolved { adt, index } => { h.tag(1); h.u128(adt); h.u32(index); }
                VarianceRefusal::Rounds { rounds } => { h.tag(2); h.u32(rounds); }
                VarianceRefusal::LangShape { lifetimes, generics } => { h.tag(3); h.u32(lifetimes); h.u32(generics); }
            }
        }
        AdtFactsRefusal::Outlives(o) => {
            h.tag(6);
            match o {
                OutlivesRefusal::ParamPast { adt, index, count } => { h.tag(0); h.u128(adt); h.u32(index); h.u32(count); }
                OutlivesRefusal::Unsolved { adt } => { h.tag(1); h.u128(adt); }
                OutlivesRefusal::Rounds { rounds } => { h.tag(2); h.u32(rounds); }
            }
        }
        AdtFactsRefusal::TooMany => h.tag(7),
    }
}

/// What the computation reads of one laid node.
fn hash_node(h: &mut StableHasher, n: &LaidNode) {
    use tc::PNode as N;
    h.u32(n.own);
    h.u32(n.kids);
    h.u32(n.nth);
    match n.node {
        N::Ref(m, _) => {
            h.tag(1);
            h.tag(u8::from(m == tc::Mutbl::Mut));
        }
        N::OutRef(_) => h.tag(25),
        N::Ptr(m, _) => {
            h.tag(2);
            h.tag(u8::from(m == tc::Mutbl::Mut));
        }
        N::Adt(k, _) => {
            h.tag(3);
            h.u128(k.0);
        }
        N::Param(p) => {
            h.tag(4);
            h.u32(p);
        }
        N::ConstParam(p) => {
            h.tag(5);
            h.u32(p);
        }
        N::FnPtr(..) => h.tag(6),
        N::Dynamic(_) => h.tag(7),
        N::Slice(_) | N::Array(..) | N::Pat(..) | N::Tuple(_) => h.tag(8),
        N::Alias { trait_, name, .. } | N::ExProj { trait_, name, .. } => {
            h.tag(9);
            h.u128(trait_.0);
            h.u64(name.0);
        }
        N::Opaque(k, _) | N::FnDef(k, _) | N::ExTrait(k, _) | N::ExAuto(k) => {
            h.tag(10);
            h.u128(k.0);
        }
        // An extern type, by its item: a tag no earlier node had, so no digest made before it
        // moves.
        N::Foreign(k) => {
            h.tag(12);
            h.u128(k.0);
        }
        N::Record(s, _) => {
            h.tag(13);
            h.u64(s.0);
        }
        N::Union(_) => h.tag(14),
        N::Bool
        | N::Char
        | N::Int(_)
        | N::Uint(_)
        | N::Float(_)
        | N::Str
        | N::Never
        | N::Error
        | N::ConstValue { .. }
        | N::Infer
        | N::Closure { .. }
        | N::Future(..)
        | N::Coroutine { .. } => h.tag(11),
    }
}

fn hash_region(h: &mut StableHasher, r: Region) {
    match r {
        Region::Static => h.tag(0),
        Region::Param(i) => {
            h.tag(1);
            h.u32(i);
        }
        Region::Late { binder, var } => {
            h.tag(2);
            h.u32(binder);
            h.u32(var);
        }
    }
}

#[cfg(test)]
mod digest_tests {
    use super::{AdtFactsInput, AdtFactsRefusal, AdtLang, Alloc, Arity, ImpliedInput, ImpliedRefusal, LaidError, Region, tc};
    use tc::region_facts::{RegionsUnread, UnreadWhy};
    use tc::regions::Count;

    struct NoNominal;

    impl Arity for NoNominal {
        fn adt_lifetimes(&self, _: tc::ItemKey) -> Count { Count::NotKnown }
        fn opaque_captures(&self, _: tc::ItemKey) -> Count { Count::NotKnown }
        fn alias_lifetimes(&self, _: tc::ItemKey, _: tc::Name) -> Count { Count::NotKnown }
        fn trait_lifetimes(&self, _: tc::ItemKey) -> Count { Count::NotKnown }
    }

    fn refused_read(nodes: &[tc::PNode], col: Result<&[Region], RegionsUnread>, bound: Option<Region>) -> u64 {
        let mut input = AdtFactsInput::new_in(Alloc::global());
        input.adt(1, AdtLang::Plain, 1, 0);
        let tys = tc::PTys::flat(nodes, &[]);
        let ty = tc::PTy(crate::must_ok(u32::try_from(nodes.len() - 1), "test node index"));
        match bound {
            Some(r) => input.declared_type(tys, &NoNominal, ty, col, r),
            None => input.field(tys, &NoNominal, ty, col),
        }
        assert!(input.laid.is_empty());
        let table = input.solve();
        let (variance, outlives) = table.refused(1);
        assert_eq!(variance.is_some(), bound.is_none());
        assert!(outlives.is_some());
        let (_, digest) = crate::must_some(table.reads().next(), "refused ADT read");
        digest
    }

    #[test]
    fn explicit_outlives_refusal_hashes_the_record_version() {
        let read = |found: u32| {
            let mut input = AdtFactsInput::new_in(Alloc::global());
            input.adt(1, AdtLang::Plain, 0, 0);
            input.outlives_refused(AdtFactsRefusal::Regions(RegionsUnread {
                item: tc::ItemKey(1),
                why: UnreadWhy::RecordForm { found },
            }));
            let table = input.solve();
            let (_, digest) = crate::must_some(table.reads().next(), "outlives refusal read");
            digest
        };
        assert_ne!(read(1), read(2));
    }

    #[test]
    fn unread_field_and_bound_hash_subject_target_and_reason() {
        let nodes = [tc::PNode::Bool];
        let unread = Err(RegionsUnread { item: tc::ItemKey(1), why: UnreadWhy::NoHead });
        let field = refused_read(&nodes, unread, None);
        assert_ne!(field, refused_read(&[tc::PNode::Char], unread, None));
        assert_eq!(field, refused_read(&[tc::PNode::Char, tc::PNode::Bool], unread, None));
        let refused = Err(RegionsUnread { item: tc::ItemKey(1), why: UnreadWhy::HeadRefused });
        assert_ne!(field, refused_read(&nodes, refused, None));
        let bound = refused_read(&nodes, unread, Some(Region::Static));
        assert_ne!(field, bound);
        assert_ne!(bound, refused_read(&nodes, unread, Some(Region::Param(0))));
    }

    #[test]
    fn failed_layout_hashes_column_and_nested_subject_before_rollback() {
        let nodes = [tc::PNode::Bool, tc::PNode::Slice(tc::PTy(0))];
        let other = [tc::PNode::Char, tc::PNode::Slice(tc::PTy(0))];
        let col = [Region::Static];
        let field = refused_read(&nodes, Ok(&col), None);
        assert_ne!(field, refused_read(&other, Ok(&col), None));
        assert_ne!(field, refused_read(&nodes, Ok(&[Region::Param(0)]), None));
        let implied = |nodes: &[tc::PNode]| {
            let mut input = ImpliedInput::new_in(Alloc::global());
            input.piece(1, tc::PTys::flat(nodes, &[]), &NoNominal, tc::PTy(1), &col);
            assert!(matches!(input.refused, Some(ImpliedRefusal::Laid(LaidError::Column { .. }))));
            let (_, digest) = crate::must_some(input.reads().next(), "implied bound read");
            digest
        };
        assert_ne!(implied(&nodes), implied(&other));
    }
}
