//! The request's variables and the configurations it allows.
//!
//! A variable is a boolean with a name: `feature:<package>/<feature>`, `cfg:<name>` or
//! `cfg:<name>="<value>"`. The space orders them by name, so two requests that share variables
//! order them alike, and gives each a [`VarKey`], the first 64 bits of BLAKE3's key derivation of
//! its name: what anything stored names a variable by (rule 25), never its place in one request.
//!
//! The targets are not a variable (the crate doc says why): each target's atoms are variables
//! of kind [`VarKind::TargetAtom`], and [`Space::valid_in`] holds the disjunction over the
//! targets of each one's full cube over all target atoms, so exactly the request's targets are
//! configurations. Cargo's feature implications (`a = ["b"]`) are `a -> b` in `valid` too.

#![blaze::sans_io]

use core::cmp::Ordering;
use core::fmt;
use core::marker::PhantomData;

use blaze_int::{Int, idx};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Arena, DropWith, LinearGuard, planted::Planted, replace_linear};

use crate::append;
use crate::bdd::{Cond, PlantedBdd, Var};
use crate::error::{CondError, SpaceError};
use crate::plant::CondPlant;

/// The derivation context of a variable's key.
const KEY_CONTEXT: &str = "blaze-cond cfg variable key 1";

/// A variable's stable identity: the first 64 bits of BLAKE3's key derivation of its name. What
/// a portable condition names a variable by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct VarKey(pub u64);

impl VarKey {
    /// The key of a variable named `name` (`feature:tokio/rt`, `cfg:unix`).
    pub fn of(name: &[u8]) -> VarKey {
        VarKey::of_parts(&[name])
    }

    /// The key of the name that is `parts` end to end (BLAKE3's derivation streams, so this is
    /// [`VarKey::of`] of the concatenation).
    pub fn of_parts(parts: &[&[u8]]) -> VarKey {
        let mut h = blaze_blake3::Hasher::new_derive_key(KEY_CONTEXT);
        for p in parts {
            h.update(p);
        }
        let [a, b, c, d, e, f, g, h, ..] = h.finalize();
        VarKey(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
    }
}

/// What a variable stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum VarKind {
    /// A package's feature.
    Feature,
    /// A switch of the build: `test`, `debug_assertions`, a `--cfg`.
    Switch,
    /// An atom a target sets or not: `unix`, `target_os = "linux"`.
    TargetAtom,
}

/// A cfg atom: `name`, or `name = "value"`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Atom<'s> {
    pub name: &'s str,
    pub value: Option<&'s str>,
}

impl<'s> Atom<'s> {
    pub const fn flag(name: &'s str) -> Atom<'s> {
        Atom { name, value: None }
    }

    pub const fn pair(name: &'s str, value: &'s str) -> Atom<'s> {
        Atom { name, value: Some(value) }
    }
}

/// A name's bytes, in parts, so a lookup builds no string.
#[derive(Clone, Copy)]
pub(crate) struct NameParts<'s> {
    parts: [&'s [u8]; 5],
}

impl<'s> NameParts<'s> {
    pub(crate) fn feature(package: &'s str, feature: &'s str) -> NameParts<'s> {
        NameParts { parts: [b"feature:", package.as_bytes(), b"/", feature.as_bytes(), b""] }
    }

    pub(crate) fn atom(atom: Atom<'s>) -> NameParts<'s> {
        match atom.value {
            None => NameParts { parts: [b"cfg:", atom.name.as_bytes(), b"", b"", b""] },
            Some(v) => NameParts { parts: [b"cfg:", atom.name.as_bytes(), b"=\"", v.as_bytes(), b"\""] },
        }
    }

    /// The key of the name these parts spell.
    pub(crate) fn key(&self) -> VarKey {
        VarKey::of_parts(&self.parts)
    }

    /// The parts against `name`, as the concatenation would compare.
    fn cmp(&self, name: &[u8]) -> Ordering {
        let mut rest = name;
        for part in self.parts {
            let (Some(prefix), Some(tail)) = (rest.get(..part.len()), rest.get(part.len()..)) else {
                return part.cmp(rest);
            };
            match part.cmp(prefix) {
                Ordering::Equal => {}
                order @ (Ordering::Less | Ordering::Greater) => return order,
            }
            rest = tail;
        }
        if rest.is_empty() { Ordering::Equal } else { Ordering::Less }
    }
}

/// A range of a table as two `u32`s: `Copy`, so a finished table of them is a slice in the
/// arena (`core::ops::Range` is not `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Span {
    start: u32,
    end: u32,
}

impl Span {
    fn bytes(self, pool: &[u8]) -> Option<&[u8]> {
        pool.get(idx(self.start)..idx(self.end))
    }
}

#[derive(Clone, Copy)]
struct Entry {
    name: Span,
    kind: VarKind,
    original: u32,
}

/// Builds a [`Space`]: declare the targets, features, implications and switches, then
/// [`build`](SpaceBuilder::build). It stores no allocator: every declaration that may grow a
/// table takes the arena first, the one the space will live in.
pub struct SpaceBuilder<'a> {
    arena: PhantomData<Arena<'a>>,
    pool: CompactVec<u8>,
    entries: CompactVec<Entry>,
    /// Each target: its name and its atoms' entries (a range of `target_atoms`).
    targets: CompactVec<(Span, Span)>,
    target_atoms: CompactVec<u32>,
    implications: CompactVec<(u32, u32)>,
}

// The builder may be abandoned after any declaration. Its Copy rows belong to
// the supplying arenas, which reclaim all blocks together on reset.
impl Drop for SpaceBuilder<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.pool, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.entries, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.targets, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.target_atoms, CompactVec::new()).drop_in_bump();
        replace_linear(&mut self.implications, CompactVec::new()).drop_in_bump();
    }
}

impl<'a> SpaceBuilder<'a> {
    pub const fn new() -> SpaceBuilder<'a> {
        SpaceBuilder {
            arena: PhantomData,
            pool: CompactVec::new(),
            entries: CompactVec::new(),
            targets: CompactVec::new(),
            target_atoms: CompactVec::new(),
            implications: CompactVec::new(),
        }
    }

    fn text(&mut self, parts: &[&[u8]]) -> Result<Span, SpaceError> using alloc: Alloc<'_> {
        let start = self.pool.len();
        for p in parts {
            append(&mut self.pool, p)?;
        }
        let end = self.pool.len();
        let start32 = u32::try_from(start).map_err(|_| SpaceError::NameTooLong { len: end - start })?;
        let end32 = u32::try_from(end).map_err(|_| SpaceError::NameTooLong { len: end - start })?;
        Ok(Span { start: start32, end: end32 })
    }

    fn entry(&mut self, parts: NameParts<'_>, kind: VarKind) -> Result<u32, SpaceError> using alloc: Alloc<'_> {
        let name = self.text(&parts.parts)?;
        let at = self.entries.len();
        let original = u32::try_from(at).map_err(|_| SpaceError::TooManyVars { vars: at })?;
        append(&mut self.entries, &[Entry { name, kind, original }])?;
        Ok(original)
    }

    /// A target and the atoms it sets (every other target atom is unset under it).
    pub fn target(&mut self, arena: Arena<'a>, name: &str, atoms: &[Atom<'_>]) -> Result<(), SpaceError> {
        with alloc = arena.alloc() {
            let name = self.text(&[name.as_bytes()])?;
            let start = self.target_atoms.len();
            for &atom in atoms {
                let e = self.entry(NameParts::atom(atom), VarKind::TargetAtom)?;
                append(&mut self.target_atoms, &[e])?;
            }
            let end = self.target_atoms.len();
            let range = Span { start: start.narrow_or_stop::<u32>(), end: end.narrow_or_stop::<u32>() };
            append(&mut self.targets, &[(name, range)])?;
        }
        Ok(())
    }

    /// A package's feature.
    pub fn feature(&mut self, arena: Arena<'a>, package: &str, feature: &str) -> Result<(), SpaceError> {
        with alloc = arena.alloc() { self.entry(NameParts::feature(package, feature), VarKind::Feature).map(|_| ()) }
    }

    /// `a` implies `b` (`[features] a = ["b"]`, or `a = ["dep/b"]` across packages); both are
    /// declared as features.
    pub fn implies(&mut self, arena: Arena<'a>, a: (&str, &str), b: (&str, &str)) -> Result<(), SpaceError> {
        with alloc = arena.alloc() {
            let ea = self.entry(NameParts::feature(a.0, a.1), VarKind::Feature)?;
            let eb = self.entry(NameParts::feature(b.0, b.1), VarKind::Feature)?;
            append(&mut self.implications, &[(ea, eb)]).map_err(SpaceError::Alloc)
        }
    }

    /// A switch of the build: `test`, `debug_assertions`, a `--cfg name` or `--cfg name="v"`.
    pub fn switch(&mut self, arena: Arena<'a>, atom: Atom<'_>) -> Result<(), SpaceError> {
        with alloc = arena.alloc() { self.entry(NameParts::atom(atom), VarKind::Switch).map(|_| ()) }
    }

    /// The space: the variables sorted by name, one per distinct name, each keyed. Its tables
    /// are finished slices in `arena`; the builder's own scratch stays there unread.
    pub fn build(self, arena: Arena<'a>) -> Result<Space<'a>, SpaceError> {
        let mut builder = self;
        let pool = builder.pool.as_slice();
        let entries = builder.entries.as_mut_slice();
        // Keep declaration numbers on the rows, so sorting and compacting need no index table.
        entries.sort_unstable_by(|a, b| {
            a.name.bytes(pool).cmp(&b.name.bytes(pool)).then(a.original.cmp(&b.original))
        });
        let var_of = arena.try_put_iter(core::iter::repeat_n(0u16, entries.len()))?;
        let mut count = 0usize;
        let mut previous: Option<(&[u8], VarKind)> = None;
        for i in 0..entries.len() {
            let entry = *entries.get(i).ok_or(SpaceError::TooManyVars { vars: i })?;
            let name = entry.name.bytes(pool).ok_or(SpaceError::NameTooLong { len: idx(entry.name.end) })?;
            if let Some((_, kind)) = previous.filter(|&(last, _)| last == name) {
                if kind != entry.kind {
                    return Err(SpaceError::KindConflict { at: count - 1 });
                }
            } else {
                if count >= usize::from(crate::MOST_VARS) {
                    return Err(SpaceError::TooManyVars { vars: count + 1 });
                }
                *entries.get_mut(count).ok_or(SpaceError::TooManyVars { vars: count })? = entry;
                previous = Some((name, entry.kind));
                count += 1;
            }
            let e = idx(entry.original);
            *var_of.get_mut(e).ok_or(SpaceError::TooManyVars { vars: e })? = (count - 1).narrow_or_stop::<u16>();
        }
        // The preceding pass checked each span against this immutable pool.
        let vars = arena.try_put_iter(entries.iter().take(count).map(|entry| {
            let name = entry.name.bytes(pool).unwrap_or_default();
            VarInfo { name: entry.name, kind: entry.kind, key: VarKey::of(name) }
        }))?;
        // Keys, for import; two names with one key are refused (rule 21).
        let by_key = arena.try_put_iter(vars.iter().enumerate().map(|(i, v)| (v.key, i.narrow_or_stop::<u16>())))?;
        by_key.sort_unstable();
        for (&(ka, a), &(kb, b)) in by_key.iter().zip(by_key.iter().skip(1)) {
            if ka == kb {
                return Err(SpaceError::KeyCollision { a: usize::from(a), b: usize::from(b) });
            }
        }
        // Sort indices to find the earliest repeated target without reordering declarations.
        let targets = arena.try_put_slice(builder.targets.as_slice())?;
        let order = arena.try_put_iter(0..targets.len())?;
        let target_name = |i: usize| targets.get(i).and_then(|(span, _)| span.bytes(pool));
        order.sort_unstable_by(|&a, &b| target_name(a).cmp(&target_name(b)).then(a.cmp(&b)));
        if let Some(at) = order.iter().zip(order.iter().skip(1))
            .filter_map(|(&a, &b)| (target_name(a) == target_name(b)).then_some(b))
            .min()
        {
            return Err(SpaceError::DuplicateTarget { at });
        }
        // Compact sorted, distinct atoms toward the front. Each output range ends
        // no later than its input, so subsequent targets still see their original rows.
        let variable = |e: u32| var_of.get(idx(e)).copied().ok_or(SpaceError::TooManyVars { vars: idx(e) });
        let cubes = arena.try_put_iter(core::iter::repeat_n(0u16, builder.target_atoms.len()))?;
        for (atom, &e) in cubes.iter_mut().zip(builder.target_atoms.iter()) {
            *atom = variable(e)?;
        }
        let mut keep = 0usize;
        for (_, atoms) in targets.iter_mut() {
            let start = keep;
            let range = idx(atoms.start)..idx(atoms.end);
            cubes.get_mut(range.clone()).ok_or(SpaceError::TooManyVars { vars: range.end })?.sort_unstable();
            let mut last = None;
            for i in range {
                let &atom = cubes.get(i).ok_or(SpaceError::TooManyVars { vars: i })?;
                if last != Some(atom) {
                    *cubes.get_mut(keep).ok_or(SpaceError::TooManyVars { vars: keep })? = atom;
                    last = Some(atom);
                    keep += 1;
                }
            }
            *atoms = Span { start: start.narrow_or_stop::<u32>(), end: keep.narrow_or_stop::<u32>() };
        }
        let implications = arena.try_put_iter(core::iter::repeat_n((0u16, 0u16), builder.implications.len()))?;
        for (pair, &(a, b)) in implications.iter_mut().zip(builder.implications.iter()) {
            *pair = (variable(a)?, variable(b)?);
        }
        implications.sort_unstable();
        Ok(Space {
            pool: arena.try_put_slice(pool)?,
            vars,
            by_key,
            targets,
            cubes: cubes.get(..keep).ok_or(SpaceError::TooManyVars { vars: keep })?,
            implications,
        })
    }
}

impl Default for SpaceBuilder<'_> {
    fn default() -> Self {
        SpaceBuilder::new()
    }
}

#[derive(Clone, Copy)]
struct VarInfo {
    name: Span,
    kind: VarKind,
    key: VarKey,
}

/// A request's variables, in their stable order, and the configurations it allows: finished
/// tables in the arena it was built in.
#[derive(Clone, Copy)]
pub struct Space<'a> {
    pool: &'a [u8],
    vars: &'a [VarInfo],
    by_key: &'a [(VarKey, u16)],
    /// Each target's name and its set atoms (a range of `cubes`, sorted variables).
    targets: &'a [(Span, Span)],
    cubes: &'a [u16],
    implications: &'a [(u16, u16)],
}

impl Space<'_> {
    /// How many variables.
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    pub fn targets(&self) -> usize {
        self.targets.len()
    }

    /// A variable's name, or the empty string for an out-of-space index.
    pub fn name(&self, var: Var) -> &str {
        let Some(info) = self.vars.get(usize::from(var.index())) else { return "" };
        let Some(bytes) = info.name.bytes(self.pool) else { return "" };
        core::str::from_utf8(bytes).unwrap_or("")
    }

    /// Out-of-space indices are treated as unset switches.
    pub fn kind(&self, var: Var) -> VarKind {
        self.vars.get(usize::from(var.index())).map_or(VarKind::Switch, |v| v.kind)
    }

    /// Out-of-space indices use the key of the empty name.
    pub fn key(&self, var: Var) -> VarKey {
        self.vars.get(usize::from(var.index())).map_or_else(|| VarKey::of(b""), |v| v.key)
    }

    /// The variable of a key, if the space holds it.
    pub fn by_key(&self, key: VarKey) -> Option<Var> {
        let Ok(at) = self.by_key.binary_search_by_key(&key, |(k, _)| *k) else { return None };
        Some(Var::new(self.by_key.get(at)?.1))
    }

    fn find(&self, parts: NameParts<'_>) -> Option<Var> {
        self.vars
            .binary_search_by(|v| v.name.bytes(self.pool).map_or(Ordering::Less, |name| parts.cmp(name).reverse()))
            .ok()
            .map(|at| Var::new(at.narrow_or_stop::<u16>()))
    }

    /// The variable of a cfg atom (`unix`, `target_os = "linux"`, `test`), if the space holds
    /// it. `feature = "x"` is a feature of `package`.
    pub fn atom(&self, package: &str, atom: Atom<'_>) -> Option<Var> {
        if let ("feature", Some(feature)) = (atom.name, atom.value) {
            self.feature(package, feature)
        } else {
            self.find(NameParts::atom(atom))
        }
    }

    /// A package's feature, if the space holds it.
    pub fn feature(&self, package: &str, feature: &str) -> Option<Var> {
        self.find(NameParts::feature(package, feature))
    }

    /// The configurations the request allows, in `bdd`: one of its targets (each a full cube
    /// over the target atoms), every implication between features. `TRUE` with no targets and
    /// no implications.
    pub fn valid_in<'b>(&self, arena: Arena<'b>, bdd: &mut PlantedBdd<'b, impl Planted<CondPlant>>) -> Result<Cond, CondError> {
        let alloc = arena.alloc();
        let mut atoms = LinearGuard::new(CompactVec::<u16>::new(), move |v: CompactVec<u16>| v.drop_with(alloc));
        with alloc = alloc {
            for (i, v) in self.vars.iter().enumerate() {
                if v.kind == VarKind::TargetAtom {
                    atoms.try_push(i.narrow_or_stop::<u16>()).map_err(|r| CondError::Alloc(r.why))?;
                }
            }
        }
        let mut targets = if self.targets.is_empty() { Cond::TRUE } else { Cond::FALSE };
        for (_, set) in self.targets.iter() {
            let set = self.cubes.get(idx(set.start)..idx(set.end))
                .ok_or(CondError::MalformedExpr { at: idx(set.start) })?;
            // The cube from the last variable up: one node per target atom.
            let mut cube = Cond::TRUE;
            for &v in atoms.iter().rev() {
                cube = if set.binary_search(&v).is_ok() {
                    bdd.mk(arena, v, Cond::FALSE, cube)?
                } else {
                    bdd.mk(arena, v, cube, Cond::FALSE)?
                };
            }
            targets = bdd.or(arena, targets, cube)?;
        }
        // Construct suffixes first, sharing their nodes. Joining the target
        // diagram for each implication would rebuild its entire prefix.
        let mut valid = Cond::TRUE;
        for &(a, b) in self.implications.iter().rev() {
            let a = bdd.var(arena, Var::new(a))?;
            let b = bdd.var(arena, Var::new(b))?;
            let imp = bdd.or(arena, a.not(), b)?;
            valid = bdd.and(arena, valid, imp)?;
        }
        bdd.and(arena, targets, valid)
    }

    /// The target a full witness names: the one whose set atoms are exactly the witness's set
    /// target atoms (an atom not in the witness is unset). Contradictory
    /// assignments or out-of-space variables cannot name a target.
    pub fn target_of(&self, witness: &[(Var, bool)]) -> Option<&str> {
        if self.targets.is_empty() {
            return None;
        }
        // Mark every positive assignment, then check negatives against it.
        // Only target atoms contribute to the comparison with each row.
        let mut set = [0u64; 1024];
        let mut count = 0;
        for &(var, on) in witness {
            let i = usize::from(var.index());
            let kind = self.vars.get(i)?.kind;
            if on {
                let bit = 1u64 << (i % 64);
                let word = set.get_mut(i / 64)?;
                if *word & bit == 0 && kind == VarKind::TargetAtom {
                    count += 1;
                }
                *word |= bit;
            }
        }
        for &(var, on) in witness {
            let i = usize::from(var.index());
            if !on && *set.get(i / 64)? & (1u64 << (i % 64)) != 0 {
                return None;
            }
        }
        self.targets.iter().find_map(|(name, atoms)| {
            let atoms = self.cubes.get(idx(atoms.start)..idx(atoms.end))?;
            let matches = atoms.len() == count && atoms.iter().all(|&v| {
                set.get(usize::from(v / 64)).is_some_and(|&word| word & (1u64 << (v % 64)) != 0)
            });
            if !matches {
                return None;
            }
            let bytes = name.bytes(self.pool)?;
            match core::str::from_utf8(bytes) {
                Ok(target) => Some(target),
                Err(_) => None,
            }
        })
    }

    /// A witness as a finding's text: "feature `tokio/rt` on, `test` off, target
    /// aarch64-apple-darwin". Target atoms are named through the target.
    pub fn describe(&self, witness: &[(Var, bool)], out: &mut impl fmt::Write) -> fmt::Result {
        let mut first = true;
        for &(v, on) in witness {
            let (label, prefix) = match self.vars.get(usize::from(v.index())).ok_or(fmt::Error)?.kind {
                VarKind::Feature => ("feature ", "feature:"),
                VarKind::Switch => ("", "cfg:"),
                VarKind::TargetAtom => continue,
            };
            if !first {
                out.write_str(", ")?;
            }
            first = false;
            let name = self.name(v).strip_prefix(prefix).ok_or(fmt::Error)?;
            let state = if on { "on" } else { "off" };
            write!(out, "{label}`{name}` {state}")?;
        }
        if let Some(target) = self.target_of(witness) {
            if !first {
                out.write_str(", ")?;
            }
            write!(out, "target {target}")?;
        }
        Ok(())
    }
}
