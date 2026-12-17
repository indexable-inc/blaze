//! Conditions (drive.md, "One check covers every configuration"; bottom.md 11): `blaze check`
//! answers for every target, feature set and switch in one run.
//!
//! A [`Condition`] is a partial assignment of cfg variables: a target is one variable whose
//! value fixes every `target_*` atom; each package's `feature = "x"` is a boolean variable; `test`,
//! `debug_assertions` and each `--cfg` flag are booleans. Atoms of one variable are one choice,
//! so a variable has one value or none. A task runs under a condition; reading a variable the
//! condition does not fix answers `Need(Cfg(variable))`, and the machine re-enters it once per
//! value the request's [`Space`] still allows, each narrower ([`Space::fork`]). Its record is
//! stored with the condition it *read*, and a lookup takes a stored record whose condition the
//! asker's [`implies`](Condition::implies): the record that read nothing serves everyone.
//!
//! An item's conditions are capped at [`MOST_CONDITIONS`]: past it the answer is a typed
//! finding naming the item and the variables ([`ConditionError::OverCap`]), never a sample.
//!
//! Memory: a condition is [`MOST_ATOMS`] pairs inline, 66 bytes, `Copy`; no allocation.

use core::fmt;

/// A cfg variable, numbered by the request (targets first, then features per package, then
/// switches): an interned id within one request.
pub type Var = u16;
/// A variable's value: a target's index in the request's list, or 0/1 for a boolean.
pub type Value = u16;

/// The most variables one condition fixes.
pub const MOST_ATOMS: usize = 16;
/// The most conditions one item is checked under (bottom.md 11, bound 2).
pub const MOST_CONDITIONS: u32 = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ConditionError {
    /// More than [`MOST_ATOMS`] variables read by one item.
    TooManyAtoms { var: Var },
    /// A variable the space does not have.
    UnknownVar { var: Var },
    /// An item forked past [`MOST_CONDITIONS`]; `vars` are the variables it read.
    OverCap { conditions: u32, vars: Condition },
}

impl fmt::Display for ConditionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConditionError::TooManyAtoms { var } => {
                write!(f, "an item reads more than {MOST_ATOMS} cfg variables (at variable {var})")
            }
            ConditionError::UnknownVar { var } => write!(f, "cfg variable {var} is not in the request's space"),
            ConditionError::OverCap { conditions, vars } => {
                write!(f, "an item forks into {conditions} configurations, past {MOST_CONDITIONS} (bottom.md 11): it reads")?;
                for var in vars.vars() {
                    write!(f, " {var}")?;
                }
                Ok(())
            }
        }
    }
}

impl core::error::Error for ConditionError {}

/// A partial assignment, sorted by variable; unused pairs are zero so equal conditions are equal
/// bytes (rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Condition {
    len: u8,
    atoms: [(Var, Value); MOST_ATOMS],
}

impl Default for Condition {
    fn default() -> Condition {
        Condition::ANY
    }
}

impl Condition {
    /// Fixes nothing: every configuration the request allows.
    pub const ANY: Condition = Condition { len: 0, atoms: [(0, 0); MOST_ATOMS] };

    pub fn atoms(&self) -> &[(Var, Value)] {
        // The length is private and only grows when a free slot exists.
        self.atoms.get(..usize::from(self.len)).unwrap_or(&[])
    }

    /// The variables fixed, in order (`OverCap`'s list).
    pub fn vars(&self) -> impl Iterator<Item = Var> + '_ {
        self.atoms().iter().map(|(var, _)| *var)
    }

    pub fn get(&self, var: Var) -> Option<Value> {
        let atoms = self.atoms();
        match atoms.binary_search_by_key(&var, |(v, _)| *v) {
            Ok(at) => atoms.get(at).map(|atom| atom.1),
            Err(_) => None,
        }
    }

    /// This condition with `var` fixed at `value`; `None` if it fixes `var` otherwise.
    pub fn with(&self, var: Var, value: Value) -> Result<Option<Condition>, ConditionError> {
        let atoms = self.atoms();
        match atoms.binary_search_by_key(&var, |(v, _)| *v) {
            Ok(at) => Ok((atoms.get(at) == Some(&(var, value))).then_some(*self)),
            Err(at) => {
                let full = ConditionError::TooManyAtoms { var };
                let mut next = *self;
                next.len = self.len.checked_add(1).ok_or(full)?;
                let used = next.atoms.get_mut(..usize::from(next.len)).ok_or(full)?;
                let tail = used.get_mut(at..).ok_or(full)?;
                tail.rotate_right(1);
                *tail.first_mut().ok_or(full)? = (var, value);
                Ok(Some(next))
            }
        }
    }

    /// Every configuration this admits, `other` admits: this fixes each atom `other` does.
    pub fn implies(&self, other: &Condition) -> bool {
        other.atoms().iter().all(|(var, value)| self.get(*var) == Some(*value))
    }

    /// Both at once; `None` if they disagree on a variable.
    pub fn and(&self, other: &Condition) -> Result<Option<Condition>, ConditionError> {
        // A new variable can sort before a conflict. Only compatible unions need to fit.
        for (var, value) in other.atoms() {
            if matches!(self.get(*var), Some(current) if current != *value) {
                return Ok(None);
            }
        }
        let mut out = *self;
        for (var, value) in other.atoms() {
            match out.with(*var, *value)? {
                Some(next) => out = next,
                None => return Ok(None),
            }
        }
        Ok(Some(out))
    }
}

/// The configurations a request allows: how many values each variable has, and the feature
/// dependencies as boolean implications (`a = 1` needs `b = 1`), transitively closed by the
/// caller ([`Space::closed`] checks) so a pairwise test is exact.
#[derive(Clone, Copy, Debug)]
pub struct Space<'a> {
    pub values: &'a [u16],
    pub implications: &'a [(Var, Var)],
}

/// The rule a finding of [`ConditionError::OverCap`] carries (rule 81: a finding has no level;
/// `Config::is_error` says it fails a `run`).
pub const OVER_CAP_RULE: u16 = 0xC0F6;

impl Space<'static> {
    /// No variables: one configuration, every job under [`Condition::ANY`].
    pub const NONE: Space<'static> = Space { values: &[], implications: &[] };
}

impl Space<'_> {
    /// How many configurations a job under `condition` that forks on `var` spans at most: the
    /// product of the value counts of every variable it then fixes. A function of the path
    /// alone, so the cap ([`MOST_CONDITIONS`]) refuses the same node in every order the jobs
    /// settle in (rule 25), never the one that happened to fork last.
    pub fn span(&self, condition: &Condition, var: Var) -> u32 {
        let count = |v: Var| self.values.get(usize::from(v)).map_or(1, |&n| u32::from(n).max(1));
        let fixed = condition.vars().filter(|v| *v != var).fold(1u32, |n, v| n.saturating_mul(count(v)));
        fixed.saturating_mul(count(var))
    }

    /// Whether some configuration the space allows satisfies `condition`. Exact when the
    /// implications are closed: setting each unfixed boolean to 1 only where an implication from
    /// a fixed 1 forces it satisfies every other implication.
    pub fn allows(&self, condition: &Condition) -> bool {
        // The two masks reject impossible conflicts without a binary search.
        // A hit must still match the full variable, including bits above bit 5.
        let mut ones = 0u64;
        let mut zeros = 0u64;
        for &(var, value) in condition.atoms() {
            if !matches!(self.values.get(usize::from(var)), Some(&n) if value < n) {
                return false;
            }
            let bit = 1u64 << (var & 63);
            if value == 1 {
                ones |= bit;
            } else if value == 0 {
                zeros |= bit;
            }
        }
        if ones == 0 || zeros == 0 {
            return true;
        }
        !self.implications.iter().any(|&(a, b)| {
            ((ones >> (a & 63)) & (zeros >> (b & 63)) & 1) != 0
                && condition.get(a) == Some(1)
                && condition.get(b) == Some(0)
        })
    }

    /// Whether the implications are closed: `a -> b` and `b -> c` give `a -> c`.
    pub fn closed(&self) -> bool {
        let imps = self.implications;
        if imps.len() <= 1 {
            return true;
        }
        // Fast path when `implications` is sorted (the standard canonical order): group by `a`,
        // binary-search `b`'s outgoing slice, and merge-check that every `c != a` in `b`'s slice
        // is present in `a`'s slice.
        if imps.iter().zip(imps.iter().skip(1)).all(|(left, right)| left <= right) {
            let mut rest = imps;
            while let Some(&(a, _)) = rest.first() {
                let count = rest.iter().take_while(|edge| edge.0 == a).count();
                let Some(a_edges) = rest.get(..count) else { return false };
                for &(_, b) in a_edges {
                    let start = imps.partition_point(|edge| edge.0 < b);
                    let Some(outgoing) = imps.get(start..) else { return false };
                    let mut edges = a_edges.iter().peekable();
                    for &(_, c) in outgoing.iter().take_while(|edge| edge.0 == b) {
                        if c != a {
                            while matches!(edges.peek(), Some(edge) if edge.1 < c) {
                                edges.next();
                            }
                            if !matches!(edges.peek(), Some(edge) if edge.1 == c) {
                                return false;
                            }
                        }
                    }
                }
                let Some(next) = rest.get(count..) else { return false };
                rest = next;
            }
            return true;
        }
        // Unsorted fallback: preserve exact semantics for arbitrary caller slices.
        imps.iter().all(|(a, b)| {
            imps.iter().filter(|(b2, _)| b2 == b).all(|(_, c)| a == c || imps.contains(&(*a, *c)))
        })
    }

    /// The narrower conditions a task re-entered on `Need(Cfg(var))` runs under: one per value
    /// of `var` the space still allows under `condition`, in value order.
    pub fn fork(&self, condition: &Condition, var: Var) -> Result<impl Iterator<Item = Condition> + '_, ConditionError> {
        let count = *self.values.get(usize::from(var)).ok_or(ConditionError::UnknownVar { var })?;
        // Reserve the atom once so every branch can be emitted infallibly.
        let fixed = condition.get(var);
        let Some(template) = condition.with(var, fixed.unwrap_or(0))? else {
            return Err(ConditionError::UnknownVar { var });
        };
        let slot = template.atoms().iter().position(|atom| atom.0 == var)
            .ok_or(ConditionError::UnknownVar { var })?;
        Ok((0..count).filter_map(move |value| {
            if matches!(fixed, Some(current) if current != value) {
                return None;
            }
            let mut next = template;
            next.atoms.get_mut(slot)?.1 = value;
            self.allows(&next).then_some(next)
        }))
    }
}

#[cfg(test)]
mod model {
    //! The model (rule 64): items read cfg variables (which ones may depend on the values read)
    //! and use earlier items' results. Checked once under the whole space, forking on each
    //! unfixed read and storing each record under what it read, the findings must equal the
    //! union of checking every full configuration separately.

    use std::collections::{BTreeMap, BTreeSet};
    use std::format;
    use std::string::String;
    use std::vec::Vec;

    use blaze_sim::{Broke, Config as SimConfig, Tape, check, control};

    use super::{Condition, ConditionError, MOST_CONDITIONS, Space, Value, Var};

    /// The bug this test plants to show its oracle catches it.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Plant {
        None,
        /// A record is stored under the condition its job began at, not the one it read: an
        /// asker that does not imply what it read is served it.
        RanUnderCondition,
    }

    #[derive(Clone, Copy, Debug)]
    enum Step {
        Atom(Var),
        Use(usize),
        /// Skip the next step when the result so far is odd: which variables are read depends
        /// on the values read.
        SkipIfOdd,
    }

    struct World {
        values: Vec<u16>,
        implications: Vec<(Var, Var)>,
        items: Vec<Vec<Step>>,
    }

    fn mix(h: u64, x: u64) -> u64 {
        blaze_hash::Fnv1a64::from_state(h).word(x.wrapping_add(1)).get()
    }

    fn draw(tape: &Tape) -> World {
        let targets = 1 + u16::try_from(tape.index(3, "targets")).expect("under three targets");
        let features = tape.index(4, "features");
        let mut values = Vec::from([targets]);
        values.extend((0..features).map(|_| 2));
        values.push(2); // `test`
        let vars = values.len();
        let mut implications = Vec::new();
        for a in 1..=features {
            for b in a + 1..=features {
                if tape.one_in(3, "feature dependency") {
                    implications.push((Var::try_from(a).expect("feature"), Var::try_from(b).expect("feature")));
                }
            }
        }
        // Close them: a -> b -> c gives a -> c.
        loop {
            let more: Vec<(Var, Var)> = implications
                .iter()
                .flat_map(|(a, b)| implications.iter().filter(move |(b2, _)| b2 == b).map(move |(_, c)| (*a, *c)))
                .filter(|pair| !implications.contains(pair))
                .collect();
            if more.is_empty() {
                break;
            }
            implications.extend(more);
            implications.sort();
            implications.dedup();
        }
        let n = 1 + tape.index(6, "items");
        let items = (0..n)
            .map(|i| {
                (0..tape.index(5, "steps"))
                    .map(|_| match tape.index(if i == 0 { 2 } else { 3 }, "step") {
                        0 => Step::Atom(Var::try_from(tape.index(vars, "variable")).expect("variable")),
                        1 => Step::SkipIfOdd,
                        _ => Step::Use(tape.index(i, "used item")),
                    })
                    .collect()
            })
            .collect();
        World { values, implications, items }
    }

    fn space(world: &World) -> Space<'_> {
        Space { values: &world.values, implications: &world.implications }
    }

    /// The finding of a result: a third of results are findings.
    fn finding(h: u64) -> Option<u64> {
        (h % 3 == 0).then_some(h)
    }

    /// One full configuration, directly.
    fn eval(world: &World, item: usize, config: &[Value]) -> u64 {
        let mut h = u64::try_from(item).expect("item index");
        let mut skip = false;
        for step in &world.items[item] {
            if core::mem::take(&mut skip) {
                continue;
            }
            match *step {
                Step::Atom(var) => h = mix(h, u64::from(config[usize::from(var)])),
                Step::Use(j) => h = mix(h, eval(world, j, config)),
                Step::SkipIfOdd => skip = h % 2 == 1,
            }
        }
        h
    }

    enum Ran {
        Done { read: Condition, h: u64 },
        Need(Var),
    }

    type Records = BTreeMap<usize, Vec<(Condition, u64)>>;

    /// One entry of `item` under `under`, using the stored records of earlier items.
    fn run(world: &World, records: &Records, item: usize, under: &Condition) -> Result<Ran, Broke> {
        let harness = |e: ConditionError| Broke::Harness(format!("{e}"));
        let mut h = u64::try_from(item).expect("item index");
        let mut read = Condition::ANY;
        let mut skip = false;
        for step in &world.items[item] {
            if core::mem::take(&mut skip) {
                continue;
            }
            match *step {
                Step::Atom(var) => match under.get(var) {
                    Some(value) => {
                        read = read.with(var, value).map_err(harness)?.ok_or(Broke::Harness(String::from("read disagrees")))?;
                        h = mix(h, u64::from(value));
                    }
                    None => return Ok(Ran::Need(var)),
                },
                Step::Use(j) => {
                    let held = records.get(&j).map_or(&[][..], |r| r.as_slice());
                    match held.iter().find(|(cond, _)| under.implies(cond)) {
                        Some((cond, hj)) => {
                            read = read.and(cond).map_err(harness)?.ok_or(Broke::Harness(String::from("use disagrees")))?;
                            h = mix(h, *hj);
                        }
                        // No record the asker's condition implies: the asker forks on a
                        // variable a record of `j` fixes and it does not.
                        None => {
                            let var = held
                                .iter()
                                .flat_map(|(cond, _)| cond.atoms().iter().copied())
                                .find(|(var, _)| under.get(*var).is_none())
                                .map(|(var, _)| var)
                                .ok_or(Broke::Oracle(format!("item {j} has no record for {under:?}")))?;
                            return Ok(Ran::Need(var));
                        }
                    }
                }
                Step::SkipIfOdd => skip = h % 2 == 1,
            }
        }
        Ok(Ran::Done { read, h })
    }

    /// The whole space at once: each item from `ANY`, forked on each unfixed read.
    fn whole(world: &World, plant: Plant) -> Result<Records, Broke> {
        let space = space(world);
        let mut records = Records::new();
        for item in 0..world.items.len() {
            let mut queue = Vec::from([Condition::ANY]);
            let mut conditions = 1;
            while let Some(under) = queue.pop() {
                match run(world, &records, item, &under)? {
                    Ran::Done { read, h } => {
                        // The planted bug: stored under the condition the job began at, not
                        // what it read.
                        let stored = if plant == Plant::RanUnderCondition { Condition::ANY } else { read };
                        records.entry(item).or_default().push((stored, h));
                    }
                    Ran::Need(var) => {
                        let forks: Vec<Condition> =
                            space.fork(&under, var).map_err(|e| Broke::Harness(format!("{e}")))?.collect();
                        conditions = (conditions + u32::try_from(forks.len()).expect("fork count")).saturating_sub(1);
                        if conditions > MOST_CONDITIONS {
                            return Err(Broke::Harness(format!("{}", ConditionError::OverCap { conditions, vars: under })));
                        }
                        queue.extend(forks);
                    }
                }
            }
        }
        Ok(records)
    }

    fn configs(world: &World) -> Vec<Vec<Value>> {
        let space = space(world);
        let mut all: Vec<Vec<Value>> = Vec::from([Vec::new()]);
        for count in &world.values {
            all = all.into_iter().flat_map(|c| (0..*count).map(move |v| [c.as_slice(), &[v]].concat())).collect();
        }
        all.into_iter()
            .filter(|c| {
                let mut cond = Condition::ANY;
                for (var, value) in c.iter().enumerate() {
                    cond = cond.with(Var::try_from(var).expect("variable"), *value).ok().flatten().unwrap_or(cond);
                }
                space.allows(&cond)
            })
            .collect()
    }

    fn whole_equals_each(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let world = draw(tape);
        let records = whole(&world, plant)?;
        let mut each = BTreeSet::new();
        let mut once = BTreeSet::new();
        for (at, config) in configs(&world).iter().enumerate() {
            let mut full = Condition::ANY;
            for (var, value) in config.iter().enumerate() {
                let var = Var::try_from(var).expect("variable");
                full = full.with(var, *value).ok().flatten().ok_or(Broke::Harness(String::from("config")))?;
            }
            for item in 0..world.items.len() {
                if let Some(f) = finding(eval(&world, item, config)) {
                    each.insert((at, item, f));
                }
                for (cond, h) in records.get(&item).map_or(&[][..], |r| r.as_slice()) {
                    if let (true, Some(f)) = (full.implies(cond), finding(*h)) {
                        once.insert((at, item, f));
                    }
                }
            }
        }
        match each == once {
            true => Ok(()),
            false => Err(Broke::Oracle(format!(
                "checking the whole space found {} findings, each configuration {}: they differ",
                once.len(),
                each.len()
            ))),
        }
    }

    #[test]
    fn the_whole_space_equals_each_configuration() {
        check(SimConfig::cases(500), |tape| whole_equals_each(tape, Plant::None));
    }

    #[test]
    fn control_a_record_stored_under_its_start_condition_is_caught() {
        control(SimConfig::cases(4000), Plant::None, Plant::RanUnderCondition, "they differ", whole_equals_each);
    }

    #[test]
    fn a_condition_is_sorted_and_implies_its_parts() {
        let a = Condition::ANY.with(3, 1).unwrap().unwrap().with(1, 0).unwrap().unwrap();
        assert_eq!(a.atoms(), &[(1, 0), (3, 1)]);
        assert!(a.implies(&Condition::ANY.with(3, 1).unwrap().unwrap()));
        assert!(!Condition::ANY.implies(&a));
        assert_eq!(a.with(1, 1).unwrap(), None);
    }

    #[test]
    fn conjunction_detects_conflicts_before_the_atom_limit_in_either_order() {
        let mut a = Condition::ANY;
        for var in 1u16..=16 {
            a = a.with(var, 1).unwrap().unwrap();
        }
        let b = Condition::ANY.with(0, 1).unwrap().unwrap().with(16, 0).unwrap().unwrap();
        assert_eq!(a.and(&b), Ok(None));
        assert_eq!(b.and(&a), Ok(None));
    }

    #[test]
    fn compatible_conjunction_counts_distinct_variables() {
        let mut a = Condition::ANY;
        for var in 1u16..=15 {
            a = a.with(var, 1).unwrap().unwrap();
        }
        let b = Condition::ANY.with(15, 1).unwrap().unwrap().with(16, 1).unwrap().unwrap();
        assert_eq!(a.and(&b), a.with(16, 1));
        let c = b.with(17, 1).unwrap().unwrap();
        assert_eq!(a.and(&c), Err(ConditionError::TooManyAtoms { var: 17 }));
    }

    #[test]
    fn fast_closed_and_allows_match_naive_for_small_and_large_vars() {
        // Chain 0 -> 1 -> 2, closed vs unclosed, sorted and unsorted.
        let values = [2u16; 320];
        let closed_sorted = [(0, 1), (0, 2), (1, 2), (260, 270), (260, 280), (270, 280)];
        let s = Space { values: &values, implications: &closed_sorted };
        assert!(s.closed());
        let ok = Condition::ANY.with(0, 1).unwrap().unwrap().with(2, 1).unwrap().unwrap();
        assert!(s.allows(&ok));
        let bad_small = Condition::ANY.with(0, 1).unwrap().unwrap().with(2, 0).unwrap().unwrap();
        assert!(!s.allows(&bad_small));
        let bad_large = Condition::ANY.with(260, 1).unwrap().unwrap().with(280, 0).unwrap().unwrap();
        assert!(!s.allows(&bad_large));
        let ok_large = Condition::ANY.with(260, 1).unwrap().unwrap().with(280, 1).unwrap().unwrap();
        assert!(s.allows(&ok_large));

        let unclosed_sorted = [(0, 1), (1, 2)];
        assert!(!Space { values: &values, implications: &unclosed_sorted }.closed());

        let unclosed_unsorted = [(1, 2), (0, 1)];
        assert!(!Space { values: &values, implications: &unclosed_unsorted }.closed());

        let closed_unsorted = [(1, 2), (0, 2), (0, 1)];
        assert!(Space { values: &values, implications: &closed_unsorted }.closed());
    }
}
