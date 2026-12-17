//! Rollback congruence closure over canonical postfix terms and goal keys.

#![blaze::sans_io]

use blaze_hash::Fnv1a64;
use blaze_hash::cap::Map;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};

use crate::{index, len64};
use crate::canon::{self, WordKind};
use crate::share::{MOST_KEY_WORDS, SOLVER_CODE_ID};

const GOAL: u16 = 256;
const CLAUSE: u16 = 257;
const ENV: u16 = 258;
// Internal tag outside the canonical word's one-byte tag space. Preserve order
// and shape by grouping consecutive operands at the same fanout on every read.
const OPERANDS: u16 = 259;
const FANOUT: usize = 8;
const NO_LINK: u32 = u32::MAX;

/// A node in a table epoch. IDs allocated after a checkpoint expire on rollback,
/// and previously canonical IDs may acquire different representatives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonTyId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CongruenceMark {
    len: usize,
    epoch: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CongruenceError {
    Malformed { at: usize },
    Limit,
    InvalidId(CanonTyId),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CongruencePlant {
    #[default]
    None,
    SkipCongruencePropagation,
}

#[derive(Clone, Copy)]
struct Span {
    start: u32,
    end: u32,
}

impl Span {
    fn new(start: usize, len: usize) -> Result<Self, CongruenceError> {
        let Ok(start) = u32::try_from(start) else { return Err(CongruenceError::Limit) };
        let Ok(len) = u32::try_from(len) else { return Err(CongruenceError::Limit) };
        let end = start.checked_add(len).ok_or(CongruenceError::Limit)?;
        Ok(Self { start, end })
    }

    fn range(self) -> core::ops::Range<usize> {
        index(self.start)..index(self.end)
    }
}

/// One operator and its contiguous immediate words and operands.
#[derive(Clone, Copy)]
struct ENode {
    hash: u64,
    payload: Span,
    children: Span,
    hash_next: u32,
    tag: u16,
    indexed: bool,
    queued: bool,
}

#[derive(Clone, Copy)]
struct UseList {
    first: u32,
    last: u32,
}

impl UseList {
    const EMPTY: Self = Self { first: NO_LINK, last: NO_LINK };
}

#[derive(Clone, Copy)]
struct UseEdge {
    parent: CanonTyId,
    next: u32,
}

#[derive(Clone, Copy)]
enum Undo {
    Insert,
    Signature { node: CanonTyId, old: Option<u64> },
    Union { winner: CanonTyId, loser: CanonTyId, uses: UseList, size: u32 },
}

#[derive(Clone, Copy)]
enum EqualityReason {
    Assumed,
    Proven(u32),
    Congruent,
}

#[derive(Clone, Copy)]
struct Equality {
    left: CanonTyId,
    right: CanonTyId,
    reason: EqualityReason,
}

struct ParentProof {
    equality: Equality,
    seen: bool,
}

/// The least concrete node determines the state of the whole subtree.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Groundness {
    NonGround,
    GroundWithAlias,
    Concrete,
}

#[derive(Clone, Copy)]
struct Parsed {
    id: CanonTyId,
    kind: WordKind,
    groundness: Groundness,
    projection_alias: bool,
    first_ty_var: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Parsed>() == 8);

#[derive(Clone, Copy)]
struct Form {
    root: Parsed,
    projection: Option<(Parsed, Parsed)>,
    hit: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Form>() == 28);

/// The representative forest uses union by size and deterministic ID tie-breaking.
/// A use list is spliced in constant time; only parents of the losing class need rehashing.
#[blaze::linear]
pub struct CongruenceTable {
    nodes: Vec<ENode>,
    parent: Vec<u32>,
    parent_proof: Vec<u32>,
    proofs: Vec<ParentProof>,
    size: Vec<u32>,
    payload: Vec<u32>,
    children: Vec<CanonTyId>,
    uses: Vec<UseList>,
    edges: Vec<UseEdge>,
    // Digest collisions are chained through nodes and compared by their full signature.
    hashcons: Map<u64, CanonTyId>,
    trail: Vec<Undo>,
    epoch: u64,
    parser: Vec<Parsed>,
    dirty: Vec<CanonTyId>,
    pending: Vec<Equality>,
    explaining: bool,
    explain_pending: Vec<u32>,
}

impl CongruenceTable {
    pub const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            parent: Vec::new(),
            parent_proof: Vec::new(),
            proofs: Vec::new(),
            size: Vec::new(),
            payload: Vec::new(),
            children: Vec::new(),
            uses: Vec::new(),
            edges: Vec::new(),
            hashcons: Map::new(),
            trail: Vec::new(),
            epoch: 0,
            parser: Vec::new(),
            dirty: Vec::new(),
            pending: Vec::new(),
            explaining: false,
            explain_pending: Vec::new(),
        }
    }

    /// Begin a new fact epoch. All prior IDs and checkpoint marks expire.
    pub fn clear(&mut self) using alloc: Alloc<'_> {
        let epoch = self.epoch.saturating_add(1);
        replace_linear(self, Self::new()).drop_with(alloc);
        self.epoch = epoch;
    }

    pub fn checkpoint(&self) -> CongruenceMark {
        CongruenceMark { len: self.trail.len(), epoch: self.epoch }
    }

    fn valid_mark(&self, mark: CongruenceMark) -> bool {
        self.epoch != u64::MAX && mark.epoch == self.epoch && mark.len <= self.trail.len()
    }

    pub(crate) fn merged_classes_since(
        &self,
        mark: CongruenceMark,
    ) -> impl Iterator<Item = (CanonTyId, CanonTyId)> + '_ {
        let start = if self.valid_mark(mark) { mark.len } else { self.trail.len() };
        self.trail.iter().skip(start).filter_map(|undo| match *undo {
            Undo::Union { winner, loser, .. } => Some((winner, loser)),
            Undo::Insert | Undo::Signature { .. } => None,
        })
    }

    /// Restore the forest, its indexed signatures and the use lists in reverse
    /// mutation order. The work is proportional to the recorded changes.
    /// A successful rollback expires every mark from the previous epoch.
    pub fn rollback(&mut self, mark: CongruenceMark) using alloc: Alloc<'_> {
        if !self.valid_mark(mark) {
            return;
        }
        self.epoch += 1;
        self.undo_to(mark.len);
    }

    // Failed parses never publish their temporary changes or invalidate caller marks.
    fn undo_to(&mut self, len: usize) using alloc: Alloc<'_> {
        for _ in len..self.trail.len() {
            let Some(undo) = self.trail.pop() else { break };
            match undo {
                Undo::Insert => self.undo_insert(),
                Undo::Signature { node, old } => {
                    let Some(entry) = self.nodes.get_mut(index(node.0)) else { return };
                    entry.queued = false;
                    self.remove_signature(node);
                    if let Some(hash) = old {
                        self.insert_signature(node, hash);
                    }
                }
                Undo::Union { winner, loser, uses, size } => {
                    let (Some(parent), Some(stamp), Some(count), Some(list)) = (
                        self.parent.get_mut(index(loser.0)),
                        self.parent_proof.get_mut(index(loser.0)),
                        self.size.get_mut(index(winner.0)),
                        self.uses.get_mut(index(winner.0)),
                    ) else { return };
                    if uses.last != NO_LINK {
                        let Some(edge) = self.edges.get_mut(index(uses.last)) else { return };
                        edge.next = NO_LINK;
                    }
                    *parent = loser.0;
                    *stamp = NO_LINK;
                    let _ = self.proofs.pop();
                    *count = size;
                    *list = uses;
                }
            }
        }
    }

    /// Out-of-range IDs stay invalid, so they cannot alias a live class.
    pub fn class_id(&self, id: CanonTyId) -> CanonTyId {
        let mut at = id.0;
        while let Some(&parent) = self.parent.get(index(at)) {
            if parent == at {
                break;
            }
            at = parent;
        }
        CanonTyId(at)
    }

    pub fn equiv(&self, a: CanonTyId, b: CanonTyId) -> bool {
        self.valid(a) && self.valid(b) && self.class_id(a) == self.class_id(b)
    }

    fn valid(&self, id: CanonTyId) -> bool {
        index(id.0) < self.nodes.len()
    }

    /// Intern exactly one canonical term, retaining the canonical ID of its class.
    pub fn intern_canon_term(
        &mut self,
        words: &[u32],
    ) -> Result<(CanonTyId, bool), CongruenceError> using alloc: Alloc<'_> {
        let form = self.read_term(words)?;
        Ok((self.class_id(form.root.id), form.hit))
    }

    /// Intern the solver's code ID, limit, mode, binders, elaborated environment and predicate.
    pub fn intern_canon_goal_key(
        &mut self,
        words: &[u32],
    ) -> Result<(CanonTyId, bool), CongruenceError> using alloc: Alloc<'_> {
        let form = self.read_goal(words)?;
        Ok((self.class_id(form.root.id), form.hit))
    }

    /// Append projection labels for the substitutions made while interning these
    /// words and while moving the interned goal to its class representative.
    pub(crate) fn explain_goal(
        &mut self,
        words: &[u32],
        labels: &mut Vec<u32>,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.explaining = true;
        let parsed = self.read_goal(words);
        self.finish_explanation(parsed, labels)
    }

    pub(crate) fn explain_term(
        &mut self,
        words: &[u32],
        labels: &mut Vec<u32>,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.explaining = true;
        let parsed = self.read_term(words);
        self.finish_explanation(parsed, labels)
    }

    /// A repeated projection can reuse exactly the same predicate node without
    /// making any substitutions. Include the proof between its operands too.
    pub(crate) fn explain_equivalence(
        &mut self,
        left: CanonTyId,
        right: CanonTyId,
        labels: &mut Vec<u32>,
    ) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        if let Err(error) = self.note_equivalence(left, right, NO_LINK) {
            self.clear_explanation();
            return Err(error);
        }
        self.drain_explanation(labels)
    }

    fn drain_explanation(&mut self, labels: &mut Vec<u32>) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let mut at = 0;
        while let Some(&stamp) = self.explain_pending.get(at) {
            if let Err(error) = self.expand_proof(stamp, labels) {
                self.clear_explanation();
                return Err(error);
            }
            at += 1;
        }
        self.clear_explanation();
        Ok(())
    }

    fn clear_explanation(&mut self) {
        while let Some(stamp) = self.explain_pending.pop() {
            if let Some(proof) = self.proofs.get_mut(index(stamp)) {
                proof.seen = false;
            }
        }
    }

    fn finish_explanation(
        &mut self,
        parsed: Result<Form, CongruenceError>,
        labels: &mut Vec<u32>,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.explaining = false;
        match parsed {
            Ok(form) => {
                let class = self.class_id(form.root.id);
                self.explain_equivalence(form.root.id, class, labels)?;
                Ok(class)
            }
            Err(error) => {
                self.clear_explanation();
                Err(error)
            }
        }
    }

    fn note_edge(&mut self, stamp: u32) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let proof = self.proofs.get_mut(index(stamp)).ok_or(CongruenceError::Malformed { at: index(stamp) })?;
        if !proof.seen {
            proof.seen = true;
            self.explain_pending.push(stamp);
        }
        Ok(())
    }

    // The strictly increasing stamps along each path let the two walks meet at
    // their first common ancestor. The shared suffix contributes no equality proof.
    fn note_equivalence(
        &mut self,
        mut a: CanonTyId,
        mut b: CanonTyId,
        before: u32,
    ) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        if !self.valid(a) {
            return Err(CongruenceError::InvalidId(a));
        }
        while a != b {
            let left = *self.parent_proof.get(index(a.0)).ok_or(CongruenceError::InvalidId(a))?;
            let right = *self.parent_proof.get(index(b.0)).ok_or(CongruenceError::InvalidId(b))?;
            // Distinct roots both have NO_LINK. Neither can prove a step
            // before the requested stamp, even on an unrestricted walk.
            if left.min(right) >= before {
                return Err(CongruenceError::Malformed { at: self.explain_pending.len() });
            }
            if left < right {
                self.note_edge(left)?;
                a = CanonTyId(*self.parent.get(index(a.0)).ok_or(CongruenceError::InvalidId(a))?);
            } else {
                self.note_edge(right)?;
                b = CanonTyId(*self.parent.get(index(b.0)).ok_or(CongruenceError::InvalidId(b))?);
            }
        }
        Ok(())
    }

    fn note_previous_root(&mut self, mut node: CanonTyId, before: u32) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        loop {
            let stamp = *self.parent_proof.get(index(node.0)).ok_or(CongruenceError::InvalidId(node))?;
            if stamp >= before {
                return Ok(());
            }
            self.note_edge(stamp)?;
            node = CanonTyId(*self.parent.get(index(node.0)).ok_or(CongruenceError::InvalidId(node))?);
        }
    }

    fn expand_proof(&mut self, stamp: u32, labels: &mut Vec<u32>) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let Equality { left, right, reason } = self.proofs.get(index(stamp))
            .ok_or(CongruenceError::Malformed { at: index(stamp) })?.equality;
        self.note_previous_root(left, stamp)?;
        self.note_previous_root(right, stamp)?;
        match reason {
            EqualityReason::Assumed => {}
            EqualityReason::Proven(label) => labels.push(label),
            EqualityReason::Congruent => {
                let a = self.nodes.get(index(left.0)).ok_or(CongruenceError::InvalidId(left))?.children.range();
                let b = self.nodes.get(index(right.0)).ok_or(CongruenceError::InvalidId(right))?.children.range();
                for (i, j) in a.zip(b) {
                    let lhs = *self.children.get(i).ok_or(CongruenceError::Malformed { at: i })?;
                    let rhs = *self.children.get(j).ok_or(CongruenceError::Malformed { at: j })?;
                    self.note_equivalence(lhs, rhs, stamp)?;
                }
            }
        }
        Ok(())
    }

    /// Terms for a fully ground projection equality. The caller must establish the
    /// equality in the current fact epoch before merging the returned classes.
    pub(crate) fn intern_goal_projection(
        &mut self,
        words: &[u32],
    ) -> Result<Option<(CanonTyId, CanonTyId)>, CongruenceError> using alloc: Alloc<'_> {
        Ok(self.ground_projection(words)?.and_then(|(alias, term)| {
            (term.groundness == Groundness::Concrete).then_some((alias.id, term.id))
        }))
    }

    /// Terms for a ground projection with a fresh type output, using the solver's final
    /// single-value canonical response as the right-hand side.
    pub(crate) fn intern_goal_projection_value(
        &mut self,
        words: &[u32],
        value: &[u32],
    ) -> Result<Option<(CanonTyId, CanonTyId)>, CongruenceError> using alloc: Alloc<'_> {
        let start = self.trail.len();
        let Some((alias, output)) = self.ground_projection(words)? else { return Ok(None) };
        if !output.first_ty_var {
            return Ok(None);
        }
        let term = match self.read_term(value) {
            Ok(form) => form.root,
            Err(error) => {
                self.undo_to(start);
                return Err(error);
            }
        };
        Ok((term.groundness == Groundness::Concrete).then_some((alias.id, term.id)))
    }

    fn ground_projection(
        &mut self,
        words: &[u32],
    ) -> Result<Option<(Parsed, Parsed)>, CongruenceError> using alloc: Alloc<'_> {
        Ok(self.read_goal(words)?.projection.filter(|(alias, _)| {
            alias.projection_alias && alias.groundness == Groundness::GroundWithAlias
        }))
    }

    fn read_term(&mut self, words: &[u32]) -> Result<Form, CongruenceError> using alloc: Alloc<'_> {
        if words.len() > canon::MAX_WORDS {
            return Err(CongruenceError::Limit);
        }
        let start = self.trail.len();
        let scratch = replace_linear(&mut self.parser, Vec::new());
        let mut parser = LinearGuard::new(scratch, move |v: Vec<Parsed>| v.drop_with(alloc));
        let mut at = 0;
        let result = self.read_form(words, &mut at, WordKind::Term, &mut parser);
        parser.clear();
        replace_linear(&mut self.parser, LinearGuard::dismiss(parser)).drop_with(alloc);
        if result.is_err() {
            self.undo_to(start);
        }
        result
    }

    fn read_goal(&mut self, words: &[u32]) -> Result<Form, CongruenceError> using alloc: Alloc<'_> {
        if words.len() > MOST_KEY_WORDS {
            return Err(CongruenceError::Limit);
        }
        let [code, _, mode, _, env_len, ..] = words else {
            return Err(CongruenceError::Malformed { at: 0 });
        };
        if *code != SOLVER_CODE_ID {
            return Err(CongruenceError::Malformed { at: 0 });
        }
        if *mode > 2 {
            return Err(CongruenceError::Malformed { at: 2 });
        }
        let env_end = 5usize.checked_add(index(*env_len)).filter(|&end| end < words.len())
            .ok_or(CongruenceError::Malformed { at: 4 })?;
        let start = self.trail.len();
        let scratch = replace_linear(&mut self.parser, Vec::new());
        let mut parser = LinearGuard::new(scratch, move |v: Vec<Parsed>| v.drop_with(alloc));
        let result = self.read_goal_parts(words, env_end, &mut parser);
        parser.clear();
        replace_linear(&mut self.parser, LinearGuard::dismiss(parser)).drop_with(alloc);
        if result.is_err() {
            self.undo_to(start);
        }
        result
    }

    fn read_goal_parts(
        &mut self,
        words: &[u32],
        env_end: usize,
        parser: &mut Vec<Parsed>,
    ) -> Result<Form, CongruenceError> using alloc: Alloc<'_> {
        let mut at = 5;
        let mut env = None;
        let env_words = words.get(..env_end).ok_or(CongruenceError::Malformed { at })?;
        let header = words.get(..4).ok_or(CongruenceError::Malformed { at: 0 })?;
        while at < env_end {
            let bound = *words.get(at).ok_or(CongruenceError::Malformed { at })?;
            at += 1;
            let clause = self.read_form(env_words, &mut at, WordKind::Predicate, parser)?;
            let (clause, _) = self.intern(CLAUSE, &[bound], [clause.root.id].into_iter())?;
            let (next, _) = self.intern(ENV, &[], env.into_iter().chain([clause]))?;
            env = Some(next);
        }
        let form = self.read_form(words, &mut at, WordKind::Predicate, parser)?;
        if at != words.len() {
            return Err(CongruenceError::Malformed { at });
        }
        let (id, hit) = self.intern(GOAL, header, env.into_iter().chain([form.root.id]))?;
        Ok(Form { root: Parsed { id, ..form.root }, hit, ..form })
    }

    fn read_form(
        &mut self,
        words: &[u32],
        at: &mut usize,
        expected: WordKind,
        parser: &mut Vec<Parsed>,
    ) -> Result<Form, CongruenceError> using alloc: Alloc<'_> {
        parser.clear();
        let mut last_hit = false;
        while *at < words.len() {
            let pos = *at;
            let malformed = CongruenceError::Malformed { at: pos };
            let spec = canon::word_node(words.get(pos..).ok_or(malformed)?).ok_or(malformed)?;
            let start = parser.len().checked_sub(spec.arity).ok_or(malformed)?;
            let operands = parser.get(start..).ok_or(malformed)?;
            let mut groundness = if !spec.ground {
                Groundness::NonGround
            } else if spec.alias {
                Groundness::GroundWithAlias
            } else {
                Groundness::Concrete
            };
            for (i, operand) in operands.iter().enumerate() {
                let kind = if spec.list_operand && i + 1 == operands.len() { WordKind::List } else { WordKind::Term };
                if operand.kind != kind {
                    return Err(malformed);
                }
                groundness = groundness.min(operand.groundness);
            }
            if spec.kind == WordKind::Predicate && (expected != WordKind::Predicate || start != 0) {
                return Err(malformed);
            }
            *at += 1 + spec.payload_len;
            let projection = if spec.projection_predicate {
                let [alias, term] = operands else { return Err(malformed) };
                Some((*alias, *term))
            } else {
                None
            };
            // A flat N-ary signature rescans N children after each of N independent
            // merges. Fold wide rows in place; each update now touches a logarithmic
            // path of bounded signatures. Each internal edge uses the same undo and
            // proof machinery as a term, including on an explanation-only lookup.
            let row = parser.get_mut(start..).ok_or(malformed)?;
            let mut len = row.len();
            while len > FANOUT {
                let mut written = 0;
                for offset in (0..len).step_by(FANOUT) {
                    let chunk = row.get(offset..len.min(offset + FANOUT)).ok_or(malformed)?;
                    let (group, _) = self.intern(OPERANDS, &[], chunk.iter().map(|child| child.id))?;
                    row.get_mut(written).ok_or(malformed)?.id = group;
                    written += 1;
                }
                len = written;
            }
            let children = row.get(..len).ok_or(malformed)?.iter().map(|child| child.id);
            let payload = words.get(pos + 1..*at).ok_or(malformed)?;
            let Ok(tag) = u16::try_from(spec.tag) else { return Err(malformed) };
            let (id, hit) = self.intern(tag, payload, children)?;
            let root = Parsed {
                id,
                kind: spec.kind,
                groundness,
                projection_alias: spec.projection_alias,
                first_ty_var: spec.first_ty_var,
            };
            if spec.kind == WordKind::Predicate {
                return Ok(Form { root, hit, projection });
            }
            parser.truncate(start);
            parser.push(root);
            last_hit = hit;
        }
        let [root] = parser.as_slice() else { return Err(CongruenceError::Malformed { at: *at }) };
        if expected != WordKind::Term || root.kind != WordKind::Term {
            return Err(CongruenceError::Malformed { at: *at });
        }
        Ok(Form { root: *root, hit: last_hit, projection: None })
    }

    fn signature(
        &self,
        tag: u16,
        payload: &[u32],
        children: impl Iterator<Item = CanonTyId>,
    ) -> u64 {
        let mut hash = Fnv1a64::new().word(u64::from(tag)).word(len64(payload.len()));
        for &word in payload {
            hash = hash.word(u64::from(word));
        }
        for child in children {
            hash = hash.word(u64::from(self.class_id(child).0));
        }
        hash.get()
    }

    fn lookup(
        &self,
        hash: u64,
        tag: u16,
        payload: &[u32],
        children: impl Iterator<Item = CanonTyId> + Clone,
    ) -> Option<CanonTyId> {
        let mut cursor = self.hashcons.get(&hash).copied();
        while let Some(id) = cursor {
            let node = self.nodes.get(index(id.0))?;
            let equivalent = node.tag == tag
                && self.payload.get(node.payload.range())? == payload
                && self.children.get(node.children.range())?.iter().copied().map(|child| self.class_id(child))
                    .eq(children.clone().map(|child| self.class_id(child)));
            if equivalent {
                return Some(id);
            }
            cursor = (node.hash_next != NO_LINK).then_some(CanonTyId(node.hash_next));
        }
        None
    }

    fn intern(
        &mut self,
        tag: u16,
        payload: &[u32],
        children: impl Iterator<Item = CanonTyId> + Clone,
    ) -> Result<(CanonTyId, bool), CongruenceError> using alloc: Alloc<'_> {
        let hash = self.signature(tag, payload, children.clone());
        if let Some(id) = self.lookup(hash, tag, payload, children.clone()) {
            if self.explaining {
                let old = self.nodes.get(index(id.0)).ok_or(CongruenceError::InvalidId(id))?.children.range();
                for (i, child) in old.zip(children) {
                    let original = *self.children.get(i).ok_or(CongruenceError::Malformed { at: i })?;
                    self.note_equivalence(child, original, NO_LINK)?;
                }
            }
            return Ok((id, true));
        }
        let Ok(at) = u32::try_from(self.nodes.len()) else { return Err(CongruenceError::Limit) };
        if at == NO_LINK {
            return Err(CongruenceError::Limit);
        }
        let payload_span = Span::new(self.payload.len(), payload.len())?;
        let arity = children.clone().count();
        let child_span = Span::new(self.children.len(), arity)?;
        let links = Span::new(self.edges.len(), arity)?;

        let id = CanonTyId(at);
        self.nodes.push(ENode {
            hash,
            payload: payload_span,
            children: child_span,
            hash_next: NO_LINK,
            tag,
            indexed: false,
            queued: false,
        });
        self.parent.push(at);
        self.parent_proof.push(NO_LINK);
        self.size.push(1);
        self.uses.push(UseList::EMPTY);
        self.payload.extend_from_slice(payload);
        for (child, link) in children.zip(links.start..links.end) {
            let class = index(self.class_id(child).0);
            let Some(list) = self.uses.get_mut(class) else {
                self.undo_insert();
                return Err(CongruenceError::InvalidId(child));
            };
            self.children.push(child);
            self.edges.push(UseEdge { parent: id, next: list.first });
            list.first = link;
            if list.last == NO_LINK {
                list.last = link;
            }
        }
        self.insert_signature(id, hash);
        self.trail.push(Undo::Insert);
        Ok((id, false))
    }

    fn undo_insert(&mut self) {
        let Some(&node) = self.nodes.last() else { return };
        let Ok(last) = u32::try_from(self.nodes.len() - 1) else { return };
        let id = CanonTyId(last);
        self.remove_signature(id);
        // Each operand and its use edge are appended in lockstep. Unlink
        // newest first, then discard both tails at the same boundary.
        let operands = self.children.iter().rev().zip(self.edges.iter().rev());
        for (&child, edge) in operands.take(self.children.len().saturating_sub(index(node.children.start))) {
            let class = index(self.class_id(child).0);
            let Some(list) = self.uses.get_mut(class) else { return };
            list.first = edge.next;
            if list.first == NO_LINK {
                list.last = NO_LINK;
            }
        }
        self.nodes.truncate(index(id.0));
        self.children.truncate(index(node.children.start));
        self.edges.truncate(index(node.children.start));
        self.payload.truncate(index(node.payload.start));
        self.parent.truncate(index(id.0));
        self.parent_proof.truncate(index(id.0));
        self.size.truncate(index(id.0));
        self.uses.truncate(index(id.0));
    }

    fn insert_signature(&mut self, id: CanonTyId, hash: u64) using alloc: Alloc<'_> {
        let Some(node) = self.nodes.get_mut(index(id.0)) else { return };
        node.hash_next = self.hashcons.insert(hash, id).map_or(NO_LINK, |next| next.0);
        node.hash = hash;
        node.indexed = true;
    }

    fn remove_signature(&mut self, id: CanonTyId) {
        let Some(node) = self.nodes.get_mut(index(id.0)) else { return };
        if !node.indexed {
            return;
        }
        node.indexed = false;
        let hash = node.hash;
        let next = core::mem::replace(&mut node.hash_next, NO_LINK);
        let Some(head) = self.hashcons.get_mut(&hash) else { return };
        if *head == id {
            if next == NO_LINK {
                let _previous: Option<_> = self.hashcons.remove(&hash);
            } else {
                *head = CanonTyId(next);
            }
            return;
        }
        let mut at = head.0;
        while let Some(entry) = self.nodes.get_mut(index(at)) {
            let link = &mut entry.hash_next;
            if *link == id.0 {
                *link = next;
                break;
            }
            at = *link;
        }
    }

    pub fn merge(&mut self, a: CanonTyId, b: CanonTyId) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.merge_with_plant(a, b, CongruencePlant::None)
    }

    pub fn merge_with_plant(
        &mut self,
        a: CanonTyId,
        b: CanonTyId,
        plant: CongruencePlant,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.merge_equality(Equality { left: a, right: b, reason: EqualityReason::Assumed }, plant)
    }

    pub(crate) fn merge_proven(
        &mut self,
        a: CanonTyId,
        b: CanonTyId,
        plant: CongruencePlant,
        proof: u32,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        self.merge_equality(Equality { left: a, right: b, reason: EqualityReason::Proven(proof) }, plant)
    }

    fn merge_equality(
        &mut self,
        equality: Equality,
        plant: CongruencePlant,
    ) -> Result<CanonTyId, CongruenceError> using alloc: Alloc<'_> {
        let Equality { left: a, right: b, .. } = equality;
        for id in [a, b] {
            if !self.valid(id) {
                return Err(CongruenceError::InvalidId(id));
            }
        }
        let start = self.trail.len();
        self.pending.push(equality);
        if let Err(error) = self.propagate(plant) {
            self.pending.clear();
            self.dirty.clear();
            self.undo_to(start);
            return Err(error);
        }
        Ok(self.class_id(a))
    }

    fn propagate(&mut self, plant: CongruencePlant) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        while let Some(next) = self.pending.pop() {
            let mut winner = self.class_id(next.left);
            let mut loser = self.class_id(next.right);
            if winner == loser {
                continue;
            }
            let priority = |id: CanonTyId| {
                let size = *self.size.get(index(id.0)).ok_or(CongruenceError::InvalidId(id))?;
                Ok::<_, CongruenceError>((size, core::cmp::Reverse(id)))
            };
            if priority(winner)? < priority(loser)? {
                core::mem::swap(&mut winner, &mut loser);
            }
            if plant == CongruencePlant::None {
                self.remove_dirty(loser)?;
            }
            self.union(winner, loser, next)?;
            while let Some(parent) = self.dirty.pop() {
                self.rehash(parent)?;
            }
        }
        Ok(())
    }

    fn remove_dirty(&mut self, loser: CanonTyId) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let mut edge = self.uses.get(index(loser.0)).ok_or(CongruenceError::InvalidId(loser))?.first;
        while edge != NO_LINK {
            let UseEdge { parent, next } = *self.edges.get(index(edge))
                .ok_or(CongruenceError::Malformed { at: index(edge) })?;
            edge = next;
            let node = self.nodes.get_mut(index(parent.0)).ok_or(CongruenceError::InvalidId(parent))?;
            if !node.queued {
                node.queued = true;
                let old = node.indexed.then_some(node.hash);
                self.trail.push(Undo::Signature { node: parent, old });
                self.remove_signature(parent);
                self.dirty.push(parent);
            }
        }
        Ok(())
    }

    fn union(
        &mut self,
        winner: CanonTyId,
        loser: CanonTyId,
        equality: Equality,
    ) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let win = index(winner.0);
        let lose = index(loser.0);
        let Ok(proof) = u32::try_from(self.proofs.len()) else { return Err(CongruenceError::Limit) };
        let losing_uses = *self.uses.get(lose).ok_or(CongruenceError::InvalidId(loser))?;
        let losing_size = *self.size.get(lose).ok_or(CongruenceError::InvalidId(loser))?;
        let uses = self.uses.get_mut(win).ok_or(CongruenceError::InvalidId(winner))?;
        let size = self.size.get_mut(win).ok_or(CongruenceError::InvalidId(winner))?;
        let combined = size.checked_add(losing_size).ok_or(CongruenceError::Limit)?;
        let parent = self.parent.get_mut(lose).ok_or(CongruenceError::InvalidId(loser))?;
        let stamp = self.parent_proof.get_mut(lose).ok_or(CongruenceError::InvalidId(loser))?;
        let mut merged = *uses;
        if losing_uses.first != NO_LINK {
            if uses.last == NO_LINK {
                merged = losing_uses;
            } else {
                let tail = self.edges.get_mut(index(uses.last))
                    .ok_or(CongruenceError::Malformed { at: index(uses.last) })?;
                tail.next = losing_uses.first;
                merged.last = losing_uses.last;
            }
        }
        self.trail.push(Undo::Union { winner, loser, uses: *uses, size: *size });
        *parent = winner.0;
        *stamp = proof;
        self.proofs.push(ParentProof { equality, seen: false });
        *size = combined;
        *uses = merged;
        Ok(())
    }

    fn rehash(&mut self, id: CanonTyId) -> Result<(), CongruenceError> using alloc: Alloc<'_> {
        let node = self.nodes.get_mut(index(id.0)).ok_or(CongruenceError::InvalidId(id))?;
        node.queued = false;
        let node = *node;
        let kids = self.children.get(node.children.range()).ok_or(CongruenceError::InvalidId(id))?.iter().copied();
        let payload = self.payload.get(node.payload.range()).ok_or(CongruenceError::InvalidId(id))?;
        let hash = self.signature(node.tag, payload, kids.clone());
        match self.lookup(hash, node.tag, payload, kids) {
            Some(other) if !self.equiv(id, other) => {
                self.pending.push(Equality { left: id, right: other, reason: EqualityReason::Congruent });
            }
            Some(_) => {}
            None => self.insert_signature(id, hash),
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for CongruenceTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            nodes, parent, parent_proof, proofs, size, payload, children, uses, edges,
            hashcons, trail, parser, dirty, pending, explain_pending, ..
        } = self;
        nodes.drop_with(alloc);
        parent.drop_with(alloc);
        parent_proof.drop_with(alloc);
        proofs.drop_with(alloc);
        size.drop_with(alloc);
        payload.drop_with(alloc);
        children.drop_with(alloc);
        uses.drop_with(alloc);
        edges.drop_with(alloc);
        hashcons.drop_with(alloc);
        trail.drop_with(alloc);
        parser.drop_with(alloc);
        dirty.drop_with(alloc);
        pending.drop_with(alloc);
        explain_pending.drop_with(alloc);
    }
}

#[cfg(test)]
#[test]
fn wide_signatures_bound_rehash_work_and_rollback_the_whole_path() -> Result<(), CongruenceError> {
    use crate::guarded::guard;
    use crate::testing::tys::TestTys;
    use crate::{TyKind, Tys};

    let alloc = blaze_own::testing::heap().alloc();
    let signatures = || {
        let mut tys = TestTys::new();
        let a = tys.mk(TyKind::Bool)?;
        let b = tys.mk(TyKind::Char)?;
        let mut fields = [a; FANOUT * FANOUT + 1];
        let left = tys.mk_list(&fields)?;
        fields[FANOUT * FANOUT] = b;
        let right = tys.mk_list(&fields)?;
        let left = tys.mk(TyKind::Tuple(left))?;
        let right = tys.mk(TyKind::Tuple(right))?;
        let words = |t| {
            let mut out = guard(Vec::new(), alloc);
            with alloc = alloc { canon::Canon::new_in(alloc).term_into(&tys, &mut out.0, t)?; }
            Ok::<_, crate::SolveError>(out)
        };
        Ok::<_, crate::SolveError>((words(left)?, words(right)?, words(a)?, words(b)?))
    };
    let (left, right, a, b) = match signatures() {
        Ok(terms) => terms,
        Err(error) => panic!("failed to build canonical terms: {error:?}"),
    };
    let mut table = guard(CongruenceTable::new(), alloc);
    with alloc = alloc {
        let (x, _) = table.0.intern_canon_term(&left.0)?;
        let (y, _) = table.0.intern_canon_term(&right.0)?;
        let (a, _) = table.0.intern_canon_term(&a.0)?;
        let (b, _) = table.0.intern_canon_term(&b.0)?;
        assert_ne!(x, y);
        assert!(table.0.nodes.iter().all(|node| node.children.range().len() <= FANOUT));
        let mark = table.0.checkpoint();
        table.0.merge_proven(a, b, CongruencePlant::None, 17)?;
        assert!(table.0.equiv(x, y));
        let mut labels = guard(Vec::new(), alloc);
        table.0.explain_term(&left.0, &mut labels.0)?;
        table.0.explain_term(&right.0, &mut labels.0)?;
        assert!(labels.0.contains(&17));
        table.0.rollback(mark);
        assert!(!table.0.equiv(x, y));
        assert_eq!(table.0.intern_canon_term(&right.0)?, (y, true));
        let fresh = table.0.checkpoint();
        table.0.merge_proven(a, b, CongruencePlant::None, 18)?;
        table.0.rollback(mark);
        assert!(table.0.equiv(x, y));
        assert_eq!(table.0.merged_classes_since(mark).count(), 0);
        table.0.rollback(fresh);
        assert!(!table.0.equiv(x, y));
    }
    Ok(())
}
