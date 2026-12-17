//! Constants AT AN INSTANCE'S GROUND ARGUMENTS: the value of a constant item read by path (a
//! trait's constant as declared, an inherent impl's constant over the impl's generics) and of
//! a `const { .. }` block, at the generic arguments of the instance whose body reads it.
//!
//! The Reference, "Associated Items", "Associated constants": "An associated constant
//! definition defines a constant associated with a type", and an impl that writes no definition
//! takes the trait's default (its example "Using default values"); so `<T as P>::S` has one
//! value per `T`, the selected impl's. The Reference, "Constant evaluation": "Constant
//! evaluation is the process of computing the result of expressions during compilation", and
//! "Block expressions", "Const blocks": "A const block is a variant of a block expression whose
//! body evaluates at compile-time instead of at runtime" and "Const blocks have the ability to
//! reference generic parameters in scope, unlike free constant items. They are desugared to
//! constant items with generic parameters in scope": so each instance has its own value.
//!
//! The design (the item layer's pull at item grain):
//! 1. NEEDS ARE KNOWN BEFORE THE WALK. An instance (fn, ground args) needs exactly each row of
//!    its body's `Checked::const_args` (a constant path and the arguments it is read at) and
//!    each const block and each promoted borrow (`Checked::promoted`) of the body, every
//!    argument grounded at the instance's ([`needs_of`]).
//! 2. THE LOOP PULLS THEM. The build's instance loop (run.rs `build_from`) asks the front end
//!    for each need not held yet ([`pull`], the seam's `FrontEnd::const_at`), with the
//!    program mutable: front2's evaluator, kept by the program after it is made, may check a
//!    body or make an impl row it has not made yet. Each answer is filed in the build's
//!    [`ConstTable`], keyed by the need and its ground arguments; then the instance is walked
//!    and the builder's `Adts::const_value` / `Adts::const_block_value` only READ the table.
//!    No walk is done twice, nothing is parked or retried, and a value depends only on its
//!    need and arguments, never on the order instances are built in.
//! 3. A need the evaluator refuses is the instance's refusal ([`ConstAtRefusal`]), carrying
//!    the evaluator's own reason.
//! 4. A constant whose value needs another constant at arguments is met by the evaluator's own
//!    work list (blaze-consteval `Settle`, consts.rs `Consts::value_at`): no recursion here; a
//!    cycle is the evaluator's typed refusal naming the constants.
//!
//! The table's keys are item keys, expression ids and types of the build's own ground table
//! (interned: one id per type), never a machine fact; nothing in it reaches a record, a digest
//! or an output in its map order (it is only looked up).

use core::fmt;
use core::hash::{BuildHasher, Hash, Hasher as _};
// The builder's data record's own vector and allocator (blaze-build data.rs): its form.
use std::{alloc::Global, vec::Vec as DataVec};

use blaze_build::BuildError;
use blaze_build::data::{DataAlloc, DataRecord};
use blaze_build::layout::LayoutFacts;
use blaze_consteval::ConstRecord;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::Hasher;
use blaze_own::Alloc;
use crate::guarded::OwnedVec;
use blaze_typeck::{BodyView, Checked, Def, Expr, ExprId, ItemKey, List, PNode, PTy, PTys, PortableTys};

use super::consts::{BodyRoot, ConstFail};
use crate::seam::FrontEnd;

/// One constant an instance's body reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstNeed {
    /// A constant item read by path (`Def::Const` in `expr_defs`): a trait's constant as the
    /// trait declares it (the impl is selected at the arguments' `Self`), or an inherent
    /// impl's constant over the impl's generics.
    Item(ItemKey),
    /// `const { .. }` block `block` of `owner`'s body, at the owner's generic arguments.
    Block { owner: ItemKey, block: ExprId },
    /// Promoted borrow `borrow` (`&operand` in `Checked::promoted`) of `owner`'s body, at the
    /// owner's generic arguments: the operand's value, whose row the builder borrows
    /// (blaze-build walk/promote.rs). Per instance as a const block is: the operand may name
    /// the fn's generics (`&RawWakerVTable::new(clone_arc_raw::<W>, ..)`).
    Promoted { owner: ItemKey, borrow: ExprId },
}

impl ConstNeed {
    /// The item a refusal of the need is about: the constant, or the fn whose body holds it.
    pub fn item(self) -> ItemKey {
        match self {
            ConstNeed::Item(k) => k,
            ConstNeed::Block { owner, .. } | ConstNeed::Promoted { owner, .. } => owner,
        }
    }

    /// A need read from inside a body (a const block, a promoted borrow): its owner, where the
    /// evaluator starts in the owner's body, and the key it keeps the constant under over the
    /// owner's text `owner_text` ([`block_key`], [`promoted_key`]). `None` for a constant item.
    pub fn in_body(self, owner_text: &str) -> Option<(ItemKey, BodyRoot, ItemKey)> {
        match self {
            ConstNeed::Item(_) => None,
            ConstNeed::Block { owner, block } => Some((owner, BodyRoot::Block(block), block_key(owner, block, owner_text))),
            ConstNeed::Promoted { owner, borrow } => Some((owner, BodyRoot::Promoted(borrow), promoted_key(owner, borrow, owner_text))),
        }
    }
}

impl fmt::Display for ConstNeed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConstNeed::Item(k) => write!(f, "constant {:#x}", k.0),
            ConstNeed::Block { owner, block } => write!(f, "the const block at expression {} of fn {:#x}", block.0, owner.0),
            ConstNeed::Promoted { owner, borrow } => write!(f, "the promoted borrow at expression {} of fn {:#x}", borrow.0, owner.0),
        }
    }
}

/// Why the front end has no value for a need.
#[derive(Debug)]
pub enum ConstAtWhy {
    /// The front end evaluates no constant at arguments (the seam's default).
    NoEvaluator,
    /// front2's evaluator refused, in its own words (a cycle of constants included).
    Eval(ConstFail),
}

/// A need of an instance the front end refused: the instance's refusal (run.rs
/// `RunError::ConstAt` names the instance).
#[derive(Debug)]
pub struct ConstAtRefusal {
    pub need: ConstNeed,
    pub why: ConstAtWhy,
}

impl fmt::Display for ConstAtRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.why {
            ConstAtWhy::NoEvaluator => write!(f, "{} at the instance's arguments: this front end evaluates no constant at arguments", self.need),
            ConstAtWhy::Eval(e) => write!(f, "{} at the instance's arguments: {e}", self.need),
        }
    }
}

/// The needs of one instance, each with its ground arguments (types of the build's ground
/// table), once each, in the order met.
pub struct Needs<'a> {
    /// The need and its arguments' range in `args`.
    rows: OwnedVec<'a, (ConstNeed, u32, u32)>,
    args: OwnedVec<'a, PTy>,
    /// Hash index from `(ConstNeed, &[PTy])` digest to the head row index in `rows`, paired with
    /// `next` for collision chaining (`u32::MAX` terminates a chain), giving O(1) dedup in `push`.
    by_hash: Map<u64, u32, FixedState, Alloc<'a>>,
    next: OwnedVec<'a, u32>,
}

fn hash_need(need: ConstNeed, args: &[PTy]) -> u64 {
    let mut h = FixedState.build_hasher();
    need.hash(&mut h);
    args.hash(&mut h);
    h.finish()
}

impl<'a> Needs<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Needs<'a> {
        Needs {
            rows: OwnedVec::new_in(alloc),
            args: OwnedVec::new_in(alloc),
            by_hash: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            next: OwnedVec::new_in(alloc),
        }
    }

    pub fn clear(&mut self) {
        self.rows.clear();
        self.args.clear();
        self.by_hash.clear();
        self.next.clear();
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Each need and its arguments.
    pub fn iter(&self) -> impl Iterator<Item = (ConstNeed, &[PTy])> + '_ {
        self.rows.iter().filter_map(|&(need, start, len)| {
            let args = self.args.as_slice().get(usize::try_from(start).ok()?..)?.get(..usize::try_from(len).ok()?)?;
            Some((need, args))
        })
    }

    /// Files `need` at `args` unless it is filed already. Public for the code record's read
    /// list (run/make_one.rs `verify_instance`): a found entry's constant rows are pulled at
    /// their arguments before they are asked again, with no body checked.
    pub fn push(&mut self, need: ConstNeed, args: &[PTy]) -> Result<(), BuildError> {
        let h = hash_need(need, args);
        if let Some(&head) = self.by_hash.get(&h) {
            let mut cur = head;
            while cur != u32::MAX {
                let Ok(idx) = usize::try_from(cur) else { break };
                let Some(&(n, start, len)) = self.rows.as_slice().get(idx) else { break };
                if n == need {
                    if let Ok(s) = usize::try_from(start) {
                        if let Ok(l) = usize::try_from(len) {
                            if let Some(e) = s.checked_add(l) {
                                if self.args.as_slice().get(s..e) == Some(args) {
                                    return Ok(());
                                }
                            }
                        }
                    }
                }
                cur = self.next.as_slice().get(idx).copied().unwrap_or(u32::MAX);
            }
        }
        let full = || BuildError::Malformed { what: "more constant needs' arguments than a u32 counts" };
        let row_idx = u32::try_from(self.rows.len()).map_err(|_| full())?;
        if row_idx == u32::MAX {
            return Err(full());
        }
        let start = u32::try_from(self.args.len()).map_err(|_| full())?;
        let len = u32::try_from(args.len()).map_err(|_| full())?;
        self.args.extend_from_slice_in(args);
        self.rows.push_in((need, start, len));
        let prev = self.by_hash.insert(h, row_idx).unwrap_or(u32::MAX);
        self.next.push_in(prev);
        Ok(())
    }
}

/// The needs of the instance of `view`'s body at ground `args` (types of `ground`; the
/// owner's generics in order), filed into `out` (cleared first): every constant path the check
/// recorded arguments for (`Checked::const_args`, each grounded at `args` exactly as the
/// builder's walk grounds it: blaze-build walk.rs `const_path_args`), every constant pattern
/// alike (`Checked::pat_const_args`), and every const block,
/// at `args`, and every promoted borrow (`Checked::promoted`), at `args`. A constant with no
/// generics has no row: its one value is the program's own (`FrontEnd::const_record`), made
/// when the program was.
pub fn needs_of(
    view: &BodyView<'_>,
    done: &Checked<'_>,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
    out: &mut Needs<'_>,
) -> Result<(), BuildError> {
    out.clear();
    let malformed = |what| BuildError::Malformed { what };
    let types = done.types.view();
    let def_exprs = done.expr_defs.column::<0>();
    let defs = done.expr_defs.column::<1>();
    let mut grounded: OwnedVec<'_, PTy> = OwnedVec::new_in(scratch);
    for (&e, &list) in done.const_args.column::<0>().iter().zip(done.const_args.column::<1>().iter()) {
        let at = def_exprs.binary_search(&e).map_err(|_| malformed("a constant path's arguments with no definition for the path"))?;
        let Some(&Def::Const(item)) = defs.get(at) else {
            return Err(malformed("a constant path's arguments whose path names no constant"));
        };
        grounded.clear();
        for &t in types.list(list).map_err(|_| malformed("a constant path's arguments past the record's types"))? {
            grounded.push_in(blaze_build::ground_own(types, t, args, view, ground, scratch, facts)?);
        }
        out.push(ConstNeed::Item(item), &grounded)?;
    }
    // A constant pattern's (`Checked::pat_const_args`: `U256::ZERO =>`), as blaze-build
    // walk/matches/forms.rs `const_record` grounds it. Its arguments name no generic parameter
    // (E0158), so grounding only resolves them.
    let pat_defs = done.pat_defs.column::<0>();
    let pdefs = done.pat_defs.column::<1>();
    for (&p, &list) in done.pat_const_args.column::<0>().iter().zip(done.pat_const_args.column::<1>().iter()) {
        let at = pat_defs.binary_search(&p).map_err(|_| malformed("a constant pattern's arguments with no definition for the pattern"))?;
        let Some(&Def::Const(item)) = pdefs.get(at) else {
            return Err(malformed("a constant pattern's arguments whose path names no constant"));
        };
        grounded.clear();
        for &t in types.list(list).map_err(|_| malformed("a constant pattern's arguments past the record's types"))? {
            grounded.push_in(blaze_build::ground_own(types, t, args, view, ground, scratch, facts)?);
        }
        out.push(ConstNeed::Item(item), &grounded)?;
    }
    // RFC 3681: each field a base-less `S { a: 1, .. }` takes from its default
    // (`Checked::default_fields`), the default's constant at the struct type's ground
    // arguments (its generics are the ADT's), as blaze-build walk.rs `init_defaults` reads it.
    // A non-generic ADT's default is a row at no arguments: the program makes no record of it.
    let mut last = None;
    for (&e, &key) in done.default_fields.column::<0>().iter().zip(done.default_fields.column::<2>().iter()) {
        if last != Some(e) {
            let t = *usize::try_from(e.0).ok().and_then(|index| done.expr_ty.get(index)).ok_or(malformed("a struct expression with defaults past the record's types"))?;
            let g = blaze_build::ground_own(types, t, args, view, ground, scratch, facts)?;
            match ground.view().node(g).map_err(|_| malformed("a grounded type past the ground table"))? {
                PNode::Adt(_, list) => {
                    grounded.clear();
                    grounded.extend_from_slice_in(ground.view().list(list).map_err(|_| malformed("an ADT's arguments past the ground table"))?);
                }
                PNode::Record(..) => {
                    grounded.clear();
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..)
                | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(malformed("a struct expression with defaults of a type that is not an ADT or record")),
            }
            last = Some(e);
        }
        out.push(ConstNeed::Item(key), &grounded)?;
    }
    // The const evaluator reopens the source lowering, whose IDs include
    // verification nodes removed from the executable body.
    for (i, x) in view.exprs.iter().enumerate() {
        if matches!(x, Expr::ConstBlock { .. }) {
            let block = ExprId(u32::try_from(i).map_err(|_| malformed("an expression index past a u32"))?);
            out.push(ConstNeed::Block { owner: view.owner, block: view.source_expr(block) }, args)?;
        }
    }
    for &borrow in done.promoted.iter() {
        out.push(ConstNeed::Promoted { owner: view.owner, borrow: view.source_expr(borrow) }, args)?;
    }
    Ok(())
}

/// Every constant `done` reads at NO arguments (a path or a pattern whose check recorded no
/// arguments for it: those [`needs_of`] leaves to the program's own record), filed into `out`
/// beside what is there. The code-record walk pulls these too (run/make_one.rs
/// `pull_constants`), so every constant its builds read is answered from this table and its
/// verifier, which pulls a read list's `Const` rows here (`verify_instance`), asks the same
/// table: one answer per constant, never the program's record at the build and this table's at
/// the check (rule 30).
pub fn plain_needs_of(done: &Checked<'_>, out: &mut Needs<'_>) -> Result<(), BuildError> {
    let at_args = done.const_args.column::<0>();
    for (e, d) in done.expr_defs.column::<0>().iter().zip(done.expr_defs.column::<1>().iter()) {
        if let &Def::Const(item) = d {
            if at_args.binary_search(e).is_err() {
                out.push(ConstNeed::Item(item), &[])?;
            }
        }
    }
    let pat_at_args = done.pat_const_args.column::<0>();
    for (p, d) in done.pat_defs.column::<0>().iter().zip(done.pat_defs.column::<1>().iter()) {
        if let &Def::Const(item) = d {
            if pat_at_args.binary_search(p).is_err() {
                out.push(ConstNeed::Item(item), &[])?;
            }
        }
    }
    Ok(())
}

/// The values of one build's needs, by need and ground arguments (types of the build's ground
/// table, interned: equal types have one id): filled by [`pull`] before each instance's walk,
/// read by the builder's `Adts` during it.
pub struct ConstTable<'a> {
    rows: Map<ConstNeed, OwnedVec<'a, (OwnedVec<'a, PTy>, DataRecord<Global>)>, FixedState, Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'a> ConstTable<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> ConstTable<'a> {
        ConstTable {
            rows: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            alloc,
        }
    }

    /// The value of `need` at `args`, if pulled.
    pub fn get(&self, need: ConstNeed, args: &[PTy]) -> Option<&DataRecord<Global>> {
        self.rows.get(&need)?.iter().find(|(a, _)| a.as_slice() == args).map(|(_, record)| record)
    }

    fn insert(&mut self, need: ConstNeed, args: &[PTy], record: DataRecord<Global>) {
        let alloc = self.alloc;
        let kept = OwnedVec::from_slice_in(args, alloc);
        match self.rows.get_mut(&need) {
            Some(at) => at.push_in((kept, record)),
            None => {
                let mut at = OwnedVec::with_capacity_in(1, alloc);
                at.push_in((kept, record));
                self.rows.insert(need, at);
            }
        }
    }
}

/// Build-side facts for laying out closure and coroutine types met during constant evaluation
/// (`Box::new` at a closure or async block reads `<T as SizedTypeProperties>::LAYOUT`), and
/// optionally the maker's already-checked bodies so in-body constants reuse them without
/// re-lowering or re-typechecking.
#[derive(Clone, Copy)]
pub struct BuildFacts<'a> {
    pub closures: &'a crate::run::ClosureTable,
    pub(crate) coroutines: Option<&'a super::coroutines::Coroutines>,
    pub(crate) checked: Option<&'a [Option<Checked<'static>>]>,
}

impl<'a> BuildFacts<'a> {
    pub(crate) fn new(closures: &'a crate::run::ClosureTable, coroutines: &'a super::coroutines::Coroutines) -> BuildFacts<'a> {
        BuildFacts { closures, coroutines: Some(coroutines), checked: None }
    }

    /// Attaches the maker's per-row `Checked` slice (indexed by `FrontEnd::fn_index`) so
    /// `LazyProgram::const_at` can pass pre-lowered and pre-checked owner bodies into
    /// `Consts::body_value_prechecked`.
    pub fn with_checked(mut self, checked: &'a [Option<Checked<'static>>]) -> Self {
        self.checked = Some(checked);
        self
    }
}

/// Asks the front end for each of `needs` (arguments of `from`, the build's ground table) not
/// in `table` yet, and files each answer. The first need refused is the instance's refusal.
/// `facts`: the build's closure and coroutine facts, which closure or coroutine types among the
/// arguments are laid out from ([`FrontEnd::const_at`]).
pub fn pull<P: FrontEnd>(program: &mut P, needs: &Needs<'_>, from: PTys<'_>, table: &mut ConstTable<'_>, facts: BuildFacts<'_>) -> Result<(), ConstAtRefusal> {
    for (need, args) in needs.iter() {
        if table.get(need, args).is_some() {
            continue;
        }
        let record = program.const_at(need, from, args, facts).map_err(|why| ConstAtRefusal { need, why })?;
        table.insert(need, args, record);
    }
    Ok(())
}

/// The key the evaluator keeps const block `block` of `owner` under: a function of the
/// owner's key, the block's expression and the owner's text (rule 21: the text is in it, so a
/// record of the block is never one of an older text).
pub fn block_key(owner: ItemKey, block: ExprId, owner_text: &str) -> ItemKey {
    in_body_key("blaze-ladder front2 const block", owner, block, owner_text)
}

/// The key the evaluator keeps promoted borrow `borrow` of `owner` under, as [`block_key`]
/// keeps a const block, in a domain of its own: a borrow and a block never share a key.
pub fn promoted_key(owner: ItemKey, borrow: ExprId, owner_text: &str) -> ItemKey {
    in_body_key("blaze-ladder front2 promoted borrow", owner, borrow, owner_text)
}

fn in_body_key(domain: &'static str, owner: ItemKey, at: ExprId, owner_text: &str) -> ItemKey {
    let mut h = Hasher::new(domain);
    h.update(&owner.0.to_le_bytes());
    h.update(&at.0.to_le_bytes());
    h.update(owner_text.as_bytes());
    let id = h.finish();
    let mut low = [0u8; 16];
    for (dst, src) in low.iter_mut().zip(id.0.iter()) {
        *dst = *src;
    }
    ItemKey(u128::from_le_bytes(low))
}

/// The evaluator's record as the builder's data record (the same form, in the build's
/// allocator).
pub fn data_record(record: &ConstRecord<Alloc<'_>>) -> DataRecord<Global> {
    let mut allocs = DataVec::with_capacity_in(record.data.allocs.len(), Global);
    for a in record.data.allocs.iter() {
        let mut bytes = DataVec::with_capacity_in(a.bytes.len(), Global);
        bytes.extend_from_slice(&a.bytes);
        let mut relocs = DataVec::with_capacity_in(a.relocs.len(), Global);
        relocs.extend_from_slice(&a.relocs);
        allocs.push(DataAlloc { bytes, align: a.align, mutable: a.mutable, relocs });
    }
    DataRecord { allocs }
}

/// Why a type could not be copied into the evaluator's table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CopyFail {
    /// The type holds a node that is not ground (a parameter, a projection, an opaque type, a
    /// hole): a need's arguments are grounded before they are asked.
    NotGround { what: &'static str },
    /// A type or list index past its table.
    Malformed,
    /// The evaluator's table is full.
    Full,
}

impl fmt::Display for CopyFail {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CopyFail::NotGround { what } => write!(f, "an argument holds {what}, which is not a ground type"),
            CopyFail::Malformed => write!(f, "an argument's type index is past its table"),
            CopyFail::Full => write!(f, "the evaluator's type table is full"),
        }
    }
}

/// The ground types `args` of `from`, copied into `into` (each node after its children: a
/// node's children have smaller indices, so a sparse DFS collecting only reachable nodes and
/// mapping them in ascending index order needs no recursion and runs in `O(K log K)` in the
/// reachable subgraph size `K` rather than `O(|args| · |from|)`), as one list of `into`.
pub fn copy_ground(from: PTys<'_>, args: &[PTy], into: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<List, CopyFail> {
    if args.is_empty() {
        return into.intern_list(&[]).map_err(|_| CopyFail::Full);
    }
    let mut mapped: Map<PTy, PTy, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(args.len()) });
    let mut stack: OwnedVec<'_, PTy> = OwnedVec::with_capacity_in(args.len(), scratch);
    let mut order: OwnedVec<'_, PTy> = OwnedVec::with_capacity_in(args.len(), scratch);
    // blaze-build each_child requires a stored-allocator output.
    let mut children = blaze_own::Vec::new_in(scratch);
    for &ty in args {
        if mapped.insert(ty, PTy(u32::MAX)).is_none() {
            stack.push_in(ty);
        }
    }
    while let Some(cur) = stack.pop() {
        order.push_in(cur);
        children.clear();
        let node = from.node(cur).map_err(|_| CopyFail::Malformed)?;
        blaze_build::instance::each_child(from, node, &mut children).map_err(|_| CopyFail::Malformed)?;
        for &c in children.iter() {
            if c.0 >= cur.0 {
                return Err(CopyFail::Malformed);
            }
            if mapped.insert(c, PTy(u32::MAX)).is_none() {
                stack.push_in(c);
            }
        }
    }
    order.sort_unstable();
    let mut list: OwnedVec<'_, PTy> = OwnedVec::new_in(scratch);
    for &at_pty in order.iter() {
        let raw_node = from.node(at_pty).map_err(|_| CopyFail::Malformed)?;
        if let PNode::Record(s, _) = raw_node {
            if let Some(names) = from.record_names(s) {
                into.register_record_schema(s, names).map_err(|_| CopyFail::Full)?;
            }
        }
        let map_list = |l: List, list: &mut OwnedVec<'_, PTy>, mapped: &Map<PTy, PTy, FixedState, Alloc<'_>>, into: &mut PortableTys<'_>| -> Result<List, CopyFail> {
            list.clear();
            for t in from.list(l).map_err(|_| CopyFail::Malformed)? {
                let id = mapped.get(t).copied().filter(|&v| v != PTy(u32::MAX)).ok_or(CopyFail::Malformed)?;
                list.push_in(id);
            }
            into.intern_list(list).map_err(|_| CopyFail::Full)
        };
        let m = |t: PTy, mapped: &Map<PTy, PTy, FixedState, Alloc<'_>>| {
            mapped.get(&t).copied().filter(|&v| v != PTy(u32::MAX)).ok_or(CopyFail::Malformed)
        };
        if let PNode::Record(s, l) = raw_node {
            let tag = from.record_defaults_tag(at_pty);
            if tag != 0 {
                let nl = map_list(l, &mut list, &mapped, into)?;
                let id = into.intern_record_with_defaults(s, nl, tag).map_err(|_| CopyFail::Full)?;
                mapped.insert(at_pty, id);
                continue;
            }
        }
        let node = match raw_node {
            PNode::Param(_) | PNode::ConstParam(_) => return Err(CopyFail::NotGround { what: "a generic parameter" }),
            PNode::Alias { .. } => return Err(CopyFail::NotGround { what: "a projection" }),
            PNode::Opaque(..) => return Err(CopyFail::NotGround { what: "an `impl Trait` type" }),
            PNode::Infer | PNode::Error => return Err(CopyFail::NotGround { what: "a hole or an error type" }),
            PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: m(ty, &mapped)?, bits },
            n @ (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never) => n,
            PNode::Tuple(l) => PNode::Tuple(map_list(l, &mut list, &mapped, into)?),
            PNode::Record(s, l) => PNode::Record(s, map_list(l, &mut list, &mapped, into)?),
            PNode::Union(l) => PNode::Union(map_list(l, &mut list, &mapped, into)?),
            PNode::Ref(mu, t) => PNode::Ref(mu, m(t, &mapped)?),
            PNode::OutRef(t) => PNode::OutRef(m(t, &mapped)?),
            PNode::Ptr(mu, t) => PNode::Ptr(mu, m(t, &mapped)?),
            PNode::Array(t, n) => PNode::Array(m(t, &mapped)?, m(n, &mapped)?),
            PNode::Slice(t) => PNode::Slice(m(t, &mapped)?),
            PNode::Pat(t, l) => PNode::Pat(m(t, &mapped)?, map_list(l, &mut list, &mapped, into)?),
            PNode::Adt(key, l) => PNode::Adt(key, map_list(l, &mut list, &mapped, into)?),
            PNode::FnDef(key, l) => PNode::FnDef(key, map_list(l, &mut list, &mapped, into)?),
            PNode::FnPtr(l, header) => PNode::FnPtr(map_list(l, &mut list, &mapped, into)?, header),
            PNode::Closure { owner, ordinal, args } => PNode::Closure { owner, ordinal, args: map_list(args, &mut list, &mapped, into)? },
            PNode::Future(e, o, i) => PNode::Future(e, m(o, &mapped)?, m(i, &mapped)?),
            PNode::Coroutine { owner, ordinal, args } => PNode::Coroutine { owner, ordinal, args: map_list(args, &mut list, &mapped, into)? },
            PNode::Dynamic(l) => PNode::Dynamic(map_list(l, &mut list, &mapped, into)?),
            PNode::ExTrait(key, l) => PNode::ExTrait(key, map_list(l, &mut list, &mapped, into)?),
            PNode::ExProj { trait_, name, args, term } => PNode::ExProj { trait_, name, args: map_list(args, &mut list, &mapped, into)?, term: m(term, &mapped)? },
            PNode::ExAuto(key) => PNode::ExAuto(key),
            PNode::Foreign(key) => PNode::Foreign(key),
        };
        let id = into.intern(node).map_err(|_| CopyFail::Full)?;
        mapped.insert(at_pty, id);
    }
    let mut out: OwnedVec<'_, PTy> = OwnedVec::with_capacity_in(args.len(), scratch);
    for &ty in args {
        let id = mapped.get(&ty).copied().filter(|&v| v != PTy(u32::MAX)).ok_or(CopyFail::Malformed)?;
        out.push_in(id);
    }
    into.intern_list(&out).map_err(|_| CopyFail::Full)
}

#[cfg(test)]
mod tests {
    use blaze_mem::Frame as MemFrame;
    use blaze_typeck::{Mutbl, UintTy};

    use super::{ConstNeed, CopyFail, ExprId, ItemKey, Needs, OwnedVec, PNode, PTy, PortableTys, copy_ground};

    #[test]
    fn copy_ground_sparse_copies_high_index_and_shared_subtrees() {
        let Ok(frame) = MemFrame::new(blaze_mem::tag::Tag::Infer) else { unreachable!() };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut from = PortableTys::new_in(alloc);
        let empty = from.intern_list(&[]).ok().unwrap_or_else(|| unreachable!());
        for i in 0..2048u128 {
            let _ = from.intern(PNode::Adt(ItemKey(i + 1), empty)).ok().unwrap_or_else(|| unreachable!());
        }
        let u8_ty = from.intern(PNode::Uint(UintTy::U8)).ok().unwrap_or_else(|| unreachable!());
        let ptr_u8 = from.intern(PNode::Ptr(Mutbl::Not, u8_ty)).ok().unwrap_or_else(|| unreachable!());
        let tup_elems = from.intern_list(&[u8_ty, ptr_u8]).ok().unwrap_or_else(|| unreachable!());
        let tup = from.intern(PNode::Tuple(tup_elems)).ok().unwrap_or_else(|| unreachable!());
        let adt_args = from.intern_list(&[tup, ptr_u8]).ok().unwrap_or_else(|| unreachable!());
        let adt = from.intern(PNode::Adt(ItemKey(99_999), adt_args)).ok().unwrap_or_else(|| unreachable!());

        let mut into = PortableTys::new_in(alloc);
        let copied_list = copy_ground(from.view(), &[adt, tup, adt], &mut into, alloc).ok().unwrap_or_else(|| unreachable!());
        let copied = into.view().list(copied_list).ok().unwrap_or_else(|| unreachable!());
        assert_eq!(copied.len(), 3);
        assert_eq!(copied[0], copied[2], "duplicate args must map to identical interned PTy");
        assert!(into.view().len() <= 5, "sparse copy must intern only reachable nodes, got {}", into.view().len());
        match into.view().node(copied[0]).ok() {
            Some(PNode::Adt(ItemKey(99_999), l)) => {
                let elems = into.view().list(l).ok().unwrap_or_else(|| unreachable!());
                assert_eq!(elems.len(), 2);
                assert_eq!(elems[0], copied[1]);
            }
            other => panic!("unexpected copied root node: {other:?}"),
        }

        let empty_copied = copy_ground(from.view(), &[], &mut into, alloc).ok().unwrap_or_else(|| unreachable!());
        assert_eq!(into.view().list(empty_copied).ok(), Some(&[][..]));

        let param = from.intern(PNode::Param(0)).ok().unwrap_or_else(|| unreachable!());
        assert_eq!(copy_ground(from.view(), &[param], &mut into, alloc), Err(CopyFail::NotGround { what: "a generic parameter" }));
        assert_eq!(copy_ground(from.view(), &[PTy(999_999)], &mut into, alloc), Err(CopyFail::Malformed));
    }

    #[test]
    fn needs_push_dedups_in_insertion_order() {
        let Ok(frame) = MemFrame::new(blaze_mem::tag::Tag::Infer) else { unreachable!() };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut needs = Needs::new_in(alloc);
        let item = ConstNeed::Item(ItemKey(7));
        let promo_a = ConstNeed::Promoted { owner: ItemKey(1), borrow: ExprId(10) };
        let promo_b = ConstNeed::Promoted { owner: ItemKey(1), borrow: ExprId(11) };

        assert!(needs.push(item, &[PTy(1)]).is_ok());
        assert!(needs.push(item, &[PTy(1)]).is_ok());
        assert!(needs.push(item, &[PTy(2)]).is_ok());
        assert!(needs.push(promo_a, &[PTy(1), PTy(2)]).is_ok());
        assert!(needs.push(promo_b, &[PTy(1), PTy(2)]).is_ok());
        assert!(needs.push(promo_a, &[PTy(1), PTy(2)]).is_ok());

        let got: OwnedVec<'_, (ConstNeed, OwnedVec<'_, PTy>)> = {
            let mut v = OwnedVec::new_in(alloc);
            for (n, a) in needs.iter() {
                let slice = OwnedVec::from_slice_in(a, alloc);
                v.push_in((n, slice));
            }
            v
        };
        assert_eq!(got.len(), 4);
        assert_eq!(got[0].0, item);
        assert_eq!(got[0].1.as_slice(), &[PTy(1)]);
        assert_eq!(got[1].0, item);
        assert_eq!(got[1].1.as_slice(), &[PTy(2)]);
        assert_eq!(got[2].0, promo_a);
        assert_eq!(got[3].0, promo_b);

        needs.clear();
        assert!(needs.is_empty());
        assert!(needs.push(item, &[PTy(1)]).is_ok());
        assert_eq!(needs.iter().count(), 1);
    }
}
