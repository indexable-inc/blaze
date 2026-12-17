//! Instances (crates/blaze-cli/tests/ladder/README.md, rung 5): a generic fn is built once per
//! list of generic arguments it is called with. The arguments live in the program's one
//! *ground table*, a [`PortableTys`] that holds only types with no generic parameter, no hole
//! and no error; two instances are the same exactly when their items and their interned
//! argument lists are equal, so an [`Instance`] is its own identity within a run.
//!
//! [`ground`] carries a type of another table (a body's [`blaze_typeck::Checked`] types, a
//! signature's, a struct's fields) into the ground table, each `Param(i)` replaced by the
//! instance's `args[i]`. It collects only the reachable nodes via a sparse iterative DFS and maps
//! them in ascending index order: a portable table's children have smaller indices than their
//! parents, so no recursion and no `O(table_len)` allocation.

use core::alloc::Allocator;

use blaze_ids::{ContentId, Hasher};
use blaze_own::{Alloc, AllocFailure, Erased, Vec};
use blaze_own::blaze_int::Cast;
use blaze_own::cap::Vec as CapVec;
use crate::guarded::scratch as scratch_vec;
use crate::u32_to_usize;
use blaze_typeck::{BodyView, ItemKey, List, Name, PNode, PTy, PTys, PortableTys, StableHasher};

use crate::{Adts, BuildError, FnTrait};
use crate::layout::LayoutFacts;

/// A fn item and its generic arguments, interned in the ground table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Instance {
    pub item: ItemKey,
    pub args: List,
}

/// An instance's key: the hash of its item's code identity and its ground arguments, written
/// as trees (never as table indices, which depend on what else the table holds). References
/// name an instance by it; the key of the record its build makes is
/// [`crate::vtable::record_key`] of it and the body's trait-shape reads, so equal record keys
/// build equal code and an instance is built once per record key (rules 52, 77).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InstanceKey(pub ContentId);

// Form 3: each argument by its Merkle digest ([`write_trees`]), not its tree's stream.
const INSTANCE_DOMAIN: &str = "blaze-build instance key 3";

/// The key of the instance `args` of the item whose code identity is `code`. `args` is a list
/// of `ground`, which holds no parameter, hole or error ([`ground`] made it).
pub fn instance_key(code: ContentId, args: List, ground: PTys<'_>, scratch: Alloc<'_>) -> Result<InstanceKey, BuildError> {
    let mut h = Hasher::new(INSTANCE_DOMAIN);
    h.id(&code);
    let top = ground.list(args).map_err(BuildError::Erasure)?;
    write_trees(&mut h, top, ground, scratch)?;
    Ok(InstanceKey(h.finish()))
}

const TYPE_ID_DOMAIN: &str = "blaze-build type_id 2";

/// `core::intrinsics::reflection::type_id::<T>()`'s value: the 128 bits `TypeId` holds (its
/// `data` words, little-endian, as `TypeId::as_u128` reads them back). The pinned core: "Gets an
/// identifier which is globally unique to the specified type. This function will return the same
/// value for a type regardless of whichever crate it is invoked in."
///
/// It is the first 128 bits of the BLAKE3 hash, in a domain of its own, of `t`'s tree as
/// [`instance_key`] writes a ground type (rule 30: one form of a type's identity): every node's
/// kind, its item key (a stable, path-derived key, never a table index or an address) or its
/// value, and its children in order. So it is equal on every machine and build for one type and
/// for a type and any alias of it (an alias is resolved before a type is ground), and different
/// for two types but with probability 2^-128. Lifetimes are erased, as `TypeId` requires
/// (`TypeId::of` asks `T: 'static`, and two types differing only in lifetimes are one): a ground
/// type holds no region. One function for every caller: the constant evaluator (blaze-consteval,
/// core's `const { type_id::<T>() }`) and the builder's table row both call it, so the run-time
/// value and the constant are one.
///
/// A known gap, stated: a higher-ranked `for<'a> fn(&'a ())` and `fn(&'static ())` are two
/// types to rustc (core's `any.rs` example), but a ground fn pointer holds no binder, so they
/// hash alike here.
pub fn type_id_hash(t: PTy, ground: PTys<'_>, scratch: Alloc<'_>) -> Result<u128, BuildError> {
    let mut h = Hasher::new(TYPE_ID_DOMAIN);
    write_trees(&mut h, &[t], ground, scratch)?;
    Ok(h.finish().fingerprint().0)
}

/// Writes the ground types `top`: their count, then each one's DIGEST. A node's digest is the
/// hash of its tag, its payload (and a closure's or a coroutine's ordinal), its count of
/// children and each child's digest in order: a Merkle hash of its tree, computed once per
/// DISTINCT type (memo by ground id), so linear in the distinct types `top` reaches, never in
/// its tree. The tree of a type of shared parts is exponentially larger (`(T, T)` doubled 40
/// times is 2^41 nodes; blaze-ladder symbols.rs, "WHY A FOREST"), and hashing it was the next
/// stop after the instance names. Never a table index: two tables give one digest for one
/// structure (rule 25). The one identity form of [`instance_key`] and [`type_id_hash`].
fn write_trees(h: &mut Hasher, top: &[PTy], ground: PTys<'_>, scratch: Alloc<'_>) -> Result<(), BuildError> {
    let count = u64::try_from(top.len()).map_err(|_| BuildError::Malformed { what: "too many ground types" })?;
    h.update(&count.to_le_bytes());
    let mut digests = Digests::new_in(scratch);
    for &t in top {
        let d = digests.of(t, ground)?;
        h.update(&d);
    }
    Ok(())
}

const NODE_DOMAIN: &str = "blaze-build type node 1";

/// One open node of [`Digests::of`]'s walk: its type, its node, where its children are in
/// `kids` and where their digests are in `done`.
#[derive(Clone, Copy)]
struct OpenNode {
    ty: PTy,
    node: PNode,
    kids_at: usize,
    kids_len: usize,
    done_at: usize,
}

/// The digests of one [`write_trees`]: (type, digest) rows found by open addressing over the
/// type's id (0 empty, else row + 1; a power of two long, at most half full), and the walk's
/// stacks. All in the caller's scratch allocator; none outlives the call.
struct Digests<'s> {
    memo: PtyMap<[u8; 32], Alloc<'s>>,
    open: CapVec<OpenNode>,
    kids: CapVec<PTy>,
    done: CapVec<[u8; 32]>,
    /// Nodes hashed: one per distinct type (the linear claim's measure, read by its test).
    #[cfg(test)]
    hashed: u64,
}

impl Drop for Digests<'_> {
    fn drop(&mut self) {
        with alloc = self.memo.slots.alloc {
            self.open.clear_and_free();
            self.kids.clear_and_free();
            self.done.clear_and_free();
        }
    }
}

impl<'s> Digests<'s> {
    fn new_in(scratch: Alloc<'s>) -> Digests<'s> {
        Digests {
            memo: PtyMap::new_in(scratch),
            open: CapVec::new(),
            kids: CapVec::new(),
            done: CapVec::new(),
            #[cfg(test)]
            hashed: 0,
        }
    }

    /// `t`'s digest: post-order, children in order, by a stack of open nodes (no recursion);
    /// a type met again is its memo.
    fn of(&mut self, t: PTy, ground: PTys<'_>) -> Result<[u8; 32], BuildError> {
        if let Some(d) = self.memo.get(t) {
            return Ok(d);
        }
        self.open_node(t, ground)?;
        let mut last = [0u8; 32];
        while let Some(&o) = self.open.last() {
            let have = self.done.len() - o.done_at;
            if have < o.kids_len {
                let &child = self.kids.get(o.kids_at + have)
                    .ok_or(BuildError::Malformed { what: "a missing type child during hashing" })?;
                // Digests are memoized only at completion. A back edge would
                // otherwise keep reopening an unfinished node indefinitely.
                if child.0 >= o.ty.0 {
                    return Err(BuildError::Malformed { what: "a child after its parent" });
                }
                match self.memo.get(child) {
                    Some(d) => { with alloc = self.memo.slots.alloc { self.done.push(d); } }
                    None => self.open_node(child, ground)?,
                }
                continue;
            }
            let (tag, payload, ordinal) = node_head(o.node)?;
            let mut h = Hasher::new(NODE_DOMAIN);
            h.update(&[tag]).update(&payload.to_le_bytes());
            if let Some(ordinal) = ordinal {
                h.update(&ordinal.to_le_bytes());
            }
            if let PNode::ExProj { name, .. } = o.node {
                h.update(&name.0.to_le_bytes());
            }
            let count = u64::try_from(o.kids_len)
                .map_err(|_| BuildError::Malformed { what: "too many children for a type digest" })?;
            h.update(&count.to_le_bytes());
            for child in self.done.get(o.done_at..)
                .ok_or(BuildError::Malformed { what: "a missing child digest" })? {
                h.update(child);
            }
            let d = h.finish().0;
            #[cfg(test)]
            {
                self.hashed += 1;
            }
            self.memo.set(o.ty, d);
            self.kids.truncate(o.kids_at);
            self.done.truncate(o.done_at);
            self.open.pop();
            if !self.open.is_empty() {
                with alloc = self.memo.slots.alloc { self.done.push(d); }
            }
            last = d;
        }
        Ok(last)
    }

    /// `t` opened: its node read and checked to have a ground form, its children stacked.
    fn open_node(&mut self, t: PTy, ground: PTys<'_>) -> Result<(), BuildError> {
        let node = ground.node(t).map_err(BuildError::Erasure)?;
        node_head(node)?;
        let kids_at = self.kids.len();
        with alloc = self.memo.slots.alloc {
            each_child_cap(ground, node, &mut self.kids)?;
            let kids_len = self.kids.len() - kids_at;
            self.open.push(OpenNode { ty: t, node, kids_at, kids_len, done_at: self.done.len() });
        }
        Ok(())
    }
}

/// A node's tag, payload and (a closure's or a coroutine's) ordinal, as its digest holds them;
/// a type with no ground form refused by name.
fn node_head(node: PNode) -> Result<(u8, u128, Option<u32>), BuildError> {
    let (tag, payload, ordinal): (u8, u128, Option<u32>) = match node {
        PNode::Bool => (0, 0, None),
        PNode::Char => (1, 0, None),
        PNode::Int(i) => (2, u128::from(i.code()), None),
        PNode::Uint(u) => (3, u128::from(u.code()), None),
        PNode::Float(f) => (4, match f {
            blaze_typeck::FloatTy::F16 => 0,
            blaze_typeck::FloatTy::F32 => 1,
            blaze_typeck::FloatTy::F64 => 2,
            blaze_typeck::FloatTy::F128 => 3,
        }, None),
        PNode::Str => (5, 0, None),
        PNode::Never => (6, 0, None),
        PNode::Tuple(_) => (7, 0, None),
        PNode::Record(s, _) => (25, u128::from(s.0), None),
        PNode::Union(_) => (26, 0, None),
        PNode::Ref(m, _) => (8, u128::from(m == blaze_typeck::Mutbl::Mut), None),
        PNode::OutRef(_) => (27, 0, None),
        PNode::Ptr(m, _) => (9, u128::from(m == blaze_typeck::Mutbl::Mut), None),
        // The length is the second child, a `ConstValue`.
        PNode::Array(..) => (10, 0, None),
        PNode::Slice(_) => (11, 0, None),
        // A pattern type: its base, then its canonical ranges' values, are its children.
        PNode::Pat(..) => (15, 0, None),
        PNode::Adt(key, _) => (12, key.0, None),
        PNode::FnDef(key, _) => (13, key.0, None),
        // A const generic argument: its bits; its type is its one child.
        PNode::ConstValue { bits, .. } => (14, bits, None),
        // A trait object (a generic fn at `T = dyn Tr`, `drop_in_place::<dyn Tr>`): its
        // predicates in their one order are its children; each names its trait by key.
        PNode::Dynamic(_) => (16, 0, None),
        PNode::ExTrait(key, _) => (17, key.0, None),
        // Retire tag 18, which overlaid the name on the high half of the trait key.
        // Tag 28 carries the full key followed by the name in Digests::of.
        PNode::ExProj { trait_, .. } => (28, trait_.0, None),
        PNode::ExAuto(key) => (19, key.0, None),
        // An extern type, by its item (no children). A tag no earlier node had, so no key
        // made before it changes.
        PNode::Foreign(key) => (24, key.0, None),
        // A closure (typeck.md, "A closure's identity"): its owner and its ORDINAL among the
        // owner body's closures (never a body-local expression id); its children the owner's
        // arguments. Its signature, kind and environment are facts of that identity.
        PNode::Closure { owner, ordinal, .. } => (20, owner.0, Some(ordinal)),
        // A fn pointer (`Fn::call` at `[fn(u64) -> u64, (u64,)]`, lib.rs `build_fn_shim`; a
        // generic fn at `T = fn(..)`): its header (ABI and safety, one byte) is part of the type;
        // its children the inputs, then the output.
        PNode::FnPtr(_, header) => (21, u128::from(header.bits()), None),
        // A coroutine (coroutine.rs, the module doc), by identity as a closure is: its owner and
        // its ORDINAL among the owner body's async blocks; its children the owner's arguments.
        // Its output and state are facts of that identity. A future still named by its
        // expression never reaches a ground table (`ground` refuses it).
        PNode::Coroutine { owner, ordinal, .. } => (23, owner.0, Some(ordinal)),
        PNode::Future(..) => {
            return Err(BuildError::UnsupportedSig {
                what: "an async block's future named by its expression in an instance's arguments (only its identity, `PNode::Coroutine`, crosses a body: coroutine.rs)",
            });
        }
        PNode::Alias { .. } | PNode::Opaque(..) | PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error => {
            return Err(BuildError::Malformed { what: "a type with no ground form in an instance's arguments" });
        }
    };
    Ok((tag, payload, ordinal))
}

/// The key of the instance of fn `code` at `args` (a list of `ground`), covering what each
/// projection of the fn's own types `from` normalizes to at those arguments: two instances that
/// differ only there (an impl's `type Item` edited) never share a key. Made as [`instance_key`]
/// over `args` followed by each projection's normalized type, in `from`'s index order; the
/// argument count is part of the hash and fixed by `code`, so the list is unambiguous, and a fn
/// with no projection keys exactly as [`instance_key`] keys it.
pub fn instance_key_normalized(
    code: ContentId,
    args: List,
    from: PTys<'_>,
    ground: &mut PortableTys<'_>,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
) -> Result<InstanceKey, BuildError> {
    instance_key_normalized_own(code, args, from, None, ground, facts, scratch)
}

/// Like [`instance_key_normalized`], rewriting any `PNode::Future` of `own`'s body inside a
/// projection to its `PNode::Coroutine` identity before normalizing.
pub fn instance_key_normalized_own(
    code: ContentId,
    args: List,
    from: PTys<'_>,
    own: Option<&BodyView<'_>>,
    ground: &mut PortableTys<'_>,
    facts: &dyn LayoutFacts,
    scratch: Alloc<'_>,
) -> Result<InstanceKey, BuildError> {
    with alloc = scratch {
        let mut all = scratch_vec(CapVec::new(), scratch);
        all.extend_from_slice(ground.view().list(args).map_err(BuildError::Erasure)?);
        let given = all.len();
        for (at, node) in from.nodes().enumerate() {
            if matches!(node, PNode::Alias { .. }) {
                let given_args = all.get(..given).ok_or(BuildError::Malformed { what: "an instance's arguments past the ground table" })?;
                let ty = PTy(u32::try_from(at).map_err(|_| BuildError::Malformed { what: "a type index past u32" })?);
                let normalized = match own {
                    Some(body) => crate::instance::ground_own(from, ty, given_args, body, ground, scratch, facts)?,
                    None => crate::instance::ground(from, ty, given_args, ground, scratch, facts)?,
                };
                all.push(normalized);
            }
        }
        if all.len() == given {
            return instance_key(code, args, ground.view(), scratch);
        }
        let list = ground.intern_list(&all).map_err(BuildError::Erasure)?;
        instance_key(code, list, ground.view(), scratch)
    }
}

/// The callable entry for a closure, including the entry used for a function pointer.
pub(crate) fn closure_method_instance(
    closure: PTy,
    which: FnTrait,
    ground: &mut PortableTys<'_>,
    adts: &dyn Adts,
    scratch: Alloc<'_>,
) -> Result<Instance, BuildError> {
    let malformed = |what| BuildError::Malformed { what };
    let PNode::Closure { owner, ordinal, args } = ground.view().node(closure)
        .map_err(BuildError::Erasure)?
    else {
        return Err(malformed("a closure method on a non-closure type"));
    };
    let facts = adts.facts().closure(owner, ordinal)
        .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
    let name = match which {
        FnTrait::Fn => "call",
        FnTrait::FnMut => "call_mut",
        FnTrait::FnOnce => "call_once",
    };
    let item = adts.fn_trait_method(which).ok_or(BuildError::NoLangFn { expr: None, name })?;
    let PNode::FnPtr(sig, _) = facts.types.node(facts.sig)
        .map_err(BuildError::Erasure)?
    else {
        return Err(malformed("a closure signature that is not a function type"));
    };
    let signature = facts.types.list(sig).map_err(BuildError::Erasure)?;
    let (_, inputs) = signature.split_last()
        .ok_or(malformed("a closure signature without an output"))?;
    with alloc = scratch {
        let mut substitutions = scratch_vec(CapVec::new(), scratch);
        substitutions.extend_from_slice(ground.view().list(args)
            .map_err(BuildError::Erasure)?);
        let mut arguments = scratch_vec(CapVec::new(), scratch);
        for &input in inputs {
            arguments.push(crate::ground(facts.types, input, &substitutions, ground, scratch, adts.facts())?);
        }
        let arguments = ground.intern_list(&arguments)
            .map_err(BuildError::Erasure)?;
        let tuple = ground.intern(PNode::Tuple(arguments))
            .map_err(BuildError::Erasure)?;
        let args = ground.intern_list(&[closure, tuple])
            .map_err(BuildError::Erasure)?;
        Ok(Instance { item, args })
    }
}

/// The list a closure's `Fn*` method instance `instance` (`[closure, (A..)]`, its item the trait
/// method) is keyed by, over its OWNER's code identity: the owner's arguments first (so the
/// owner's projections normalize at them), then the method as a `FnDef`, then the instance's own
/// arguments. Never equal to an owner's own list: it is longer, and the count is hashed. The one
/// form (rule 30) of the run's instance keys (blaze-ladder run.rs) and of the constant
/// evaluator's fn pointers (blaze-consteval's `ClosureFnPointer`), so a record's fn word names
/// the slot the run builds.
pub fn closure_method_key_args(instance: Instance, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<List, BuildError> {
    with alloc = scratch {
        let mut own = scratch_vec(CapVec::new(), scratch);
        own.extend_from_slice(ground.view().list(instance.args).map_err(BuildError::Erasure)?);
        let of = own
            .first()
            .and_then(|&t| crate::closure_of(ground.view(), t))
            .ok_or(BuildError::Malformed { what: "a closure method instance whose self is not a closure" })?;
        let mut all = scratch_vec(CapVec::new(), scratch);
        all.extend_from_slice(ground.view().list(of.owner_args).map_err(BuildError::Erasure)?);
        all.push(ground.intern(PNode::FnDef(instance.item, List::EMPTY)).map_err(BuildError::Erasure)?);
        all.extend_from_slice(&own);
        ground.intern_list(&all).map_err(BuildError::Erasure)
    }
}

/// Synthetic item key naming the `ReifyShim` of a `#[track_caller]` fn item taken as a fn
/// pointer: `Instance { item: REIFY_SHIM_ITEM, args: [PNode::FnDef(target, target_args)] }`.
///
/// The shim has the plain fn pointer ABI (no hidden `&Location` parameter), materializes a
/// `Location` row for `target`'s own definition site (`Adts::def_site(target)`), and calls
/// `target` directly with that location passed last.
pub use crate::synthetic_item::REIFY_SHIM_ITEM;

/// The `ReifyShim` instance of `#[track_caller]` fn `callee`:
/// `Instance { item: REIFY_SHIM_ITEM, args: [PNode::FnDef(callee.item, callee.args)] }`.
pub fn reify_shim_instance(callee: Instance, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
    let fn_ty = ground.intern(PNode::FnDef(callee.item, callee.args)).map_err(BuildError::Erasure)?;
    let args = ground.intern_list(&[fn_ty]).map_err(BuildError::Erasure)?;
    Ok(Instance { item: REIFY_SHIM_ITEM, args })
}

/// If `instance` is a `ReifyShim` (`item == REIFY_SHIM_ITEM`, `args == [FnDef(target, args)]`),
/// returns the underlying tracked fn `Instance`.
pub fn reify_shim_of(instance: Instance, ground: PTys<'_>) -> Option<Instance> {
    if instance.item != REIFY_SHIM_ITEM {
        return None;
    }
    let &[fn_ty] = ground.list(instance.args).ok()? else { return None };
    let PNode::FnDef(item, args) = ground.get(fn_ty).copied()? else { return None };
    Some(Instance { item, args })
}

/// The list a `ReifyShim` for `target` is keyed by over `target`'s code identity: `target`'s own
/// arguments first (so any projection in `target`'s checked types normalizes at them), then
/// `REIFY_SHIM_ITEM` as a `FnDef`. Never equal to `target`'s own list: it is one longer, and the
/// count is hashed.
pub fn reify_shim_key_args(target: Instance, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<List, BuildError> {
    with alloc = scratch {
        let mut all = scratch_vec(CapVec::new(), scratch);
        all.extend_from_slice(ground.view().list(target.args).map_err(BuildError::Erasure)?);
        all.push(ground.intern(PNode::FnDef(REIFY_SHIM_ITEM, List::EMPTY)).map_err(BuildError::Erasure)?);
        ground.intern_list(&all).map_err(BuildError::Erasure)
    }
}

/// Synthetic item key naming the by-value `self` vtable shim of a trait method dispatched
/// through a trait object (`FnOnce::call_once` on `Box<dyn FnOnce<Args>>`):
/// `Instance { item: VTABLE_SHIM_ITEM, args: [PNode::FnDef(target.item, target.args)] }`.
///
/// The shim takes `(data_ptr: *mut Self, args..)` where `data_ptr` points to the concrete
/// receiver in memory (e.g. a `Box`'s heap allocation), reads/moves the concrete `Self` out by
/// value according to its Rust ABI, and calls `target` directly.
pub use crate::synthetic_item::VTABLE_SHIM_ITEM;

/// The `VTableShim` instance wrapping concrete by-value callee `callee`:
/// `Instance { item: VTABLE_SHIM_ITEM, args: [PNode::FnDef(callee.item, callee.args)] }`.
pub fn vtable_shim_instance(callee: Instance, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
    let fn_ty = ground.intern(PNode::FnDef(callee.item, callee.args)).map_err(BuildError::Erasure)?;
    let args = ground.intern_list(&[fn_ty]).map_err(BuildError::Erasure)?;
    Ok(Instance { item: VTABLE_SHIM_ITEM, args })
}

/// If `instance` is a `VTableShim` (`item == VTABLE_SHIM_ITEM`, `args == [FnDef(target, args)]`),
/// returns the underlying concrete callee `Instance`.
pub fn vtable_shim_of(instance: Instance, ground: PTys<'_>) -> Option<Instance> {
    if instance.item != VTABLE_SHIM_ITEM {
        return None;
    }
    let &[fn_ty] = ground.list(instance.args).ok()? else { return None };
    let PNode::FnDef(item, args) = ground.get(fn_ty).copied()? else { return None };
    Some(Instance { item, args })
}

/// The list a `VTableShim` for `target` is keyed by over its tabled owner's code identity:
/// `VTABLE_SHIM_ITEM` as a `FnDef`, `target.item` as a `FnDef`, then `target.args`. Distinct
/// from the owner's own list, any `FnShim`, any `ReifyShim`, and any closure method list.
pub fn vtable_shim_key_args(target: Instance, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<List, BuildError> {
    with alloc = scratch {
        let mut all = scratch_vec(CapVec::new(), scratch);
        all.push(ground.intern(PNode::FnDef(VTABLE_SHIM_ITEM, List::EMPTY)).map_err(BuildError::Erasure)?);
        all.push(ground.intern(PNode::FnDef(target.item, List::EMPTY)).map_err(BuildError::Erasure)?);
        all.extend_from_slice(ground.view().list(target.args).map_err(BuildError::Erasure)?);
        ground.intern_list(&all).map_err(BuildError::Erasure)
    }
}

/// Synthetic item key naming the test report shim of a `#[test]` fn returning a `T: Termination`
/// other than `()` (docs/plan/design/test.md, piece 8):
/// `Instance { item: TEST_REPORT_SHIM_ITEM, args: [PNode::FnDef(test, List::EMPTY)] }`.
///
/// The shim has C `main`'s signature `extern "C" fn(argc: i32, argv: *const *const c_char) -> i32`,
/// ignores its arguments, calls `test()`, passes the returned value to
/// `<R as Termination>::report`, and returns the resulting `ExitCode` byte zero-extended to `i32`.
pub use crate::synthetic_item::TEST_REPORT_SHIM_ITEM;

/// The test report shim instance wrapping monomorphic test fn `test`:
/// `Instance { item: TEST_REPORT_SHIM_ITEM, args: [PNode::FnDef(test, List::EMPTY)] }`.
pub fn test_report_shim_instance(test: ItemKey, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
    let fn_ty = ground.intern(PNode::FnDef(test, List::EMPTY)).map_err(BuildError::Erasure)?;
    let args = ground.intern_list(&[fn_ty]).map_err(BuildError::Erasure)?;
    Ok(Instance { item: TEST_REPORT_SHIM_ITEM, args })
}

/// If `instance` is a test report shim (`item == TEST_REPORT_SHIM_ITEM`,
/// `args == [FnDef(test, [])]`), returns the underlying test fn `ItemKey`.
pub fn test_report_shim_of(instance: Instance, ground: PTys<'_>) -> Option<ItemKey> {
    if instance.item != TEST_REPORT_SHIM_ITEM {
        return None;
    }
    let &[fn_ty] = ground.list(instance.args).ok()? else { return None };
    let PNode::FnDef(item, args) = ground.get(fn_ty).copied()? else { return None };
    (args.len == 0).then_some(item)
}

/// The list a test report shim for `test` is keyed by over `test`'s code identity:
/// `[FnDef(TEST_REPORT_SHIM_ITEM, [])]`. Distinct from `test`'s own empty argument list.
pub fn test_report_shim_key_args(ground: &mut PortableTys<'_>) -> Result<List, BuildError> {
    let marker = ground.intern(PNode::FnDef(TEST_REPORT_SHIM_ITEM, List::EMPTY)).map_err(BuildError::Erasure)?;
    ground.intern_list(&[marker]).map_err(BuildError::Erasure)
}

/// Synthetic item key naming a monomorphic region outlined from a generic function body
/// (Phase 1A MIR/body monomorphic region outlining):
/// The ground arguments carry the owner, region ordinal, region key and capability ABI
/// (see [`mono_outline_instance`]).
///
/// Carries ZERO generic substitutions (`owner`'s args are `List::EMPTY`), so every
/// monomorphization `(owner, [T1])`, `(owner, [T2])`, `(owner, [T3])` calls the EXACT SAME single
/// monomorphic `Instance` and compiles/caches the shared region body 1× (Rules 21, 25).
pub use crate::synthetic_item::MONO_OUTLINE_ITEM;

/// Decoded identity of a [`MONO_OUTLINE_ITEM`] instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MonoOutlineTarget {
    /// The generic function item whose body defines this outlined monomorphic region.
    pub owner: ItemKey,
    /// Region ordinal within `owner` (`0, 1, ...`).
    pub region_index: u32,
    /// Deterministic, content-addressed, item-relative synthetic key of the region (zero host
    /// paths, zero generic substs).
    pub region_key: ItemKey,
    /// Ground capability ABI, shared by the call and the helper entry.
    pub caps: crate::UsingCapList,
}

/// Constructs the shared monomorphic [`Instance`] for outlined region `target`:
/// `[FnDef(owner, []), ConstValue(usize, region_index), ConstValue(u128, region_key), ConstValue(u32, caps)]`.
pub fn mono_outline_instance(target: MonoOutlineTarget, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
    let args = mono_outline_args(target.owner, target, ground)?;
    Ok(Instance { item: MONO_OUTLINE_ITEM, args })
}

fn mono_outline_args(owner: ItemKey, target: MonoOutlineTarget, ground: &mut PortableTys<'_>) -> Result<List, BuildError> {
    let bits = target.caps.encode_bits().ok_or(BuildError::Malformed {
        what: "a custom capability in a ground outline ABI",
    })?;
    let owner_fn = ground.intern(PNode::FnDef(owner, List::EMPTY)).map_err(BuildError::Erasure)?;
    let usize_ty = ground.intern(PNode::Uint(blaze_typeck::UintTy::Usize)).map_err(BuildError::Erasure)?;
    let u128_ty = ground.intern(PNode::Uint(blaze_typeck::UintTy::U128)).map_err(BuildError::Erasure)?;
    let idx_val = ground.intern(PNode::ConstValue { ty: usize_ty, bits: u128::from(target.region_index) }).map_err(BuildError::Erasure)?;
    let key_val = ground.intern(PNode::ConstValue { ty: u128_ty, bits: target.region_key.0 }).map_err(BuildError::Erasure)?;
    let u32_ty = ground.intern(PNode::Uint(blaze_typeck::UintTy::U32)).map_err(BuildError::Erasure)?;
    let caps_val = ground.intern(PNode::ConstValue { ty: u32_ty, bits: u128::from(bits) }).map_err(BuildError::Erasure)?;
    ground.intern_list(&[owner_fn, idx_val, key_val, caps_val]).map_err(BuildError::Erasure)
}

/// If `instance` is a [`MONO_OUTLINE_ITEM`] instance, returns its decoded [`MonoOutlineTarget`].
pub fn mono_outline_of(instance: Instance, ground: PTys<'_>) -> Option<MonoOutlineTarget> {
    if instance.item != MONO_OUTLINE_ITEM {
        return None;
    }
    let &[owner_ty, idx_ty, key_ty, caps_ty] = ground.list(instance.args).ok()? else { return None };
    let PNode::FnDef(owner, owner_args) = ground.get(owner_ty).copied()? else { return None };
    if owner_args.len != 0 {
        return None;
    }
    let PNode::ConstValue { ty: idx_ty, bits: idx_bits } = ground.get(idx_ty).copied()? else { return None };
    let PNode::ConstValue { ty: key_ty, bits: key_bits } = ground.get(key_ty).copied()? else { return None };
    let PNode::ConstValue { ty, bits } = ground.get(caps_ty).copied()? else { return None };
    if ground.get(idx_ty).copied()? != PNode::Uint(blaze_typeck::UintTy::Usize)
        || ground.get(key_ty).copied()? != PNode::Uint(blaze_typeck::UintTy::U128)
        || ground.get(ty).copied()? != PNode::Uint(blaze_typeck::UintTy::U32)
    {
        return None;
    }
    let caps = crate::UsingCapList::from_bits(u32::try_from(bits).ok()?)?;
    let region_index = u32::try_from(idx_bits).ok()?;
    Some(MonoOutlineTarget { owner, region_index, region_key: ItemKey(key_bits), caps })
}

/// The list a [`MONO_OUTLINE_ITEM`] target is keyed by over `target.owner`'s code identity:
/// Uses the synthetic marker in place of the owner and includes its ground capability ABI.
/// Contains ZERO generic substs and covers both `owner`'s code identity and the region's content
/// hash (Rule 21, Rule 25).
pub fn mono_outline_key_args(target: MonoOutlineTarget, ground: &mut PortableTys<'_>) -> Result<List, BuildError> {
    mono_outline_args(MONO_OUTLINE_ITEM, target, ground)
}

/// Synthetic item key naming the 1× compiled witness-parameterized generic body
/// (Phase 2 reference/Box witness-table generics):
/// `Instance { item: WITNESS_BODY_ITEM, args: [FnDef(owner, erased_args), Tuple([Tuple([ConstValue(usize, param_idx), Dynamic([ExTrait(principal, trait_args)])]), ...])] }`.
///
/// Encoding each bound inside `PNode::Dynamic([PNode::ExTrait(principal, trait_args)])` lets
/// `held_owners_slice` automatically demand `FrontEnd::object_table(principal)` before lowering
/// and keeps the instance name 100% self-describing across `symbols.rs` and `body_ids::each_item`
/// with zero key collision against monomorphic `(owner, concrete_args)` (Rules 21, 25).
pub use crate::synthetic_item::WITNESS_BODY_ITEM;

/// Decoded identity of a [`WITNESS_BODY_ITEM`] instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct WitnessBodyTarget {
    /// The generic function item whose body is compiled once with hidden `*const PolyWitness` params.
    pub owner: ItemKey,
    /// Ground arguments for `owner` with every witness-erased `Param(p)` replaced by `OpaqueThin`.
    pub erased_args: List,
    /// Active witness bounds in deterministic order (the first `bound_count` entries).
    pub bounds: [crate::vtable::PolyWitnessBound; crate::vtable::MAX_WITNESS_BOUNDS],
    /// Number of valid entries in `bounds` (`1..=MAX_WITNESS_BOUNDS`).
    pub bound_count: u8,
}

impl WitnessBodyTarget {
    /// A malformed count exposes no bounds. Witness construction rejects empty lists.
    #[inline]
    pub fn bounds(&self) -> &[crate::vtable::PolyWitnessBound] {
        self.bounds.get(..usize::from(self.bound_count)).unwrap_or(&[])
    }
}

/// Constructs the shared 1× [`WITNESS_BODY_ITEM`] [`Instance`] for `owner` at `erased_args`
/// carrying hidden witness tables for `bounds` (`1..=MAX_WITNESS_BOUNDS`).
pub fn witness_body_instance(
    owner: ItemKey,
    erased_args: List,
    bounds: &[crate::vtable::PolyWitnessBound],
    ground: &mut PortableTys<'_>,
) -> Result<Instance, BuildError> {
    if bounds.is_empty() || bounds.len() > crate::vtable::MAX_WITNESS_BOUNDS {
        return Err(BuildError::Malformed { what: "poly-witness bound count out of range (1..=MAX_WITNESS_BOUNDS)" });
    }
    let erased = ground.view().list(erased_args)
        .map_err(BuildError::Erasure)?;
    if bounds.iter().any(|b| u32_to_usize(b.param_index) >= erased.len()) {
        return Err(BuildError::Malformed { what: "a poly-witness bound param index past erased args" });
    }
    let owner_fn = ground.intern(PNode::FnDef(owner, erased_args)).map_err(BuildError::Erasure)?;
    let usize_ty = ground.intern(PNode::Uint(blaze_typeck::UintTy::Usize)).map_err(BuildError::Erasure)?;
    let mut encoded_bounds = [PTy(0); crate::vtable::MAX_WITNESS_BOUNDS];
    let encoded = encoded_bounds.get_mut(..bounds.len())
        .ok_or(BuildError::Malformed { what: "too many poly-witness bounds" })?;
    for (slot, b) in encoded.iter_mut().zip(bounds) {
        let param_val = ground
            .intern(PNode::ConstValue { ty: usize_ty, bits: u128::from(b.param_index) })
            .map_err(BuildError::Erasure)?;
        let principal_ex = ground.intern(PNode::ExTrait(b.principal, b.args)).map_err(BuildError::Erasure)?;
        let ex_list = ground.intern_list(&[principal_ex]).map_err(BuildError::Erasure)?;
        let dyn_ty = ground.intern(PNode::Dynamic(ex_list)).map_err(BuildError::Erasure)?;
        let pair_list = ground.intern_list(&[param_val, dyn_ty]).map_err(BuildError::Erasure)?;
        *slot = ground.intern(PNode::Tuple(pair_list)).map_err(BuildError::Erasure)?;
    }
    let bounds_list = ground.intern_list(encoded).map_err(BuildError::Erasure)?;
    let bounds_tuple = ground.intern(PNode::Tuple(bounds_list)).map_err(BuildError::Erasure)?;
    let args = ground.intern_list(&[owner_fn, bounds_tuple]).map_err(BuildError::Erasure)?;
    Ok(Instance { item: WITNESS_BODY_ITEM, args })
}

/// If `instance` is a [`WITNESS_BODY_ITEM`] instance, returns its decoded [`WitnessBodyTarget`].
pub fn witness_body_of(instance: Instance, ground: PTys<'_>) -> Option<WitnessBodyTarget> {
    if instance.item != WITNESS_BODY_ITEM {
        return None;
    }
    let &[owner_ty, bounds_ty] = ground.list(instance.args).ok()? else { return None };
    let PNode::FnDef(owner, erased_args) = ground.get(owner_ty).copied()? else { return None };
    let erased = ground.list(erased_args).ok()?;
    let PNode::Tuple(bounds_list) = ground.get(bounds_ty).copied()? else { return None };
    let entries = ground.list(bounds_list).ok()?;
    if entries.is_empty() || entries.len() > crate::vtable::MAX_WITNESS_BOUNDS {
        return None;
    }
    let mut bounds = [crate::vtable::PolyWitnessBound {
        param_index: 0,
        principal: ItemKey(0),
        args: List::EMPTY,
    }; crate::vtable::MAX_WITNESS_BOUNDS];
    for (slot, &entry_ty) in bounds.iter_mut().zip(entries) {
        let PNode::Tuple(pair_list) = ground.get(entry_ty).copied()? else { return None };
        let &[param_ty, dyn_ty] = ground.list(pair_list).ok()? else { return None };
        let PNode::ConstValue { ty, bits } = ground.get(param_ty).copied()? else { return None };
        let Ok(PNode::Uint(blaze_typeck::UintTy::Usize)) = ground.node(ty) else { return None };
        let param_index = u32::try_from(bits).ok()?;
        erased.get(u32_to_usize(param_index))?;
        let PNode::Dynamic(ex_list) = ground.get(dyn_ty).copied()? else { return None };
        let &[ex_ty] = ground.list(ex_list).ok()? else { return None };
        let PNode::ExTrait(principal, args) = ground.get(ex_ty).copied()? else { return None };
        *slot = crate::vtable::PolyWitnessBound { param_index, principal, args };
    }
    Some(WitnessBodyTarget {
        owner,
        erased_args,
        bounds,
        bound_count: u8::try_from(entries.len()).ok()?,
    })
}

/// The list a [`WITNESS_BODY_ITEM`] target is keyed by over `target.owner`'s code identity.
/// Distinct from `owner`'s monomorphic argument list and every other synthetic shim (Rule 21).
pub fn witness_body_key_args(
    target: &WitnessBodyTarget,
    ground: &mut PortableTys<'_>,
) -> Result<List, BuildError> {
    let marker = ground.intern(PNode::FnDef(WITNESS_BODY_ITEM, List::EMPTY)).map_err(BuildError::Erasure)?;
    let inst = witness_body_instance(target.owner, target.erased_args, target.bounds(), ground)?;
    let &[owner_ty, bounds_ty] = ground
        .view()
        .list(inst.args)
        .map_err(BuildError::Erasure)?
    else {
        return Err(BuildError::Malformed { what: "witness body args malformed" });
    };
    ground.intern_list(&[marker, owner_ty, bounds_ty]).map_err(BuildError::Erasure)
}

const MAX_RPITIT_NODES: usize = 1 << 16;
const RPITIT_BAD_EDGE: &str = "a return type child does not precede its parent in the type table";
const RPITIT_PAST: &str = "its return type names a type past the heads' type table";

/// Visit return positions first. Opaque arguments still need edge validation, but an
/// opaque reached only through those arguments has no independent return position.
fn walk_rpitit(
    types: PTys<'_>,
    root: PTy,
    scratch: Alloc<'_>,
    mut visit: impl FnMut(ItemKey, PTy, List),
) -> Result<(), &'static str> {
    with alloc = scratch {
        let mut work = scratch_vec(CapVec::new(), scratch);
        let mut arguments = scratch_vec(CapVec::new(), scratch);
        let mut seen = PtyMap::new_in(scratch);
        work.push(root);
        loop {
            let positions = !work.is_empty();
            let pending = if positions { &mut work } else { &mut arguments };
            let Some(t) = pending.pop() else { break };
            if seen.get(t).is_some() {
                continue;
            }
            if seen.len() == MAX_RPITIT_NODES {
                return Err("its return type has more type nodes than one walk visits (rule 18)");
            }
            seen.set(t, ());
            let node = types.node(t).map_err(|_| RPITIT_PAST)?;
            let pending = if positions && !matches!(node, PNode::Opaque(..)) {
                &mut work
            } else {
                &mut arguments
            };
            let at = pending.len();
            rpitit_children(types, node, pending).map_err(|_| RPITIT_PAST)?;
            let children = pending.get_mut(at..).ok_or(RPITIT_PAST)?;
            if children.iter().any(|child| child.0 >= t.0) {
                return Err(RPITIT_BAD_EDGE);
            }
            children.reverse();
            if positions {
                if let PNode::Opaque(k, args) = node {
                    visit(k, t, args);
                }
            }
        }
        Ok(())
    }
}

/// The synthetic associated type's name for the trait fn's opaque `opaque`.
pub fn rpitit_name(opaque: ItemKey) -> Name {
    let mut h = StableHasher::new("blaze front2 rpitit: a required trait fn's impl Trait as an associated type");
    h.u128(opaque.0);
    Name(h.finish())
}

/// Append each distinct opaque's key, type and arguments in return type order.
/// Opaque arguments identify the opaque. Its bounds have no position in the return type.
/// Callers select the opaques owned by the method whose signature they are reading.
pub fn rpitit_opaques(
    types: PTys<'_>,
    output: PTy,
    out: &mut Vec<(ItemKey, PTy, List), Alloc<'_>>,
    scratch: Alloc<'_>,
) -> Result<(), &'static str> {
    let mut keys = IndexSlots::new_in(scratch);
    let hash = |row: &(ItemKey, PTy, List)| hash_item_key(row.0);
    // The first insertion indexes the entire existing slice when above the linear limit.
    if let Some(row) = out.last() {
        keys.record_push(out, out.len() - 1, hash(row), hash);
    }
    walk_rpitit(types, output, scratch, |k, t, args| {
        let h = hash_item_key(k);
        if keys.find_by(out, h, |row| row.0 == k).is_none() {
            let i = out.len();
            out.push((k, t, args));
            keys.record_push(out, i, h, hash);
        }
    })
}

/// Find the type in the impl method's return `imp` that corresponds to opaque `o` in
/// the trait method's return `tr`. Descend only through matching constructors and arities.
/// The result belongs to `iv` and still uses the impl method's generic parameters.
/// Both synthetic associated types and instance layout use this correspondence.
pub fn rpitit_place(tv: PTys<'_>, tr: PTy, iv: PTys<'_>, imp: PTy, o: ItemKey, alloc: Alloc<'_>) -> Result<PTy, &'static str> {
    const PAST: &str = "its return type or its trait fn's names a type past the heads' type table";
    with alloc = alloc {
        let mut work = scratch_vec(CapVec::new(), alloc);
        let mut a = scratch_vec(CapVec::new(), alloc);
        let mut b = scratch_vec(CapVec::new(), alloc);
        work.push((tr, imp));
        // The same trait node may be paired with different implementation nodes.
        let mut seen = scratch_vec(CapVec::new(), alloc);
        let mut index = IndexSlots::new_in(alloc);
        let hash = |&(t, i): &(PTy, PTy)| (u64::from(t.0) << 32) | u64::from(i.0);
        while let Some((t, i)) = work.pop() {
            let pair = (t, i);
            let h = hash(&pair);
            if index.find_by(&seen, h, |p| *p == pair).is_some() {
                continue;
            }
            if seen.len() == MAX_RPITIT_NODES {
                return Err("its return type has more type nodes than one walk visits (rule 18)");
            }
            seen.push(pair);
            index.record_push(&seen, seen.len() - 1, h, hash);
            let (nt, ni) = (tv.node(t).map_err(|_| PAST)?, iv.node(i).map_err(|_| PAST)?);
            if let PNode::Opaque(k, _) = nt {
                if k == o {
                    walk_rpitit(tv, t, alloc, |_, _, _| {})?;
                    walk_rpitit(iv, i, alloc, |_, _, _| {})?;
                    return Ok(i);
                }
                continue;
            }
            if !same_head(nt, ni) {
                continue;
            }
            a.clear();
            b.clear();
            rpitit_children(tv, nt, &mut a).map_err(|_| PAST)?;
            rpitit_children(iv, ni, &mut b).map_err(|_| PAST)?;
            if a.len() != b.len() {
                continue;
            }
            for (&x, &y) in a.iter().zip(b.iter()) {
                if x.0 >= t.0 || y.0 >= i.0 {
                    return Err(RPITIT_BAD_EDGE);
                }
                work.push((x, y));
            }
        }
        Err("its return type is not its trait fn's around the place of the trait fn's `impl Trait` (another type is written there), so the value it gives that `impl Trait` is not read")
    }
}

/// Whether two type nodes have one constructor (their children aside): the walk of
/// [`rpitit_place`] goes on below them.
fn same_head(a: PNode, b: PNode) -> bool {
    use PNode as N;
    match a {
        N::Tuple(x) => matches!(b, N::Tuple(y) if x.len == y.len),
        N::Union(x) => matches!(b, N::Union(y) if x.len == y.len),
        N::Dynamic(x) => matches!(b, N::Dynamic(y) if x.len == y.len),
        N::Record(s, x) => matches!(b, N::Record(t, y) if s == t && x.len == y.len),
        N::Ref(m, _) => matches!(b, N::Ref(n, _) if m == n),
        N::Ptr(m, _) => matches!(b, N::Ptr(n, _) if m == n),
        N::Array(..) => matches!(b, N::Array(..)),
        N::Slice(_) => matches!(b, N::Slice(_)),
        N::OutRef(_) => matches!(b, N::OutRef(_)),
        N::Adt(k, _) => matches!(b, N::Adt(j, _) if k == j),
        N::FnDef(k, _) => matches!(b, N::FnDef(j, _) if k == j),
        N::ExTrait(k, _) => matches!(b, N::ExTrait(j, _) if k == j),
        N::Foreign(k) => matches!(b, N::Foreign(j) if k == j),
        N::FnPtr(_, h) => matches!(b, N::FnPtr(_, g) if h == g),
        N::Alias { trait_: t, name: n, .. } => matches!(b, N::Alias { trait_: u, name: m, .. } if t == u && n == m),
        N::ExProj { trait_: t, name: n, .. } => matches!(b, N::ExProj { trait_: u, name: m, .. } if t == u && n == m),
        N::Bool | N::Char | N::Int(_) | N::Uint(_) | N::Float(_) | N::Str | N::Never
        | N::Pat(..) | N::ConstValue { .. } | N::ExAuto(_) | N::Closure { .. }
        | N::Coroutine { .. } | N::Future(..) | N::Opaque(..) | N::Param(_)
        | N::ConstParam(_) | N::Infer | N::Error => false,
    }
}

/// The one function every type lowered at an instance passes through (signatures, locals,
/// fields, casts, a callee's signature): `ty` of table `from`, in `ground` with `Param(i)`
/// replaced by `args[i]` (`args` are types of `ground`), every projection then normalized by
/// `facts` (normalize.rs). A closure grounds like a fn item: its arguments mapped. Refused,
/// naming the node: a parameter past `args`, a hole, an error, a projection the solver does not
/// answer, an opaque type, an async block's future. `scratch` is the allocator of the walk's
/// columns.
pub fn ground(
    from: PTys<'_>,
    ty: PTy,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    facts: &dyn LayoutFacts,
) -> Result<PTy, BuildError> {
    map_tree(from, ty, args, ground, scratch, Settle::Instance { facts, own: None })
}

/// [`ground`] of a type of `body`'s OWN record at its instance (`args`, the walk's): the same
/// mapping, and each future the record names by expression, at any depth (`Fut` of a callee's
/// arguments, a closure's `-> impl Future` output), is its identity at `args`
/// (`PNode::Coroutine` of `body.owner`; coroutine.rs, the module doc), as `copy_written` makes
/// it. A future of an expression that is neither an async block nor an async closure of
/// `body` is refused by name.
pub fn ground_own(
    from: PTys<'_>,
    ty: PTy,
    args: &[PTy],
    body: &BodyView<'_>,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    facts: &dyn LayoutFacts,
) -> Result<PTy, BuildError> {
    map_tree(from, ty, args, ground, scratch, Settle::Instance { facts, own: Some(body) })
}

/// Record type `ty` of `body`'s check (table `from`) copied AS WRITTEN into `out`, a facts
/// table in the owner's generic parameters (`params[i]` is `Param(i)` of `out`): the form a
/// closure's or a coroutine's facts are kept in (`layout::closure_facts`,
/// `coroutine::coroutine_facts`) until an instance grounds them at its arguments through
/// [`ground`] with the world's facts. So nothing only an instance can settle is settled here:
/// a projection and an `impl Trait` type are kept with their arguments mapped (normalized and
/// revealed at the instance), and an `async` block or async closure of `body`, which its own
/// record names by expression (`PNode::Future`), is its identity (`PNode::Coroutine` of
/// `body.owner` at `params`: coroutine.rs, the module doc). Refused by name: a hole or an error
/// type, a parameter past `params`, a future of an expression that is neither form.
pub fn copy_written(
    from: PTys<'_>,
    ty: PTy,
    params: &[PTy],
    body: &BodyView<'_>,
    out: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<PTy, BuildError> {
    map_tree(from, ty, params, out, scratch, Settle::Written(body))
}

/// What [`map_tree`] does with the forms only an instance can settle: the one difference
/// between grounding at an instance and copying a record as written.
#[derive(Clone, Copy)]
enum Settle<'f, 'b> {
    /// At an instance ([`ground`], [`ground_own`]): projections normalized and opaques revealed
    /// by `facts`; a future named by its expression is its identity when `own` is the body whose
    /// record names it, else refused.
    Instance { facts: &'f dyn LayoutFacts, own: Option<&'f BodyView<'b>> },
    /// As written ([`copy_written`]): projections and opaques kept; this body's futures named by
    /// expression become their identities.
    Written(&'f BodyView<'b>),
}

/// Sparse open-addressing map keyed by [`PTy`], in caller-named allocator `A`.
///
/// Memory and lookup time scale with the number of inserted types (`O(|entries|)`) rather than
/// `O(max_ty_index)`, avoiding megabyte dense arrays over a shared `PortableTys` table. Small
/// maps (`<= LINEAR_LIMIT` entries) scan `entries` inline with zero hash-table allocation.
pub(crate) struct PtyMap<V, A: Allocator> {
    entries: CapVec<(PTy, V)>,
    /// Power-of-two hash table holding `entry_index + 1` (`0` = empty); empty while small.
    slots: IndexSlots<A>,
}

const MAP_LINEAR_LIMIT: usize = 8;

impl<V, A: Allocator> Drop for PtyMap<V, A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.slots.alloc);
        with alloc = erased.handle() {
            self.entries.clear_and_free();
        }
    }
}

impl<V, A: Allocator> PtyMap<V, A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Self { entries: CapVec::new(), slots: IndexSlots::new_in(alloc) }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub(crate) fn get(&self, key: PTy) -> Option<V>
    where
        V: Copy,
    {
        let index = self.slots.find_by(&self.entries, u64::from(key.0), |&(k, _)| k == key)?;
        Some(self.entries.get(index)?.1)
    }

    #[inline]
    pub(crate) fn set(&mut self, key: PTy, value: V) {
        let hash = u64::from(key.0);
        if let Some(entry) = self.slots.find_by(&self.entries, hash, |entry| entry.0 == key)
            .and_then(|index| self.entries.get_mut(index))
        {
            entry.1 = value;
            return;
        }
        let index = self.entries.len();
        {
            let erased = Erased::new(&self.slots.alloc);
            with alloc = erased.handle() { self.entries.push((key, value)); }
        }
        self.slots.record_push(&self.entries, index, hash, |(k, _)| u64::from(k.0));
    }
}

#[inline]
fn hash_slot(hash: u64, len: usize) -> usize {
    let mixed = hash.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let mask = len - 1;
    Cast::<u64, usize>::truncate(mixed ^ (mixed >> 31)) & mask
}

#[inline]
#[blaze::max_complexity(O(1))]
pub(crate) fn hash_item_key(key: ItemKey) -> u64 {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = key.0.to_le_bytes();
    let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    let hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
    lo ^ hi.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[inline]
#[blaze::max_complexity(O(1))]
pub(crate) fn hash_instance(inst: Instance) -> u64 {
    let h = hash_item_key(inst.item);
    let args = u64::from(inst.args.start) | (u64::from(inst.args.len) << 32);
    h ^ args.wrapping_mul(0xbf58_476d_1ce4_e5b9)
}

#[inline]
#[blaze::max_complexity(O(1))]
pub(crate) fn hash_vtable_ref(table: crate::vtable::VtableRef) -> u64 {
    let h = hash_item_key(table.principal);
    let args = u64::from(table.args.start) | (u64::from(table.args.len) << 32);
    let mask = table.slot_mask.map_or(0u64, |m| m ^ 0x94d0_49bb_1331_11eb);
    h ^ u64::from(table.concrete.0).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ args.wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ mask
}

/// Adaptive open-addressing index over an external slice `&[T]` (`0` = empty, else `index + 1`).
///
/// Stays zero-allocation while `items.len() <= MAP_LINEAR_LIMIT` and promotes to a power-of-two
/// hash table (`<= 50%` load) for amortized `O(1)` lookup and interning once a table grows.
pub(crate) struct IndexSlots<A: Allocator> {
    slots: CapVec<u32>,
    alloc: A,
}

impl<A: Allocator> Drop for IndexSlots<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.slots.clear_and_free(); }
    }
}

impl<A: Allocator> IndexSlots<A> {
    pub(crate) fn new_in(alloc: A) -> Self {
        Self { slots: CapVec::new(), alloc }
    }

    /// Index a complete slice in one allocation, preserving the first row for equal keys.
    pub(crate) fn try_for_slice<T>(
        items: &[T],
        alloc: A,
        hash_of: impl FnMut(&T) -> u64,
    ) -> Result<Self, AllocFailure> {
        let mut index = Self::new_in(alloc);
        let len = items.len();
        if len <= MAP_LINEAR_LIMIT {
            return Ok(index);
        }
        let overflow = AllocFailure::CapacityOverflow { what: "IndexSlots", len, additional: len };
        // Zero denotes an empty slot, so the final one-based row must fit u32.
        if len > u32_to_usize(u32::MAX) {
            return Err(overflow);
        }
        let capacity = len.checked_mul(2).and_then(usize::checked_next_power_of_two).ok_or(overflow)?;
        {
            let erased = Erased::new(&index.alloc);
            with alloc = erased.handle() { index.slots.try_resize(capacity, 0)?; }
        }
        index.populate(items, hash_of);
        Ok(index)
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.slots.clear();
    }

    #[inline]
    pub(crate) fn find_by<T>(
        &self,
        items: &[T],
        hash: u64,
        mut matches: impl FnMut(&T) -> bool,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return items.iter().position(matches);
        }
        let mask = self.slots.len() - 1;
        let mut at = hash_slot(hash, self.slots.len());
        loop {
            match *self.slots.get(at)? {
                0 => return None,
                n => {
                    let idx = u32_to_usize(n) - 1;
                    if matches(items.get(idx)?) {
                        return Some(idx);
                    }
                    at = (at + 1) & mask;
                }
            }
        }
    }

    #[inline]
    pub(crate) fn record_push<T>(
        &mut self,
        items: &[T],
        new_index: usize,
        hash: u64,
        hash_of: impl FnMut(&T) -> u64,
    ) {
        // Beyond the largest representable power-of-two table, search rows directly.
        let max_slots = 1usize << (usize::BITS - 4);
        if new_index >= items.len() || items.len() >= u32_to_usize(u32::MAX) || items.len() > max_slots / 2 {
            self.slots.clear();
            return;
        }
        if self.slots.is_empty() {
            if items.len() <= MAP_LINEAR_LIMIT {
                return;
            }
            let cap = (items.len() * 2).next_power_of_two().max(32);
            self.rehash(items, cap, hash_of);
            return;
        }
        if items.len() * 2 > self.slots.len() {
            let cap = (self.slots.len() * 2).max(32);
            self.rehash(items, cap, hash_of);
            return;
        }
        match u32::try_from(new_index + 1) {
            Ok(row) => self.insert(hash, row),
            Err(_) => self.clear(),
        }
    }

    fn insert(&mut self, hash: u64, row: u32) {
        let mask = self.slots.len() - 1;
        let mut at = hash_slot(hash, self.slots.len());
        while let Some(slot) = self.slots.get_mut(at) {
            if *slot == 0 {
                *slot = row;
                return;
            }
            at = (at + 1) & mask;
        }
        self.clear();
    }

    fn rehash<T>(&mut self, items: &[T], len: usize, hash_of: impl FnMut(&T) -> u64) {
        self.slots.clear();
        {
            let erased = Erased::new(&self.alloc);
            with alloc = erased.handle() { self.slots.resize(len, 0); }
        }
        self.populate(items, hash_of);
    }

    fn populate<T>(&mut self, items: &[T], mut hash_of: impl FnMut(&T) -> u64) {
        for (row, item) in (1..=u32::MAX).zip(items) {
            self.insert(hash_of(item), row);
        }
    }
}

/// Reusable scratch buffers for sparse reachable-subgraph collection over a [`PTys`] table.
///
/// Time and memory are `O(|reachable(root)|)` (never `O(root.0)`), and shared DAG nodes are
/// deduplicated during the DFS so exponential-tree DAGs (e.g. `(T, T)` chains) stay linear.
pub(crate) struct SparseReach<'s> {
    stack: CapVec<u32>,
    children: CapVec<PTy>,
    /// Open-addressing set over `out` (`0` = empty, else `out_index + 1`); empty while small.
    slots: IndexSlots<Alloc<'s>>,
}

impl Drop for SparseReach<'_> {
    fn drop(&mut self) {
        with alloc = self.slots.alloc {
            self.stack.clear_and_free();
            self.children.clear_and_free();
        }
    }
}

impl<'s> SparseReach<'s> {
    pub(crate) fn new_in(scratch: Alloc<'s>) -> Self {
        Self { stack: CapVec::new(), children: CapVec::new(), slots: IndexSlots::new_in(scratch) }
    }

    /// Collects every node index in `from` reachable from `root` (including `root`) into `out`,
    /// sorted strictly ascending with no duplicates (`out.last() == Some(&root.0)`). Verifies
    /// `child.0 < parent.0` on every traversed edge so ascending order visits every child before
    /// its parent. `skip_children(node)` skips descending into `node`'s children.
    pub(crate) fn collect(
        &mut self,
        from: PTys<'_>,
        root: PTy,
        out: &mut CapVec<u32>,
        mut skip_children: impl FnMut(PNode) -> bool,
        past_err: &'static str,
    ) -> Result<(), BuildError> {
        out.clear();
        self.stack.clear();
        self.slots.clear();
        let root_node = from.node(root).map_err(BuildError::Erasure)?;
        with alloc = self.slots.alloc { out.push(root.0); }
        if skip_children(root_node) {
            return Ok(());
        }
        self.children.clear();
        with alloc = self.slots.alloc { each_child_cap(from, root_node, &mut self.children)?; }
        if self.children.is_empty() {
            return Ok(());
        }
        for i in 0..self.children.len() {
            let child = *self.children.get(i).ok_or(BuildError::Malformed { what: past_err })?;
            if child.0 >= root.0 {
                return Err(BuildError::Malformed { what: "a child after its parent" });
            }
            self.push_unique(child.0, out);
        }
        while let Some(cur) = self.stack.pop() {
            let node = from.node(PTy(cur)).map_err(BuildError::Erasure)?;
            if skip_children(node) {
                continue;
            }
            self.children.clear();
            with alloc = self.slots.alloc { each_child_cap(from, node, &mut self.children)?; }
            for i in 0..self.children.len() {
                let child = *self.children.get(i).ok_or(BuildError::Malformed { what: past_err })?;
                if child.0 >= cur {
                    return Err(BuildError::Malformed { what: "a child after its parent" });
                }
                self.push_unique(child.0, out);
            }
        }
        out.sort_unstable();
        Ok(())
    }

    #[inline]
    fn push_unique(&mut self, id: u32, out: &mut CapVec<u32>) {
        if self.slots.find_by(out, u64::from(id), |&x| x == id).is_some() {
            return;
        }
        let index = out.len();
        with alloc = self.slots.alloc {
            out.push(id);
            self.stack.push(id);
        }
        self.slots.record_push(out, index, u64::from(id), |&x| u64::from(x));
    }
}

/// Position of `ty` in a sorted `reached` list produced by [`SparseReach::collect`].
#[inline]
pub(crate) fn reach_index(reached: &[u32], ty: PTy) -> Result<usize, BuildError> {
    reached.binary_search(&ty.0).map_err(|_| BuildError::Malformed { what: "a child after its parent" })
}

/// Maps list `l` of `from` through `(reached, mapped)` and interns the result in `ground`.
fn map_list_sparse(
    from: PTys<'_>,
    l: List,
    reached: &[u32],
    mapped: &[PTy],
    ground: &mut PortableTys<'_>,
    list: &mut CapVec<PTy>,
) -> Result<List, BuildError> using alloc: Alloc<'_> {
    list.clear();
    for &t in from.list(l).map_err(BuildError::Erasure)? {
        list.push(*mapped.get(reach_index(reached, t)?).ok_or(BuildError::Malformed { what: "unmapped list element" })?);
    }
    ground.intern_list(list).map_err(BuildError::Erasure)
}

/// The one mapping of a record type's tree into another table, `Param(i)` replaced by
/// `args[i]`, the instance-only forms as `settle` says.
fn map_tree(
    from: PTys<'_>,
    ty: PTy,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    settle: Settle<'_, '_>,
) -> Result<PTy, BuildError> {
    with alloc = scratch {
        let mut projections = false;
        // Collect ONLY the nodes of `from` reachable from `ty`, sorted ascending: every child has a
        // strictly smaller index than its parent, so mapping `reached` in order visits every child
        // before its parent in `O(|subtree(ty)| log |subtree(ty)|)` time and `O(|subtree(ty)|)` space.
        let mut reached = scratch_vec(CapVec::new(), scratch);
        let mut walk = SparseReach::new_in(scratch);
        let skip_future_children = matches!(settle, Settle::Written(_) | Settle::Instance { own: Some(_), .. });
        walk.collect(
            from,
            ty,
            &mut reached,
            |node| skip_future_children && matches!(node, PNode::Future(..)),
            "a type index past its table",
        )?;
        let mut mapped = scratch_vec(CapVec::with_capacity(reached.len()), scratch);
        let mut list = scratch_vec(CapVec::new(), scratch);
        for &at in reached.iter() {
            let raw_node = from.node(PTy(at)).map_err(BuildError::Erasure)?;
            if let PNode::Record(s, _) = raw_node {
                if let Some(names) = from.record_names(s) {
                    if ground.register_record_schema(s, names).is_err() {
                        return Err(BuildError::Malformed { what: "the record schema table is full" });
                    }
                }
            }
            let m = |t: PTy| -> Result<PTy, BuildError> {
                mapped.get(reach_index(&reached, t)?).copied()
                    .ok_or(BuildError::Malformed { what: "a child after its parent" })
            };
            let node = match raw_node {
                PNode::Param(i) | PNode::ConstParam(i) => {
                    mapped.push(*args.get(u32_to_usize(i)).ok_or(BuildError::UnsupportedSig { what: "a generic parameter with no argument" })?);
                    continue;
                }
                PNode::ConstValue { ty, bits } => PNode::ConstValue { ty: m(ty)?, bits },
                n @ (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never) => n,
                PNode::Tuple(l) => PNode::Tuple(map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::Record(s, l) => PNode::Record(s, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::Union(l) => PNode::Union(map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::Ref(mu, t) => PNode::Ref(mu, m(t)?),
                PNode::OutRef(t) => PNode::OutRef(m(t)?),
                PNode::Ptr(mu, t) => PNode::Ptr(mu, m(t)?),
                PNode::Array(t, n) => PNode::Array(m(t)?, m(n)?),
                PNode::Slice(t) => PNode::Slice(m(t)?),
                PNode::Pat(t, l) => PNode::Pat(m(t)?, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::Adt(key, l) => PNode::Adt(key, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::FnDef(key, l) => PNode::FnDef(key, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::FnPtr(l, header) => PNode::FnPtr(map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?, header),
                PNode::Closure { owner, ordinal, args } => {
                    PNode::Closure { owner, ordinal, args: map_list_sparse(from, args, &reached, &mapped, ground, &mut list)? }
                }
                // A coroutine by identity grounds like a closure: its owner's arguments mapped
                // (coroutine.rs, the module doc). The checker's in-body form has no identity outside
                // its body: refused by name, never guessed.
                PNode::Coroutine { owner, ordinal, args } => {
                    PNode::Coroutine { owner, ordinal, args: map_list_sparse(from, args, &reached, &mapped, ground, &mut list)? }
                }
                PNode::Future(e, ..) => match settle {
                    Settle::Instance { own: None, .. } => {
                        return Err(BuildError::UnsupportedSig {
                            what: "an async block's future named by its expression (only its identity, `PNode::Coroutine`, crosses a body: coroutine.rs)",
                        });
                    }
                    // The checker's rule for the ordinal (an async block's among the body's blocks,
                    // an async closure's past `CLOSURE_BASE`), the owner's parameters (or, at an
                    // instance of the body itself, its arguments) the identity's arguments.
                    Settle::Written(body) | Settle::Instance { own: Some(body), .. } => {
                        let ordinal = blaze_typeck::coroutine_id::coroutine_ordinal(body, e).ok_or(BuildError::Malformed {
                            what: "a future named by an expression that is neither an async block nor an async closure of its body",
                        })?;
                        let params = ground.intern_list(args).map_err(BuildError::Erasure)?;
                        mapped.push(crate::coroutine_identity(ground, body.owner, ordinal, params)?);
                        continue;
                    }
                },
                PNode::Alias { trait_, name, args } => {
                    projections |= matches!(settle, Settle::Instance { .. });
                    PNode::Alias { trait_, name, args: map_list_sparse(from, args, &reached, &mapped, ground, &mut list)? }
                }
                // An `impl Trait` type is its hidden type at these arguments, the world's answer
                // (`LayoutFacts::opaque_hidden`; an `async fn`'s is its coroutine, coroutine.rs).
                // `list` holds the mapped arguments after `map_list_sparse`. Not answered: refused by
                // name. Copied as written it is kept, revealed when an instance grounds it.
                PNode::Opaque(key, l) => match settle {
                    Settle::Instance { facts, .. } => {
                        map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?;
                        // Asked at GROUND arguments, every projection among them normalized first
                        // (as the whole type is at the end): the question names its arguments, and
                        // a projection is no instance's argument (core's `for_each` and its inner
                        // `fn call<T>(..) -> impl FnMut((), T)` at `T = <I as Iterator>::Item`).
                        if projections {
                            for t in list.iter_mut() {
                                *t = crate::normalize::normalize_ground(ground, *t, facts, scratch)?;
                            }
                        }
                        mapped.push(facts.opaque_hidden(key, &list, ground)?);
                        continue;
                    }
                    Settle::Written(_) => PNode::Opaque(key, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                },
                // The predicates' order is by (kind, trait, name), which no argument changes: the
                // mapped list keeps the one form (`PortableTys::dynamic`).
                PNode::Dynamic(l) => PNode::Dynamic(map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::ExTrait(key, l) => PNode::ExTrait(key, map_list_sparse(from, l, &reached, &mapped, ground, &mut list)?),
                PNode::ExProj { trait_, name, args, term } => {
                    PNode::ExProj { trait_, name, args: map_list_sparse(from, args, &reached, &mapped, ground, &mut list)?, term: m(term)? }
                }
                PNode::ExAuto(key) => PNode::ExAuto(key),
                PNode::Foreign(key) => PNode::Foreign(key),
                PNode::Infer => return Err(BuildError::Malformed {
                    what: match settle {
                        Settle::Instance { own: Some(_), .. } => "an inference hole while grounding the checked body's own type",
                        Settle::Instance { own: None, .. } => "an inference hole while grounding an instance type",
                        Settle::Written(_) => "an inference hole while copying a checked type as written",
                    },
                }),
                PNode::Error => return Err(BuildError::Malformed {
                    what: match settle {
                        Settle::Instance { own: Some(_), .. } => "an error type while grounding the checked body's own type",
                        Settle::Instance { own: None, .. } => "an error type while grounding an instance type",
                        Settle::Written(_) => "an error type while copying a checked type as written",
                    },
                }),
            };
            mapped.push(ground.intern(node).map_err(BuildError::Erasure)?);
        }
        let top_mapped = *mapped.last().ok_or(BuildError::Malformed { what: "a type index past its table" })?;
        if let (true, Settle::Instance { facts, .. }) = (projections, settle) {
            return crate::normalize::normalize_ground(ground, top_mapped, facts, scratch);
        }
        Ok(top_mapped)
    }
}

/// The children of `node` (of table `from`), pushed to `out`: the one order a ground type's
/// tree is written in (here, and blaze-ladder symbols.rs's instance names).
pub fn each_child(from: PTys<'_>, node: PNode, out: &mut Vec<PTy, Alloc<'_>>) -> Result<(), BuildError> {
    child_slices(from, node, |children| out.extend_from_slice(children))
}

pub(crate) fn each_child_cap(
    from: PTys<'_>, node: PNode, out: &mut CapVec<PTy>,
) -> Result<(), BuildError> using alloc: Alloc<'_> {
    child_slices(from, node, |children| {
        with alloc = alloc { out.extend_from_slice(children); }
    })
}

// Preserve the object predicate limit enforced by PTys::children_of.
fn rpitit_children(
    from: PTys<'_>, node: PNode, out: &mut CapVec<PTy>,
) -> Result<(), BuildError> using alloc: Alloc<'_> {
    if let PNode::Dynamic(list) = node {
        if u32_to_usize(list.len) > blaze_typeck::MAX_OBJECT_PREDS {
            return Err(BuildError::Malformed { what: "too many object predicates" });
        }
    }
    each_child_cap(from, node, out)
}

fn child_slices(from: PTys<'_>, node: PNode, mut emit: impl FnMut(&[PTy])) -> Result<(), BuildError> {
    match node {
        PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Adt(_, l) | PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Opaque(_, l) => {
            emit(from.list(l).map_err(BuildError::Erasure)?);
        }
        PNode::Alias { args, .. } | PNode::Closure { args, .. } | PNode::Coroutine { args, .. } => {
            emit(from.list(args).map_err(BuildError::Erasure)?)
        }
        PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t) | PNode::ConstValue { ty: t, .. } => emit(&[t]),
        PNode::Future(_, o, i) | PNode::Array(o, i) => {
            emit(&[o, i]);
        }
        PNode::Pat(b, l) => {
            emit(&[b]);
            emit(from.list(l).map_err(BuildError::Erasure)?);
        }
        PNode::Dynamic(l) | PNode::ExTrait(_, l) => emit(from.list(l).map_err(BuildError::Erasure)?),
        PNode::ExProj { args, term, .. } => {
            emit(from.list(args).map_err(BuildError::Erasure)?);
            emit(&[term]);
        }
        PNode::ExAuto(_)
        | PNode::Foreign(_)
        | PNode::Bool
        | PNode::Char
        | PNode::Int(_)
        | PNode::Uint(_)
        | PNode::Float(_)
        | PNode::Str
        | PNode::Never
        | PNode::Param(_)
        | PNode::ConstParam(_)
        | PNode::Infer
        | PNode::Error => {}
    }
    Ok(())
}

#[cfg(test)]
mod digest_tests {
    //! [`write_trees`] is linear in DISTINCT types: one hash a distinct node, measured by the
    //! count of nodes hashed (never wall time), with the tree walk it replaced as the control.

    use super::{
        Alloc, BuildError, CapVec, ContentId, Digests, ItemKey, List, Name, PNode, PTy,
        PTys, PortableTys, RPITIT_BAD_EDGE, Vec, each_child_cap, ground, instance_key, rpitit_opaques,
        rpitit_place, scratch_vec, type_id_hash,
    };
    use blaze_typeck::UintTy;
    use crate::test_fixtures::Fixture;

    #[test]
    fn digest_rejects_self_edges_and_forward_edges() {
        let alloc = blaze_own::testing::heap().alloc();
        for child in [PTy(0), PTy(1)] {
            let nodes = [PNode::Slice(child), PNode::Bool];
            let result = type_id_hash(PTy(0), PTys::flat(&nodes, &[]), alloc);
            assert!(matches!(result, Err(BuildError::Malformed { what: "a child after its parent" })));
        }
    }

    #[test]
    fn projection_identity_preserves_both_the_trait_and_the_name() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut g = PortableTys::new_in(alloc);
        let Ok(term) = g.intern(PNode::Bool) else { panic!("expected bool") };
        let mut projection = |key, name| {
            let Ok(p) = g.intern(PNode::ExProj { trait_: ItemKey(key), name: Name(name), args: List::EMPTY, term })
            else { panic!("expected projection") };
            let Ok(list) = g.intern_list(&[p]) else { panic!("expected projection list") };
            let Ok(ty) = g.intern(PNode::Dynamic(list)) else { panic!("expected dynamic type") };
            match type_id_hash(ty, g.view(), alloc) {
                Ok(hash) => hash,
                Err(err) => panic!("projection hash: {err:?}"),
            }
        };
        let high = 1u128 << 64;
        let both = projection(high | 7, 3);
        assert_ne!(both, projection(7, 3));
        assert_ne!(both, projection(high | 7, 2));
        assert_eq!(both, projection(high | 7, 3));
    }

    /// `(t, t)` nested `depth` times over `u8`, after `noise` unrelated types.
    fn doubling(ground: &mut PortableTys<'_>, depth: u32, noise: usize) -> PTy {
        let others = [PNode::Bool, PNode::Char, PNode::Str, PNode::Never, PNode::Uint(UintTy::U16)];
        for &other in others.iter().take(noise) {
            if let Err(err) = ground.intern(other) {
                panic!("an unrelated type: {err:?}");
            }
        }
        let Ok(mut t) = ground.intern(PNode::Uint(UintTy::U8)) else { panic!("u8") };
        for _ in 0..depth {
            let Ok(pair) = ground.intern_list(&[t, t]) else { panic!("a pair") };
            t = match ground.intern(PNode::Tuple(pair)) {
                Ok(tuple) => tuple,
                Err(err) => panic!("a tuple: {err:?}"),
            };
        }
        t
    }

    #[test]
    fn opaque_walks_reject_self_edges_and_forward_edges_on_either_side() {
        let alloc = blaze_own::testing::heap().alloc();
        let key = ItemKey(91);
        let valid = [PNode::Opaque(key, List::EMPTY), PNode::Slice(PTy(0))];
        let good = PTys::flat(&valid, &[]);
        for child in [PTy(0), PTy(1)] {
            let nodes = [PNode::Slice(child), PNode::Opaque(key, List::EMPTY)];
            let bad = PTys::flat(&nodes, &[]);
            let mut out = Vec::new_in(alloc);
            assert_eq!(rpitit_opaques(bad, PTy(0), &mut out, alloc), Err(RPITIT_BAD_EDGE));
            assert_eq!(rpitit_place(bad, PTy(0), good, PTy(1), key, alloc), Err(RPITIT_BAD_EDGE));
            assert_eq!(rpitit_place(good, PTy(1), bad, PTy(0), key, alloc), Err(RPITIT_BAD_EDGE));
            assert_eq!(rpitit_place(good, PTy(0), bad, PTy(0), key, alloc), Err(RPITIT_BAD_EDGE));
        }
    }

    #[test]
    fn opaque_arguments_are_validated_without_collecting_nested_opaques() {
        let alloc = blaze_own::testing::heap().alloc();
        let key = ItemKey(91);
        let args = List { start: 0, len: 1 };
        let outer = PNode::Opaque(key, args);
        let entries = [PTy(0)];
        let nodes = [PNode::Slice(PTy(0)), outer];
        let bad = PTys::flat(&nodes, &entries);
        let valid = [PNode::Opaque(ItemKey(92), List::EMPTY), outer];
        let good = PTys::flat(&valid, &entries);
        let mut out = Vec::new_in(alloc);
        assert_eq!(rpitit_opaques(bad, PTy(1), &mut out, alloc), Err(RPITIT_BAD_EDGE));
        assert_eq!(rpitit_place(bad, PTy(1), good, PTy(0), key, alloc), Err(RPITIT_BAD_EDGE));
        out.clear();
        assert_eq!(rpitit_opaques(good, PTy(1), &mut out, alloc), Ok(()));
        assert_eq!(&out[..], &[(key, PTy(1), args)]);
    }

    #[test]
    fn opaque_walks_charge_shared_nodes_once_and_follow_out_refs() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut g = PortableTys::new_in(alloc);
        let dag = doubling(&mut g, 40, 0);
        let key = ItemKey(91);
        let Ok(opaque) = g.intern(PNode::Opaque(key, List::EMPTY)) else { panic!("expected opaque type") };
        let Ok(concrete) = g.intern(PNode::Char) else { panic!("expected char") };
        let mut root = |ty| {
            let Ok(wrapped) = g.intern(PNode::OutRef(ty)) else { panic!("expected out ref") };
            let Ok(args) = g.intern_list(&[wrapped, dag]) else { panic!("expected tuple arguments") };
            match g.intern(PNode::Tuple(args)) {
                Ok(tuple) => tuple,
                Err(err) => panic!("root tuple: {err:?}"),
            }
        };
        let tr = root(opaque);
        let imp = root(concrete);
        let mut out = Vec::new_in(alloc);
        for _ in 0..2 {
            assert_eq!(rpitit_opaques(g.view(), tr, &mut out, alloc), Ok(()));
            assert_eq!(&out[..], &[(key, opaque, List::EMPTY)]);
        }
        assert_eq!(rpitit_place(g.view(), tr, g.view(), imp, key, alloc), Ok(concrete));
    }

    /// The control: the nodes a tree walk visits (the old `write_trees`, pre-order, no memo).
    fn tree_walk_visits(ground: PTys<'_>, top: PTy, scratch: Alloc<'_>) -> u64 {
        let mut left = scratch_vec(CapVec::new(), scratch);
        with alloc = scratch { left.push(top); }
        let mut kids = scratch_vec(CapVec::new(), scratch);
        let mut visits = 0;
        while let Some(t) = left.pop() {
            visits += 1;
            kids.clear();
            with alloc = scratch {
                let Ok(node) = ground.node(t) else { panic!("a ground type") };
                if let Err(err) = each_child_cap(ground, node, &mut kids) {
                    panic!("its children: {err:?}");
                }
                left.extend_from_slice(&kids);
            }
        }
        visits
    }

    /// The doubling chain at depth 40 hashes 41 nodes (u8 and 40 tuples), the count of its
    /// distinct types; the key is equal from a table that gives the types other ids, and
    /// differs at another depth. CONTROL: the tree walk at depth 10 visits 2^11 - 1 nodes (at
    /// 40 it would visit 2^41 - 1, which is why it is not run).
    #[test]
    fn a_doubling_chain_hashes_each_distinct_type_once() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut a = PortableTys::new_in(alloc);
        let t = doubling(&mut a, 40, 0);
        let mut digests = Digests::new_in(alloc);
        let Ok(d) = digests.of(t, a.view()) else { panic!("a digest") };
        assert_eq!(digests.hashed, 41, "one hash a distinct type");
        assert_eq!(digests.memo.len(), 41);
        let mut b = PortableTys::new_in(alloc);
        let u = doubling(&mut b, 40, 5);
        assert_ne!(t, u, "the two tables give the type other ids");
        let mut again = Digests::new_in(alloc);
        let Ok(other) = again.of(u, b.view()) else { panic!("a digest") };
        assert_eq!(other, d, "content only (rule 25)");
        let code = ContentId([3; 32]);
        let Ok(args_a) = a.intern_list(&[t]) else { panic!("args") };
        let Ok(key_a) = instance_key(code, args_a, a.view(), alloc) else { panic!("a key") };
        let Ok(args_b) = b.intern_list(&[u]) else { panic!("args") };
        let Ok(key_b) = instance_key(code, args_b, b.view(), alloc) else { panic!("a key") };
        assert_eq!(key_a, key_b);
        let shallower = doubling(&mut a, 39, 0);
        let Ok(args_c) = a.intern_list(&[shallower]) else { panic!("args") };
        let Ok(key_c) = instance_key(code, args_c, a.view(), alloc) else { panic!("a key") };
        assert_ne!(key_a, key_c, "another type, another key");
        let Ok(id_a) = type_id_hash(t, a.view(), alloc) else { panic!("a type id") };
        let Ok(id_b) = type_id_hash(u, b.view(), alloc) else { panic!("a type id") };
        assert_eq!(id_a, id_b);
        // Control: the tree walk it replaced.
        let small = doubling(&mut a, 10, 0);
        assert_eq!(tree_walk_visits(a.view(), small, alloc), (1 << 11) - 1, "control: the tree is exponential");
        let mut small_digests = Digests::new_in(alloc);
        if let Err(err) = small_digests.of(small, a.view()) {
            panic!("a digest: {err:?}");
        }
        assert_eq!(small_digests.hashed, 11, "and the digest linear at the same depth");
    }

    fn sparse_facts(trait_: ItemKey, assoc: Name) -> Fixture<(ItemKey, Name)> {
        Fixture {
            normalize: |f, trait_, name, args, _| {
                if (trait_, name) != f.data {
                    return Err(BuildError::Projection { trait_, name });
                }
                args.first()
                    .copied()
                    .map(crate::NormStep::Reduced)
                    .ok_or(BuildError::Malformed { what: "missing Self arg" })
            },
            ..Fixture::new((trait_, assoc))
        }
    }

    /// Interns `count` distinct dummy types into `table` so subsequent types have index `>= count`.
    fn fill_dummy_types(table: &mut PortableTys<'_>, count: u32) {
        let Ok(u64_ty) = table.intern(PNode::Uint(UintTy::U64)) else { panic!("u64") };
        for bits in 0..u128::from(count) {
            if let Err(err) = table.intern(PNode::ConstValue { ty: u64_ty, bits }) {
                panic!("dummy const: {err:?}");
            }
        }
    }

    /// Regression test for the `O(top)` allocation & scan trap in `map_tree`:
    /// grounding a small compound type at index `>= 100_000` 100 times inside a `< 1 MiB` bounded
    /// bump arena must succeed without OOM (previously 100 * 500 KB = 50 MB).
    #[test]
    fn ground_high_index_in_bounded_bump_arena_is_sparse() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut from = PortableTys::new_in(alloc);
        fill_dummy_types(&mut from, 100_000);
        let Ok(p0) = from.intern(PNode::Param(0)) else { panic!("Param(0)") };
        let Ok(p1) = from.intern(PNode::Param(1)) else { panic!("Param(1)") };
        let Ok(ref_p0) = from.intern(PNode::Ref(blaze_typeck::Mutbl::Mut, p0)) else { panic!("&mut T0") };
        let Ok(len_ty) = from.intern(PNode::Uint(UintTy::Usize)) else { panic!("usize") };
        let Ok(four) = from.intern(PNode::ConstValue { ty: len_ty, bits: 4 }) else { panic!("4") };
        let Ok(arr_p1) = from.intern(PNode::Array(p1, four)) else { panic!("[T1; 4]") };
        let Ok(parts) = from.intern_list(&[ref_p0, arr_p1, ref_p0]) else { panic!("tuple list") };
        let Ok(compound) = from.intern(PNode::Tuple(parts)) else { panic!("compound") };
        assert!(compound.0 >= 100_000, "compound type sits past 100,000 dummy types: {}", compound.0);

        let mut g = PortableTys::new_in(alloc);
        let Ok(g_u8) = g.intern(PNode::Uint(UintTy::U8)) else { panic!("u8") };
        let Ok(g_u32) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("u32") };
        let facts = sparse_facts(ItemKey(1), Name(1));

        // Bounded bump arena strictly under 1 MiB (512 KiB); refuses if full, never falls back.
        let arena = alloc::boxed::Box::new(blaze_own::Inline::<{ 512 << 10 }>::new());
        let erased = blaze_own::Erased::new(&*arena);
        let scratch = erased.handle();

        let expected = match ground(from.view(), compound, &[g_u8, g_u32], &mut g, scratch, &facts) {
            Ok(ty) => ty,
            Err(err) => panic!("initial ground: {err:?}"),
        };
        for _ in 0..100 {
            let got = match ground(from.view(), compound, &[g_u8, g_u32], &mut g, scratch, &facts) {
                Ok(ty) => ty,
                Err(err) => panic!("sparse ground: {err:?}"),
            };
            assert_eq!(got, expected);
        }
        // Verify structure of grounded result: `(&mut u8, [u32; 4], &mut u8)`.
        let Ok(node) = g.view().node(expected) else { panic!("tuple") };
        let PNode::Tuple(gl) = node else { panic!("expected tuple") };
        let Ok(elems) = g.view().list(gl) else { panic!("tuple elems") };
        assert_eq!(elems.len(), 3);
        assert_eq!(elems[0], elems[2]);
        let Ok(first) = g.view().node(elems[0]) else { panic!("ref") };
        assert_eq!(first, PNode::Ref(blaze_typeck::Mutbl::Mut, g_u8));
    }

    /// Regression test covering the other `O(top)` sites over a shared `PortableTys` table:
    /// `normalize_ground`, `Layouts::of`, and `intrinsics::validity::exact::permits(Check::Inhabited)`
    /// on types at index `>= 100_000` inside a `< 1 MiB` bounded bump arena.
    #[test]
    fn normalize_layout_and_validity_high_index_in_bounded_arena_are_sparse() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut g = PortableTys::new_in(alloc);
        fill_dummy_types(&mut g, 100_000);
        let Ok(u32_ty) = g.intern(PNode::Uint(UintTy::U32)) else { panic!("u32") };
        let Ok(bool_ty) = g.intern(PNode::Bool) else { panic!("bool") };
        let trait_ = ItemKey(0xCAFE);
        let assoc = blaze_typeck::Name(7);
        let Ok(alias_args) = g.intern_list(&[u32_ty]) else { panic!("alias args") };
        let Ok(alias) = g.intern(PNode::Alias { trait_, name: assoc, args: alias_args }) else { panic!("alias") };
        let Ok(tup_list) = g.intern_list(&[alias, bool_ty]) else { panic!("tuple list") };
        let Ok(proj_tuple) = g.intern(PNode::Tuple(tup_list)) else { panic!("proj tuple") };
        assert!(proj_tuple.0 >= 100_000);

        let facts = sparse_facts(trait_, assoc);
        let arena = alloc::boxed::Box::new(blaze_own::Inline::<{ 512 << 10 }>::new());
        let erased = blaze_own::Erased::new(&*arena);
        let scratch = erased.handle();

        // 1) `normalize_ground` 100 times on a high-index projection tuple.
        let mut normalized = proj_tuple;
        for _ in 0..100 {
            normalized = match crate::normalize::normalize_ground(&mut g, proj_tuple, &facts, scratch) {
                Ok(ty) => ty,
                Err(err) => panic!("sparse normalize: {err:?}"),
            };
        }
        let Ok(expected_list) = g.intern_list(&[u32_ty, bool_ty]) else { panic!("expected list") };
        let Ok(expected_tuple) = g.intern(PNode::Tuple(expected_list)) else { panic!("expected tuple") };
        assert_eq!(normalized, expected_tuple);
        assert!(normalized.0 >= 100_000);

        // 2) `Layouts::of` and `inhabited` on a high-index tuple inside the same `< 1 MiB` arena.
        let mut ls = crate::layout::Layouts::new_in(&*arena);
        let mut cx = crate::layout::LayoutCx { ground: &mut g, facts: &facts, scratch };
        let Ok(id) = ls.of(normalized, &mut cx) else { panic!("sparse layout") };
        assert_eq!(ls.get(id).size, 8);
        let Ok(ok) = crate::intrinsics::validity::permits(
            crate::intrinsics::validity::Check::Inhabited,
            normalized,
            &mut ls,
            &mut cx,
        ) else { panic!("sparse inhabited") };
        assert!(ok);
    }

    /// `ground` on a `doubling(40)` DAG (41 distinct nodes, `2^41 - 1` tree paths) must stay
    /// linear in distinct nodes (deduplicating during DFS) and fit inside a tiny `64 KiB` arena.
    #[test]
    fn ground_doubling_dag_stays_linear_and_checks_dag_order() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut from = PortableTys::new_in(alloc);
        let dag = doubling(&mut from, 40, 3);
        let mut g = PortableTys::new_in(alloc);
        let facts = sparse_facts(ItemKey(1), Name(1));

        let arena = alloc::boxed::Box::new(blaze_own::Inline::<{ 64 << 10 }>::new());
        let erased = blaze_own::Erased::new(&*arena);
        let scratch = erased.handle();

        let Ok(grounded) = ground(from.view(), dag, &[], &mut g, scratch, &facts) else { panic!("linear DAG ground") };
        let Ok(original) = type_id_hash(dag, from.view(), scratch) else { panic!("expected DAG hash") };
        let Ok(grounded_hash) = type_id_hash(grounded, g.view(), scratch) else { panic!("expected grounded hash") };
        assert_eq!(grounded_hash, original);

        // Malformed table where a parent references a child at a higher index: refused by name.
        let bad_nodes = [PNode::Ref(blaze_typeck::Mutbl::Not, PTy(1)), PNode::Bool];
        let bad_view = PTys::flat(&bad_nodes, &[]);
        let err = match ground(bad_view, PTy(0), &[], &mut g, scratch, &facts) {
            Err(err) => err,
            Ok(ty) => panic!("expected Err, got Ok({ty:?})"),
        };
        assert!(matches!(err, BuildError::Malformed { what: "a child after its parent" }), "got {err:?}");
    }
}
