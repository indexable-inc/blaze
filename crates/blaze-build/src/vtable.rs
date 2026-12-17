//! Vtables (docs/plan/design/codegen.md, "Trait objects: vtables and dynamic calls"): the
//! table a wide pointer to `dyn Tr` carries in its second word, one record per
//! `(concrete type, principal trait with its arguments)`.
//!
//! A table is 8-byte words: word 0 the drop glue (`drop_in_place::<T>`, or 0 when `T` needs no
//! drop), word 1 the size, word 2 the alignment, then the [`Shape`]'s words. The shape is a
//! function of the traits' text alone ([`ObjectTrait`], the world's answer), so two builders
//! agree: the supertraits depth first in declaration order, the principal last, each trait's
//! dispatchable methods in declaration order, a trait reached twice only once. The first
//! supertrait chain is a prefix of the table (upcasting along it keeps the pointer); every other
//! supertrait `S` gets one word after its methods, the address of `(T, S)`'s table (upcasting
//! to it is one load).
//!
//! Every function word and every supertrait word is a relocation ([`VtableTarget`]), never an
//! address: the bytes hold only the size and alignment, so an edit to one impl method changes no
//! table's bytes. The key ([`vtable_key`]) covers every input of the bytes and relocations
//! (rule 21): the concrete type, the principal and its arguments, and the principal's
//! [`ObjectTrait::shape`], the world's hash of the method lists and supertraits it reaches. So a
//! method appended to a trait changes the shape, hence the key, of that trait's tables and of
//! the traits below it, and nothing else; a method inserted in the middle moves the slot of every
//! method after it, in that trait and in every trait below it (the order is the text's, by
//! design: no table is renumbered by anything but its own traits' text).

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::Conv;
use blaze_lir::{BlockKind, Builder, Flags, Full, IntCond, Op, Ty, Value};
use blaze_own::{Alloc, AllocFailure, cap::Vec as CapVec};
use blaze_own::blaze_int::{Cast, idx};
use blaze_typeck::{CheckError, ItemKey, List, PNode, PTy, PTys, PortableTys, UintTy};
pub use crate::synthetic_item::{
    AUTO_ONLY_PRINCIPAL, VWT_ENUM_TAG_ITEM, WITNESS_LAYOUT_PRINCIPAL,
    witness_byval_foreign_key, witness_byval_param_index,
};

use crate::data::{DataAlloc, DataRecord, DataReloc, DataTarget};
use crate::layout::{DEFAULT_PTR_BYTES, Layout, LayoutFacts, Prim};
use crate::{BuildError, Built, Instance, InstanceKey, instance_key};

/// Words before the methods: the drop glue, the size, the alignment.
pub const HEADER_WORDS: u32 = 3;

// Relocations occupy a whole table word even when a target pointer is narrower.
pub(crate) const WORD_BYTES: u32 = 8;

/// A trait as a trait object sees it, from the world (the checker's trait facts).
#[derive(Clone, Copy, Debug)]
pub struct ObjectTrait<'a> {
    /// The supertraits, in declaration order, each with its generic arguments (after `Self`)
    /// as type trees in [`ObjectTrait::tys`], parameterized over this trait's own generic
    /// parameters (`Self` is `Param(0)`, its parameters from `Param(1)` / `ConstParam(1)`).
    pub supers: &'a [ObjectSuper],
    /// The portable type table holding the supertrait argument trees indexed by
    /// [`ObjectSuper::args`] (`PTys::EMPTY` when no supertrait carries arguments).
    pub tys: PTys<'a>,
    /// The methods, in declaration order.
    pub methods: &'a [ObjectMethod],
    /// The hash of what the table's shape reads: this trait's methods (and whether each is
    /// dispatchable), its supertraits and their argument trees, and theirs, transitively.
    /// Part of every table's key.
    pub shape: ContentId,
}

/// One supertrait of a trait as a trait object sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectSuper {
    pub trait_: ItemKey,
    /// Its arguments after `Self`, a list in [`ObjectTrait::tys`]: `List::EMPTY` for a
    /// supertrait with no generic arguments (its `Self` is always the trait's `Self`).
    pub args: List,
}

impl ObjectSuper {
    /// A supertrait with no generic arguments (`trait Sub: Tr`).
    pub const fn plain(trait_: ItemKey) -> ObjectSuper {
        ObjectSuper { trait_, args: List::EMPTY }
    }
}

/// Which arguments a trait of a table's tree is instantiated at, in the [`Shape`]'s type table,
/// parameterized over the principal's `[Self = Param(0), principal args..]` (`Param(1)..`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TraitArgs {
    /// The principal: its own `[concrete, principal args..]`.
    Principal,
    /// A supertrait: its arguments after `Self`, as a list in the shape's type table (`List::EMPTY`
    /// when it has no generic arguments; `Self` is always the table's concrete type).
    At(List),
}

/// How a trait method is dispatched in a vtable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MethodDispatch {
    /// Not callable on the trait object: no vtable slot (`where Self: Sized`, generic, or a
    /// non-dispatchable `self` receiver).
    None,
    /// Standard dispatchable receiver (`&self`, `&mut self`, `Box<Self>`, `Rc<Self>`, `Arc<Self>`,
    /// `Pin<P>`): the vtable slot points directly to the concrete method.
    Direct,
    /// By-value `self` receiver (`FnOnce::call_once(self, args)`): the vtable slot holds a
    /// [`crate::VTABLE_SHIM_ITEM`] shim taking `*mut Self` and moving `Self` out by value into
    /// the concrete method.
    ByValueShim,
}

/// One method of a trait.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ObjectMethod {
    pub item: ItemKey,
    /// How this method is dispatched in vtables ([`MethodDispatch`]).
    pub dispatch: MethodDispatch,
}

/// A word after the header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// Method `item` of trait `trait_`, an instance at `args`. `by_value`: true when the slot
    /// holds a [`crate::VTABLE_SHIM_ITEM`] shim (`MethodDispatch::ByValueShim`).
    Method { trait_: ItemKey, item: ItemKey, args: TraitArgs, by_value: bool },
    /// The address of the same concrete type's table for supertrait `trait_` at `args`,
    /// off the first chain.
    Super { trait_: ItemKey, args: TraitArgs },
}

/// How a pointer to `dyn Principal` becomes a pointer to `dyn S`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Upcast {
    /// `S` is the principal or on its first supertrait chain: the same vtable pointer.
    Prefix,
    /// `S`'s table is the word at this slot (after the header).
    Load(u32),
}

/// Why a table was not made, named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VtableError {
    /// The allocator refused a shape column.
    Allocation(AllocFailure),
    /// The world gave no [`ObjectTrait`] for this trait.
    NoTrait(ItemKey),
    /// A table past the byte offset limit (or its type table is full).
    TooLarge,
    /// Reading or composing the supertrait's type arguments failed.
    SuperType { trait_: ItemKey, super_: ItemKey, cause: CheckError },
    /// A trait reached twice in one tree at different arguments (`trait X: A<u8> + A<u16>`):
    /// a slot or an upcast named by the trait alone would be ambiguous.
    TwiceAtOtherArgs(ItemKey),
}

impl fmt::Display for VtableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VtableError::Allocation(cause) => write!(f, "allocating vtable shape: {cause}"),
            VtableError::NoTrait(t) => write!(f, "trait {:#x}: no trait-object facts (its methods and supertraits)", t.0),
            VtableError::TooLarge => write!(f, "a vtable or its type table exceeds the representation limit"),
            VtableError::SuperType { trait_, super_, cause } => {
                write!(f, "trait {:#x}: arguments of supertrait {:#x}: {cause}", trait_.0, super_.0)
            }
            VtableError::TwiceAtOtherArgs(t) => write!(f, "trait {:#x} is reached twice in one table's supertraits at different arguments, which a table does not carry", t.0),
        }
    }
}

// Both relocation byte offsets and the allocation must fit before any words are emitted.
fn table_bytes(body: usize, header: u32) -> Result<usize, VtableError> {
    let header = usize::try_from(header).map_err(|_| VtableError::TooLarge)?;
    let bytes = body.checked_add(header)
        .and_then(|words| words.checked_mul(idx(WORD_BYTES)))
        .ok_or(VtableError::TooLarge)?;
    if u32::try_from(bytes).is_err() || isize::try_from(bytes).is_err() {
        return Err(VtableError::TooLarge);
    }
    Ok(bytes)
}

/// The words after the header of `principal`'s tables, and which traits are its prefix.
pub struct Shape<'a> {
    pub principal: ItemKey,
    pub(crate) words: CapVec<Word>,
    /// The principal and its first supertrait chain: an upcast to one keeps the pointer.
    pub(crate) prefix: CapVec<ItemKey>,
    /// The composed supertrait argument types indexed by [`TraitArgs::At`], parameterized
    /// over the principal's `[Self = Param(0), principal args..]` (`Param(1)..`).
    tys: PortableTys<'a>,
}

impl Drop for Shape<'_> {
    fn drop(&mut self) {
        // The type table owns the allocator shared by all three columns.
        with alloc = self.tys.alloc() {
            self.words.clear_and_free();
            self.prefix.clear_and_free();
        }
    }
}

impl<'a> Shape<'a> {
    /// The shape of `principal`'s tables. `facts` is the world's [`ObjectTrait`] of a trait.
    /// Depth first without recursion: a stack of (trait, next supertrait, on the first chain,
    /// its arguments). A supertrait's arguments are substituted through its trait's own
    /// composed arguments: `trait A: B<[u8]>` with `trait B<X>: C<Option<X>>` lays `C` out at
    /// `[Option<[u8]>]`.
    pub fn of<'f>(principal: ItemKey, facts: impl Fn(ItemKey) -> Option<ObjectTrait<'f>>, alloc: Alloc<'a>) -> Result<Shape<'a>, VtableError> {
        let mut shape = Shape { principal, words: CapVec::new(), prefix: CapVec::new(), tys: PortableTys::new_in(alloc) };
        // A trait object of auto traits alone (`dyn Send + Sync`, no principal trait) has no
        // methods and no supertrait pointers: its vtable is only the 3-word `[drop, size, align]`
        // header (the Reference, "Auto traits").
        if principal == AUTO_ONLY_PRINCIPAL || principal == WITNESS_LAYOUT_PRINCIPAL {
            return Ok(shape);
        }
        let Shape { words, prefix, tys, .. } = &mut shape;
        // The traversal stack determines order. Keep lookup and fallible growth together.
        let mut seen = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
        let mut stack = crate::guarded::guard(CapVec::new(), alloc);
        let mut copied = crate::guarded::guard(CapVec::new(), alloc);
        let mut parent_with_self = crate::guarded::guard(CapVec::new(), alloc);
        with alloc = alloc {
            seen.0.try_insert(principal, TraitArgs::Principal).map_err(|r| VtableError::Allocation(r.why))?;
            stack.0.try_push((principal, 0, true, TraitArgs::Principal)).map_err(|r| VtableError::Allocation(r.why))?;
        }
        while let Some(frame) = stack.0.last_mut() {
            let (t, next, first, at) = *frame;
            let o = facts(t).ok_or(VtableError::NoTrait(t))?;
            if let Some(&s) = o.supers.get(next) {
                frame.1 = next + 1;
                let is_first = next == 0;
                let type_error = |cause| VtableError::SuperType { trait_: t, super_: s.trait_, cause };
                let written = o.tys.list(s.args).map_err(type_error)?;
                let composed = if written.is_empty() {
                    List::EMPTY
                } else {
                    copied.0.clear();
                    match at {
                        TraitArgs::Principal => {
                            for &a in written {
                                let c = tys.copy_from(o.tys, a, None).map_err(type_error)?;
                                with alloc = alloc {
                                    copied.0.try_push(c).map_err(|r| VtableError::Allocation(r.why))?;
                                }
                            }
                        }
                        TraitArgs::At(parent_list) => {
                            parent_with_self.0.clear();
                            let self_ty = tys.intern(PNode::Param(0)).map_err(type_error)?;
                            with alloc = alloc {
                                parent_with_self.0.try_push(self_ty).map_err(|r| VtableError::Allocation(r.why))?;
                            }
                            let own = tys.view().list(parent_list).map_err(type_error)?;
                            with alloc = alloc {
                                parent_with_self.0.try_extend_from_slice(own).map_err(VtableError::Allocation)?;
                            }
                            for &a in written {
                                let c = tys.copy_from(o.tys, a, Some(&parent_with_self.0)).map_err(type_error)?;
                                with alloc = alloc {
                                    copied.0.try_push(c).map_err(|r| VtableError::Allocation(r.why))?;
                                }
                            }
                        }
                    }
                    tys.intern_list(&copied.0).map_err(type_error)?
                };
                match seen.0.get(&s.trait_).copied() {
                    Some(before) => {
                        // The principal as its own supertrait is a cycle the checker refuses
                        // (E0391); it is met here only as already laid out.
                        let same = match before {
                            TraitArgs::Principal => true,
                            TraitArgs::At(b) => b == composed,
                        };
                        if !same {
                            return Err(VtableError::TwiceAtOtherArgs(s.trait_));
                        }
                    }
                    None => {
                        with alloc = alloc {
                            seen.0.try_insert(s.trait_, TraitArgs::At(composed))
                                .map_err(|r| VtableError::Allocation(r.why))?;
                            stack.0.try_push((s.trait_, 0, first && is_first, TraitArgs::At(composed)))
                                .map_err(|r| VtableError::Allocation(r.why))?;
                        }
                    }
                }
                continue;
            }
            stack.0.pop();
            with alloc = alloc {
                words.try_extend_from_iter(o.methods.iter().filter_map(|m| match m.dispatch {
                    MethodDispatch::None => None,
                    MethodDispatch::Direct => Some(Word::Method { trait_: t, item: m.item, args: at, by_value: false }),
                    MethodDispatch::ByValueShim => Some(Word::Method { trait_: t, item: m.item, args: at, by_value: true }),
                })).map_err(VtableError::Allocation)?;
                if first {
                    prefix.try_push(t).map_err(|r| VtableError::Allocation(r.why))?;
                } else {
                    words.try_push(Word::Super { trait_: t, args: at }).map_err(|r| VtableError::Allocation(r.why))?;
                }
            }
        }
        table_bytes(words.len(), HEADER_WORDS)?;
        Ok(shape)
    }

    /// The slot (after the header) of method `item`, `None` when it has none.
    pub fn slot(&self, item: ItemKey) -> Option<u32> {
        self.slot_info(item).map(|(slot, _)| slot)
    }

    /// The slot (after the header) of method `item` and whether it is a by-value `self` shim
    /// (`MethodDispatch::ByValueShim`); `None` when the method has no slot.
    pub fn slot_info(&self, item: ItemKey) -> Option<(u32, bool)> {
        self.words.iter().enumerate().find_map(|(at, w)| match *w {
            Word::Method { item: i, by_value, .. } if i == item => u32::try_from(at).ok().map(|s| (s, by_value)),
            Word::Method { .. } | Word::Super { .. } => None,
        })
    }

    /// How to upcast to supertrait `to`; `None` when `to` is not the principal or above it.
    pub fn upcast(&self, to: ItemKey) -> Option<Upcast> {
        if self.prefix.contains(&to) {
            return Some(Upcast::Prefix);
        }
        self.words
            .iter()
            .position(|w| matches!(*w, Word::Super { trait_, .. } if trait_ == to))
            .and_then(|at| u32::try_from(at).ok())
            .map(Upcast::Load)
    }
}

/// A table a built function takes the address of (`RefKind::Vtable`, by place in
/// `Built::vtables`): the concrete type and the principal trait with its arguments after `Self`,
/// types of the ground table. Placement makes the record ([`Shape::of`], [`Vtable::build`],
/// [`Vtable::record`]) once per program and fills the word with its address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VtableRef {
    pub concrete: PTy,
    pub principal: ItemKey,
    pub args: List,
    /// Optional bitmask of dispatchable method slots to materialize (`None` = full `dyn Trait`
    /// vtable with all methods and supertrait pointers; `Some(mask)` = witness table populating
    /// the six-word value witness header plus method slots `s` with
    /// `(mask >> s) & 1 != 0`, leaving uncalled method slots and supertrait pointers zeroed so
    /// dead trait methods are never materialized or declared reachable).
    pub slot_mask: Option<u64>,
}

/// A key naming one table: [`vtable_key`]'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VtableKey(pub ContentId);

const VTABLE_DOMAIN: &str = "blaze-build vtable key 1";

/// The key of `(concrete, principal<args>)`'s table, `shape` the principal's
/// [`ObjectTrait::shape`]: the types written as trees ([`instance_key`]'s form), never as
/// table indices.
pub fn vtable_key(concrete: PTy, principal: ItemKey, args: &[PTy], shape: ContentId, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<VtableKey, BuildError> {
    table_key(concrete, principal, args, shape, None, ground, scratch)
}

fn allocation(cause: AllocFailure) -> BuildError {
    BuildError::Vtable { at: None, error: VtableError::Allocation(cause) }
}

fn principal_types<'a>(concrete: PTy, args: &[PTy], scratch: Alloc<'a>)
    -> Result<crate::guarded::Guarded<'a, CapVec<PTy>>, BuildError>
{
    let mut types = crate::guarded::guard(CapVec::new(), scratch);
    with alloc = scratch {
        types.0.try_extend_from_iter(core::iter::once(concrete).chain(args.iter().copied()))
            .map_err(allocation)?;
    }
    Ok(types)
}

fn table_key(concrete: PTy, principal: ItemKey, args: &[PTy], shape: ContentId, mask: Option<u64>, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<VtableKey, BuildError> {
    let mut code = Hasher::new(if mask.is_some() { "blaze-build poly witness table 2" } else { VTABLE_DOMAIN });
    code.id(&shape).update(&principal.0.to_le_bytes());
    if let Some(mask) = mask {
        code.update(&mask.to_le_bytes());
    }
    let all = principal_types(concrete, args, scratch)?;
    let list = ground.intern_list(&all.0).map_err(BuildError::Erasure)?;
    Ok(VtableKey(instance_key(code.finish(), list, ground.view(), scratch)?.0))
}

/// What a body's code reads of a trait's shape (codegen.md, "Trait objects: vtables and dynamic
/// calls", "What a function's key holds of a trait"): a word number, which is the only fact of
/// the shape the code holds. An unsizing to `dyn Tr` reads none (its table is a relocation by
/// `(concrete, principal, args)`, resolved to today's [`VtableKey`] at link), nor does a read of
/// header words 0 to 2 (drop, size, alignment).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectRead {
    /// A dynamic call of `method` through an object of `principal`: the slot it loads.
    Call { principal: ItemKey, method: ItemKey, slot: u32 },
    /// An upcast from `dyn from` to `dyn to`: `None` the same table pointer (`to` on `from`'s
    /// first supertrait chain), else the slot whose word is `to`'s table.
    Upcast { from: ItemKey, to: ItemKey, slot: Option<u32> },
}

/// The key of a function's record: its [`InstanceKey`] (code identity and arguments, by which
/// references name it) and the [`ObjectRead`]s of its body, in expression order. Computed before
/// the build, from the checked body and the world's [`ObjectTrait`]s ([`crate::object_reads`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RecordKey(pub ContentId);

const RECORD_DOMAIN: &str = "blaze-build fn record key 2";

/// [`RecordKey`] of `instance` whose body reads `reads` (in the order [`crate::object_reads`]
/// gives them: expression order, deterministic).
pub fn record_key(instance: InstanceKey, reads: &[ObjectRead]) -> RecordKey {
    let mut h = Hasher::new(RECORD_DOMAIN);
    h.id(&instance.0).update(&Cast::<usize, u64>::widen(reads.len()).to_le_bytes());
    for r in reads {
        match *r {
            ObjectRead::Call { principal, method, slot } => {
                h.update(&[0]).update(&principal.0.to_le_bytes()).update(&method.0.to_le_bytes()).update(&slot.to_le_bytes());
            }
            ObjectRead::Upcast { from, to, slot } => {
                let word = slot.map_or(0, |s| u64::from(s) + 1);
                h.update(&[1]).update(&from.0.to_le_bytes()).update(&to.0.to_le_bytes()).update(&word.to_le_bytes());
            }
        }
    }
    RecordKey(h.finish())
}

/// What a relocation word of a table becomes the address of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VtableTarget {
    /// A fn instance's entry: the drop glue, or a trait method at `[T, trait args..]` (the
    /// world resolves it to the impl's, as for any trait method call).
    Fn(Instance),
    /// A by-value `self` trait method (`FnOnce::call_once` at `[T, Args]`): the world resolves
    /// `Instance` to the concrete callee (closure, fn shim, or impl method) and wraps it in a
    /// [`crate::VTABLE_SHIM_ITEM`] shim taking `*mut T` as parameter 0.
    ByValueShim(Instance),
    /// The same concrete type's table for a supertrait off the first chain, with its grounded
    /// arguments after `Self`.
    Super(VtableRef),
}

/// One table: its bytes (the header's size and alignment, every other word 0) and relocations
/// (sorted by offset).
pub struct Vtable<A: Allocator> {
    pub bytes: Vec<u8, A>,
    pub relocs: Vec<(u32, VtableTarget), A>,
}

impl<A: Allocator + Copy> Vtable<A> {
    /// `concrete`'s table for `shape`'s principal at `args` (the principal's arguments, types of
    /// the ground table, which `concrete` is in too). `size` and `align` are bytes; `drop` the
    /// glue instance when `concrete` needs drop. A witness supplies the selected method slots
    /// and concrete layout for the extra-inhabitant words. Table words stay eight
    /// bytes wide. Witnesses access the payload at its target pointer width.
    pub fn build(
        shape: &Shape<'_>,
        concrete: PTy,
        args: &[PTy],
        size: u64,
        align: u64,
        drop: Option<Instance>,
        witness: Option<(u64, Layout)>,
        ground: &mut PortableTys<'_>,
        facts: &dyn LayoutFacts,
        scratch: Alloc<'_>,
        alloc: A,
    ) -> Result<Vtable<A>, BuildError> {
        // DST projection rounds with `align - 1` and assumes the payload is padded.
        if !align.is_power_of_two() || size % align != 0 {
            return Err(BuildError::Malformed { what: "a vtable with invalid concrete size or alignment" });
        }
        if let Some((_, layout)) = witness {
            // Equal size and alignment do not imply equal niches (e.g. bool and u8).
            // An unsized row only describes its prefix, never the complete payload.
            if layout.ty != concrete || layout.tail != crate::layout::Tail::Sized {
                return Err(BuildError::Malformed { what: "a witness without the concrete type's sized layout" });
            }
            if layout.size != size || u32::from(layout.align) != align.trailing_zeros() {
                return Err(BuildError::Malformed { what: "a witness layout inconsistent with its vtable header" });
            }
        }
        let header_words = if witness.is_some() { WITNESS_HEADER_WORDS } else { HEADER_WORDS };
        let len = table_bytes(shape.words.len(), header_words)
            .map_err(|_| BuildError::Malformed { what: "a vtable past the relocation byte limit" })?;
        let words = len / idx(WORD_BYTES);
        let too_large = |_| BuildError::Malformed { what: "a vtable too large for host storage" };
        let mut bytes = Vec::new_in(alloc);
        bytes.try_reserve_exact(len).map_err(too_large)?;
        bytes.extend_from_slice(&0u64.to_le_bytes());
        bytes.extend_from_slice(&size.to_le_bytes());
        bytes.extend_from_slice(&align.to_le_bytes());
        let mut relocs = Vec::new_in(alloc);
        relocs.try_reserve_exact(words).map_err(too_large)?;
        if let Some(glue) = drop {
            relocs.push((0, VtableTarget::Fn(glue)));
        }
        if let Some((_, layout)) = witness {
            let ptr_bytes = layout.ptr_bytes;
            let extra = layout.niche.map_or(0, |niche| u64::try_from(niche.available(ptr_bytes)).unwrap_or(u64::MAX));
            bytes.extend_from_slice(&extra.to_le_bytes());
            let spec = SinglePayloadTagSpec::of(&layout)?;
            let get = VwtEnumTag { is_store: false, ptr_bytes, spec }.instance(ground)?;
            let store = VwtEnumTag { is_store: true, ptr_bytes, spec }.instance(ground)?;
            let invalid = |_| BuildError::Malformed { what: "a negative witness tag offset" };
            relocs.push((u32::try_from(WITNESS_GET_TAG_OFFSET).map_err(invalid)?, VtableTarget::Fn(get)));
            relocs.push((u32::try_from(WITNESS_STORE_TAG_OFFSET).map_err(invalid)?, VtableTarget::Fn(store)));
        }
        bytes.resize(len, 0u8);
        let with_args = principal_types(concrete, args, scratch)?;
        let principal_args = ground.intern_list(&with_args.0).map_err(BuildError::Erasure)?;
        let shape_view = shape.tys.view();
        let mut picked = crate::guarded::guard(CapVec::new(), scratch);
        for (i, w) in shape.words.iter().enumerate() {
            let word_idx = u32::try_from(i).map_err(|_| BuildError::Malformed { what: "a vtable past 2^32 words" })?;
            if let Some((mask, _)) = witness {
                match *w {
                    Word::Method { .. } if i < 64 && ((mask >> i) & 1) != 0 => {}
                    Word::Method { .. } | Word::Super { .. } => continue,
                }
            }
            let offset = WORD_BYTES * (header_words + word_idx);
            let to = match *w {
                Word::Method { item, args: TraitArgs::Principal, by_value, .. } => {
                    let inst = Instance { item, args: principal_args };
                    if by_value { VtableTarget::ByValueShim(inst) } else { VtableTarget::Fn(inst) }
                }
                Word::Method { item, args: TraitArgs::At(list), by_value, .. } => {
                    let at = shape_view.list(list).map_err(BuildError::Erasure)?;
                    picked.0.clear();
                    with alloc = scratch {
                        picked.0.try_push(concrete).map_err(|r| allocation(r.why))?;
                    }
                    for &a in at {
                        let g = crate::instance::ground(shape_view, a, &with_args.0, ground, scratch, facts)?;
                        with alloc = scratch {
                            picked.0.try_push(g).map_err(|r| allocation(r.why))?;
                        }
                    }
                    let args: List = ground.intern_list(&picked.0).map_err(BuildError::Erasure)?;
                    let inst = Instance { item, args };
                    if by_value { VtableTarget::ByValueShim(inst) } else { VtableTarget::Fn(inst) }
                }
                Word::Super { trait_, args: TraitArgs::Principal } => {
                    let args: List = ground.intern_list(args).map_err(BuildError::Erasure)?;
                    VtableTarget::Super(VtableRef { concrete, principal: trait_, args, slot_mask: None })
                }
                Word::Super { trait_, args: TraitArgs::At(list) } => {
                    let at = shape_view.list(list).map_err(BuildError::Erasure)?;
                    picked.0.clear();
                    for &a in at {
                        let g = crate::instance::ground(shape_view, a, &with_args.0, ground, scratch, facts)?;
                        with alloc = scratch {
                            picked.0.try_push(g).map_err(|r| allocation(r.why))?;
                        }
                    }
                    let args: List = ground.intern_list(&picked.0).map_err(BuildError::Erasure)?;
                    VtableTarget::Super(VtableRef { concrete, principal: trait_, args, slot_mask: None })
                }
            };
            relocs.push((offset, to));
        }
        Ok(Vtable { bytes, relocs })
    }

    /// The table as the store's data record: each relocation named by key (`fn_key` gives an
    /// instance's, `super_key` a supertrait table's), the words holding addend 0.
    pub fn record<E>(
        &self,
        mut fn_key: impl FnMut(Instance) -> Result<InstanceKey, E>,
        mut super_key: impl FnMut(VtableRef) -> Result<VtableKey, E>,
        alloc: A,
    ) -> Result<DataRecord<A>, E> {
        let mut bytes = Vec::with_capacity_in(self.bytes.len(), alloc);
        bytes.extend_from_slice(&self.bytes);
        let mut relocs = Vec::with_capacity_in(self.relocs.len(), alloc);
        for &(offset, to) in self.relocs.iter() {
            let target = match to {
                VtableTarget::Fn(i) | VtableTarget::ByValueShim(i) => DataTarget::Fn(fn_key(i)?),
                VtableTarget::Super(s) => DataTarget::Vtable(super_key(s)?),
            };
            relocs.push(DataReloc { offset, target });
        }
        let mut allocs = Vec::with_capacity_in(1, alloc);
        allocs.push(DataAlloc { bytes, align: 3, mutable: false, relocs });
        Ok(DataRecord { allocs })
    }
}

// ---------------------------------------------------------------------------
// Phase 2: Polymorphic Reference/Box Witness-Table Descriptors (`PolyWitness`)
// ---------------------------------------------------------------------------

/// Header word count of a [`PolyWitness`] table.
pub const WITNESS_HEADER_WORDS: u32 = 6;

/// Byte offset of the `drop_in_place` function pointer inside a [`PolyWitness`] table (word 0).
pub const WITNESS_DROP_OFFSET: i32 = 0;

/// Byte offset of the concrete type's byte size inside a [`PolyWitness`] table (word 1).
pub const WITNESS_SIZE_OFFSET: i32 = 8;

/// Byte offset of the concrete type's alignment inside a [`PolyWitness`] table (word 2).
pub const WITNESS_ALIGN_OFFSET: i32 = 16;

/// Byte offset of the count of extra inhabitants (word 3).
pub const WITNESS_EXTRA_INHABITANTS_OFFSET: i32 = 24;
/// Byte offset of the getter for a single-payload enum's tag (word 4).
pub const WITNESS_GET_TAG_OFFSET: i32 = 32;
/// Byte offset of the setter for a single-payload enum's tag (word 5).
pub const WITNESS_STORE_TAG_OFFSET: i32 = 40;

/// The part of a payload's layout read or written by its single-payload enum witnesses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SinglePayloadTagSpec {
    Pointer { offset: u32, start: u64 },
    Niche { offset: u32, prim_bytes: u8, start: u128 },
    Direct { tag_bytes: u8 },
}

impl SinglePayloadTagSpec {
    pub fn of(layout: &Layout) -> Result<Self, BuildError> {
        let ptr_bytes = layout.ptr_bytes;
        if !matches!(ptr_bytes, 4 | 8) {
            return Err(BuildError::Malformed { what: "an unsupported witness pointer width" });
        }
        if let Some(niche) = layout.niche {
            let size = niche.scalar.prim.size_for(ptr_bytes)
                .ok_or(BuildError::Malformed { what: "an invalid witness scalar width" })?;
            if niche.offset.checked_add(size).map_or(true, |end| end > layout.size) {
                return Err(BuildError::Malformed { what: "a witness enum niche outside the payload" });
            }
            if let Some((start, reserved)) = niche.reserve(1, ptr_bytes) {
                let offset = u32::try_from(niche.offset)
                    .map_err(|_| BuildError::Malformed { what: "a witness enum niche offset exceeds u32" })?;
                if reserved.prim == Prim::Ptr {
                    let start = u64::try_from(start)
                        .map_err(|_| BuildError::Malformed { what: "a witness pointer niche exceeds the address width" })?;
                    return Ok(Self::Pointer { offset, start });
                }
                let prim_bytes = u8::try_from(size)
                    .map_err(|_| BuildError::Malformed { what: "a witness enum niche primitive exceeds 255 bytes" })?;
                return Ok(Self::Niche { offset, prim_bytes, start });
            }
        }
        let tag_bytes = if layout.align <= 4 && (!layout.is_zst() || layout.align > 0) { 1 << layout.align } else { 1 };
        Ok(Self::Direct { tag_bytes })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VwtEnumTag {
    pub is_store: bool,
    ptr_bytes: u8,
    pub spec: SinglePayloadTagSpec,
}

impl VwtEnumTag {
    fn check_spec(self) -> Result<(), BuildError> {
        let (offset, bytes, start) = match self.spec {
            SinglePayloadTagSpec::Direct { tag_bytes } => (0, tag_bytes, 0),
            SinglePayloadTagSpec::Pointer { offset, start } => (offset, self.ptr_bytes, u128::from(start)),
            SinglePayloadTagSpec::Niche { offset, prim_bytes, start } => (offset, prim_bytes, start),
        };
        if matches!(self.ptr_bytes, 4 | 8)
            && matches!(bytes, 1 | 2 | 4 | 8 | 16)
            // The complete access, including the high half of a u128, must fit.
            && crate::layout::fits_object(self.ptr_bytes, u64::from(offset) + u64::from(bytes))
            && start <= crate::layout::mask(u32::from(bytes) * 8)
        {
            Ok(())
        } else {
            Err(BuildError::Malformed { what: "a witness enum tag does not fit its target width" })
        }
    }

    fn identity(self) -> (u64, u128) {
        // Bit 3 distinguishes 32-bit address parameters even for integer tags.
        // Preserve existing 64-bit keys.
        let flags = u64::from(self.is_store) | (u64::from(self.ptr_bytes == 4) << 3);
        match self.spec {
            SinglePayloadTagSpec::Direct { tag_bytes } => (flags | u64::from(tag_bytes) << 8, 0),
            SinglePayloadTagSpec::Pointer { offset, start } => {
                (flags | 4 | u64::from(self.ptr_bytes) << 8 | u64::from(offset) << 16, u128::from(start))
            }
            SinglePayloadTagSpec::Niche { offset, prim_bytes, start } => {
                (flags | 2 | u64::from(prim_bytes) << 8 | u64::from(offset) << 16, start)
            }
        }
    }

    fn instance(self, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
        self.check_spec()?;
        let full = |_| BuildError::Malformed { what: "the ground table is full" };
        let (kind, start) = self.identity();
        let ty = ground.intern(PNode::Uint(UintTy::U128)).map_err(full)?;
        let kind = ground.intern(PNode::ConstValue { ty, bits: u128::from(kind) }).map_err(full)?;
        let start = ground.intern(PNode::ConstValue { ty, bits: start }).map_err(full)?;
        let args = ground.intern_list(&[kind, start]).map_err(full)?;
        Ok(Instance { item: VWT_ENUM_TAG_ITEM, args })
    }

    pub fn of(instance: Instance, ground: PTys<'_>) -> Option<Self> {
        if instance.item != VWT_ENUM_TAG_ITEM {
            return None;
        }
        let [kind, start] = ground.list(instance.args).ok()? else { return None };
        // Only the pair of u128 constants emitted by instance() has this identity.
        let word = |arg| {
            let PNode::ConstValue { ty, bits } = ground.node(arg).ok()? else { return None };
            (ground.node(ty).ok()? == PNode::Uint(UintTy::U128)).then_some(bits)
        };
        let kind = word(*kind)?;
        let start = word(*start)?;
        let bytes = u8::try_from((kind >> 8) & 0xff).ok()?;
        let ptr_bytes = if kind & 8 != 0 { 4 } else { DEFAULT_PTR_BYTES };
        let spec = if (kind & 4) != 0 {
            SinglePayloadTagSpec::Pointer { offset: u32::try_from(kind >> 16).ok()?, start: u64::try_from(start).ok()? }
        } else if (kind & 2) != 0 {
            SinglePayloadTagSpec::Niche { offset: u32::try_from(kind >> 16).ok()?, prim_bytes: bytes, start }
        } else {
            SinglePayloadTagSpec::Direct { tag_bytes: bytes }
        };
        let tag = Self { is_store: kind & 1 != 0, ptr_bytes, spec };
        (tag.check_spec().is_ok() && tag.identity() == (u64::try_from(kind).ok()?, start)).then_some(tag)
    }

    /// Stable independently of the caller that first reached the witness table.
    pub fn key(self) -> InstanceKey {
        let (kind, start) = self.identity();
        let mut hash = Hasher::new("blaze-build value witness enum tag 1");
        hash.update(&kind.to_le_bytes()).update(&start.to_le_bytes());
        InstanceKey(hash.finish())
    }

    /// Build a tag leaf as a verified LIR function.
    pub fn build<A: Allocator + Copy>(self, alloc: A) -> Result<Built<A>, BuildError> {
        // The caller can replace the public spec after decoding.
        self.check_spec()?;
        let mut b = Builder::<A, Full>::new_in(u32::from(self.ptr_bytes) * 8, alloc);
        let addr = Param::of(Ty::PTR);
        let variant = Param::of(Ty::I32);
        let rets = [Param::of(Ty::I32)];
        let sig = if self.is_store {
            b.sig(Conv::C, Variadic::No, &[addr, variant, Param::of(Ty::I32)], &[])
        } else {
            b.sig(Conv::C, Variadic::No, &[addr, variant], &rets)
        };
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let addr = b.param(Ty::PTR);
        let variant = b.param(Ty::I32);
        let payload = if self.is_store { b.param(Ty::I32) } else { variant };
        // A 128-bit integer tag is accessed as two 64-bit words.
        let integer = |bytes: u8| {
            Ty::int(if bytes == 16 { 64 } else { u32::from(bytes) * 8 }).ok_or(BuildError::Malformed {
                what: "a witness enum tag has an unsupported width",
            })
        };
        let (bytes, word, niche) = match self.spec {
            SinglePayloadTagSpec::Direct { tag_bytes } => (tag_bytes, integer(tag_bytes)?, None),
            SinglePayloadTagSpec::Pointer { offset, start } => {
                let pointer = crate::lower_lir::pointer_tag(&mut b, u128::from(start));
                (self.ptr_bytes, Ty::PTR, Some((offset, pointer, 0)))
            }
            SinglePayloadTagSpec::Niche { offset, prim_bytes, start } => {
                let word = integer(prim_bytes)?;
                let lo = b.iconst(word, start & u128::from(u64::MAX));
                (prim_bytes, word, Some((offset, lo, start >> 64)))
            }
        };
        let mem = MemAttrs::aligned(0);
        if self.is_store {
            if let Some((offset, lo, high)) = niche {
                let same = b.icmp(IntCond::Eq, variant, payload);
                let done = b.create_block(BlockKind::Normal);
                let empty = b.create_block(BlockKind::Normal);
                b.br(Flags::NONE, same, (done, &[]), (empty, &[]));
                b.begin(empty);
                let (addr, offset) = tag_addr(&mut b, addr, offset);
                b.store(Flags::NONE, lo, addr, offset, mem);
                if bytes == 16 {
                    let hi = b.iconst(Ty::I64, high);
                    b.store(Flags::NONE, hi, addr, offset + 8, mem);
                }
                b.jump((done, &[]));
                b.begin(done);
            } else {
                let tag = match bytes {
                    1 | 2 => b.convert(Op::Trunc, Flags::NONE, word, variant),
                    4 => variant,
                    _ => b.convert(Op::Zext, Flags::NONE, word, variant),
                };
                b.store(Flags::NONE, tag, addr, 0, mem);
                if bytes == 16 {
                    let zero = b.iconst(Ty::I64, 0);
                    b.store(Flags::NONE, zero, addr, 8, mem);
                }
            }
            b.ret(&[]);
        } else {
            let tag = if let Some((offset, start_lo, high)) = niche {
                let (addr, offset) = tag_addr(&mut b, addr, offset);
                let lo = b.load(word, Flags::NONE, addr, offset, mem);
                let mut absent = b.icmp(IntCond::Eq, lo, start_lo);
                if bytes == 16 {
                    let hi = b.load(Ty::I64, Flags::NONE, addr, offset + 8, mem);
                    let start_hi = b.iconst(Ty::I64, high);
                    let hi_equal = b.icmp(IntCond::Eq, hi, start_hi);
                    absent = b.binary(Op::And, Flags::NONE, absent, hi_equal);
                }
                let one = b.iconst(Ty::I32, 1);
                let empty = b.binary(Op::Sub, Flags::NONE, one, payload);
                b.select(Flags::NONE, absent, empty, payload)
            } else {
                let tag = b.load(word, Flags::NONE, addr, 0, mem);
                match bytes {
                    1 | 2 => b.convert(Op::Zext, Flags::NONE, Ty::I32, tag),
                    4 => tag,
                    _ => b.convert(Op::Trunc, Flags::NONE, Ty::I32, tag),
                }
            };
            b.ret(&[tag]);
        }
        Ok(Built {
            func: b.finish_verified().map_err(BuildError::Lir)?,
            refs: Vec::new_in(alloc),
            statics: Vec::new_in(alloc),
            thread_locals: Vec::new_in(alloc),
            vtables: Vec::new_in(alloc),
            traps: Vec::new_in(alloc),
            copy_insts: 0,
        })
    }
}

fn tag_addr<A: Allocator + Copy>(b: &mut Builder<A, Full>, addr: Value, offset: u32) -> (Value, i32) {
    match i32::try_from(offset) {
        Ok(off) if off <= i32::MAX - 8 => (addr, off),
        Ok(_) | Err(_) => {
            let offset = b.iconst(b.usize_ty(), u128::from(offset));
            (b.ptr_add(Flags::NONE, addr, offset), 0)
        }
    }
}

/// Hard cap on hidden `*const PolyWitness` parameters passed to one witness-erased generic body
/// (Rule 18: guarantees witness pointers fit in registers alongside normal arguments).
pub const MAX_WITNESS_BOUNDS: usize = 4;

/// One trait bound carried by a hidden `*const PolyWitness` parameter into a 1× witness-erased
/// generic function body (`fn<T: Tr1 + Tr2>(&T | &mut T | *const T | *mut T | &Box<T>)`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PolyWitnessBound {
    /// Generic parameter index (`PNode::Param(param_index)`) erased to `OpaqueThin`.
    pub param_index: u32,
    /// Principal trait whose vtable/witness table is passed at this hidden argument slot.
    pub principal: ItemKey,
    /// Ground trait arguments after `Self` in the program's ground [`PortableTys`] table
    /// (`List::EMPTY` for non-generic traits).
    pub args: List,
}

/// Resolved indirect-dispatch slot inside a [`PolyWitness`] table for one trait method call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PolyWitnessSlot {
    /// Zero-based index into the function's hidden witness parameters (`0..MAX_WITNESS_BOUNDS`).
    pub witness_arg: u32,
    /// Principal trait of the witness table providing `method`.
    pub principal: ItemKey,
    /// Trait method item key resolved via `Shape::slot_info`.
    pub method: ItemKey,
    /// Zero-based slot index AFTER [`WITNESS_HEADER_WORDS`].
    pub slot: u32,
}

/// Polymorphic witness-table descriptor with a six-word value witness header and method slots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PolyWitness {
    /// Header word count (`WITNESS_HEADER_WORDS`).
    pub header_words: u32,
    /// Number of slots following the witness header.
    pub body_words: u32,
    /// Principal trait represented by this witness table.
    pub principal: ItemKey,
    /// World shape digest (`ObjectTrait::shape`) covered by this table's Rule 21 cache key.
    pub shape: ContentId,
}

impl PolyWitness {
    /// Builds a [`PolyWitness`] descriptor for `principal` from its [`Shape`] and world `shape`
    /// digest (`ObjectTrait::shape`).
    pub fn of_shape(shape: &Shape<'_>, digest: ContentId) -> Result<PolyWitness, VtableError> {
        let body_words = u32::try_from(shape.words.len()).map_err(|_| VtableError::TooLarge)?;
        table_bytes(shape.words.len(), WITNESS_HEADER_WORDS)?;
        Ok(PolyWitness {
            header_words: WITNESS_HEADER_WORDS,
            body_words,
            principal: shape.principal,
            shape: digest,
        })
    }

    /// Total byte length of this witness table (`8 * (WITNESS_HEADER_WORDS + body_words)`).
    #[inline]
    pub const fn byte_len(self) -> u64 {
        Cast::<u32, u64>::widen(WORD_BYTES)
            * (Cast::<u32, u64>::widen(self.header_words) + Cast::<u32, u64>::widen(self.body_words))
    }

    /// Byte offset of method slot `slot`: `8 * (WITNESS_HEADER_WORDS + slot)`.
    pub fn method_offset(slot: u32) -> Result<i32, BuildError> {
        let word = WITNESS_HEADER_WORDS
            .checked_add(slot)
            .ok_or(BuildError::Malformed { what: "a poly-witness slot past 2^32 words" })?;
        let off = word
            .checked_mul(WORD_BYTES)
            .ok_or(BuildError::Malformed { what: "a poly-witness slot past 2^32 bytes" })?;
        i32::try_from(off).map_err(|_| BuildError::Malformed { what: "a poly-witness slot past 2^31 bytes" })
    }

    /// Builds the content-addressed [`VtableRef`] for `bound` at concrete generic arguments
    /// `concrete_args` (ground types), scoped to `slot_mask` so witness tables materialize ONLY
    /// the method slots actually invoked by the witness body.
    pub fn vtable_ref_for(
        bound: PolyWitnessBound,
        slot_mask: Option<u64>,
        concrete_args: &[PTy],
    ) -> Result<VtableRef, BuildError> {
        let invalid = || BuildError::Malformed { what: "a poly-witness bound param index past concrete args" };
        let index = usize::try_from(bound.param_index).map_err(|_| invalid())?;
        let concrete = *concrete_args.get(index).ok_or_else(invalid)?;
        Ok(VtableRef { concrete, principal: bound.principal, args: bound.args, slot_mask })
    }
}

/// Content-addressed key for `(concrete, bound.principal<bound.args>)`'s [`PolyWitness`] table.
///
pub fn poly_witness_key(
    concrete: PTy,
    principal: ItemKey,
    args: &[PTy],
    shape: ContentId,
    slot_mask: u64,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<VtableKey, BuildError> {
    table_key(concrete, principal, args, shape, Some(slot_mask), ground, scratch)
}

#[cfg(test)]
mod tests;
