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

use core::alloc::Allocator;
use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_typeck::{CheckError, ItemKey, List, PNode, PTy, PTys, PortableTys};

use crate::data::{DataAlloc, DataRecord, DataReloc, DataTarget};
use crate::layout::LayoutFacts;
use crate::{BuildError, Instance, InstanceKey, instance_key};

/// Words before the methods: the drop glue, the size, the alignment.
pub const HEADER_WORDS: u32 = 3;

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

/// Which arguments a trait of a table's tree is instantiated at, in [`Shape::tys`],
/// parameterized over the principal's `[Self = Param(0), principal args..]` (`Param(1)..`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TraitArgs {
    /// The principal: its own `[concrete, principal args..]`.
    Principal,
    /// A supertrait: its arguments after `Self`, as a list in [`Shape::tys`] (`List::EMPTY`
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
    /// The world gave no [`ObjectTrait`] for this trait.
    NoTrait(ItemKey),
    /// A table past 2^32 words (or its type table is full).
    TooLarge,
    /// Supertrait `super_` of `trait_` names an argument past `trait_`'s own arguments, or a
    /// malformed type list in `ObjectTrait::tys`: the world's facts are malformed.
    SuperArg { trait_: ItemKey, super_: ItemKey },
    /// A trait reached twice in one tree at different arguments (`trait X: A<u8> + A<u16>`):
    /// a slot or an upcast named by the trait alone would be ambiguous.
    TwiceAtOtherArgs(ItemKey),
}

impl fmt::Display for VtableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VtableError::NoTrait(t) => write!(f, "trait {:#x}: no trait-object facts (its methods and supertraits)", t.0),
            VtableError::TooLarge => write!(f, "a vtable of more than 2^32 words"),
            VtableError::SuperArg { trait_, super_ } => {
                write!(f, "trait {:#x}: its supertrait {:#x} names an argument past the trait's own (malformed trait-object facts)", trait_.0, super_.0)
            }
            VtableError::TwiceAtOtherArgs(t) => write!(f, "trait {:#x} is reached twice in one table's supertraits at different arguments, which a table does not carry", t.0),
        }
    }
}

fn map_copy_err(e: CheckError, bad: VtableError) -> VtableError {
    match e {
        CheckError::Limit(_) => VtableError::TooLarge,
        _ => bad,
    }
}

/// The words after the header of `principal`'s tables, and which traits are its prefix.
pub struct Shape<'a> {
    pub principal: ItemKey,
    pub words: blaze_own::Vec<Word, Alloc<'a>>,
    /// The principal and its first supertrait chain: an upcast to one keeps the pointer.
    pub prefix: blaze_own::Vec<ItemKey, Alloc<'a>>,
    /// The composed supertrait argument types indexed by [`TraitArgs::At`], parameterized
    /// over the principal's `[Self = Param(0), principal args..]` (`Param(1)..`).
    pub tys: PortableTys<'a>,
}

impl<'a> Shape<'a> {
    /// The shape of `principal`'s tables. `facts` is the world's [`ObjectTrait`] of a trait.
    /// Depth first without recursion: a stack of (trait, next supertrait, on the first chain,
    /// its arguments). A supertrait's arguments are substituted through its trait's own
    /// composed arguments: `trait A: B<[u8]>` with `trait B<X>: C<Option<X>>` lays `C` out at
    /// `[Option<[u8]>]`.
    pub fn of<'f>(principal: ItemKey, facts: impl Fn(ItemKey) -> Option<ObjectTrait<'f>>, alloc: Alloc<'a>) -> Result<Shape<'a>, VtableError> {
        let mut words = blaze_own::Vec::new_in(alloc);
        let mut prefix = blaze_own::Vec::new_in(alloc);
        let mut tys = PortableTys::new_in(alloc);
        // A trait object of auto traits alone (`dyn Send + Sync`, no principal trait) has no
        // methods and no supertrait pointers: its vtable is only the 3-word `[drop, size, align]`
        // header (the Reference, "Auto traits").
        if principal == AUTO_ONLY_PRINCIPAL {
            return Ok(Shape { principal, words, prefix, tys });
        }
        let mut seen = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let mut stack = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let mut copied = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let mut parent_with_self = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        with alloc = alloc {
            seen.0.push((principal, TraitArgs::Principal));
            stack.0.push((principal, 0, true, TraitArgs::Principal));
        }
        while let Some(&(t, next, first, at)) = stack.0.last() {
            let o = facts(t).ok_or(VtableError::NoTrait(t))?;
            if let Some(&s) = o.supers.get(next) {
                let top = stack.0.len() - 1;
                stack.0[top].1 = next + 1;
                let is_first = next == 0;
                let bad = VtableError::SuperArg { trait_: t, super_: s.trait_ };
                let written = o.tys.list(s.args).map_err(|_| bad)?;
                let composed = if written.is_empty() {
                    List::EMPTY
                } else {
                    copied.0.clear();
                    match at {
                        TraitArgs::Principal => {
                            for &a in written {
                                let c = tys.copy_from(o.tys, a, None).map_err(|e| map_copy_err(e, bad))?;
                                with alloc = alloc {
                                    copied.0.push(c);
                                }
                            }
                        }
                        TraitArgs::At(parent_list) => {
                            parent_with_self.0.clear();
                            let self_ty = tys.intern(PNode::Param(0)).map_err(|_| VtableError::TooLarge)?;
                            with alloc = alloc {
                                parent_with_self.0.push(self_ty);
                            }
                            let own = tys.view().list(parent_list).map_err(|_| bad)?;
                            with alloc = alloc {
                                parent_with_self.0.extend_from_slice(own);
                            }
                            for &a in written {
                                let c = tys.copy_from(o.tys, a, Some(&parent_with_self.0)).map_err(|e| map_copy_err(e, bad))?;
                                with alloc = alloc {
                                    copied.0.push(c);
                                }
                            }
                        }
                    }
                    tys.intern_list(&copied.0).map_err(|_| VtableError::TooLarge)?
                };
                match seen.0.iter().find(|(k, _)| *k == s.trait_).map(|&(_, before)| before) {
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
                            seen.0.push((s.trait_, TraitArgs::At(composed)));
                            stack.0.push((s.trait_, 0, first && is_first, TraitArgs::At(composed)));
                        }
                    }
                }
                continue;
            }
            stack.0.pop();
            words.extend(o.methods.iter().filter_map(|m| match m.dispatch {
                MethodDispatch::None => None,
                MethodDispatch::Direct => Some(Word::Method { trait_: t, item: m.item, args: at, by_value: false }),
                MethodDispatch::ByValueShim => Some(Word::Method { trait_: t, item: m.item, args: at, by_value: true }),
            }));
            match first {
                true => prefix.push(t),
                false => words.push(Word::Super { trait_: t, args: at }),
            }
        }
        u32::try_from(words.len()).ok().and_then(|n| n.checked_add(HEADER_WORDS)).ok_or(VtableError::TooLarge)?;
        Ok(Shape { principal, words, prefix, tys })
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
            _ => None,
        })
    }

    /// How to upcast to supertrait `to`; `None` when `to` is not the principal or above it.
    pub fn upcast(&self, to: ItemKey) -> Option<Upcast> {
        if self.prefix.scan_for(&to).is_some() {
            return Some(Upcast::Prefix);
        }
        self.words
            .iter()
            .position(|w| matches!(*w, Word::Super { trait_, .. } if trait_ == to))
            .and_then(|at| u32::try_from(at).ok())
            .map(Upcast::Load)
    }
}

/// Sentinel principal for a trait object of auto traits alone (e.g. `dyn Send + Sync`), whose
/// vtable contains only the 3-word `[drop_in_place, size, align]` header.
pub const AUTO_ONLY_PRINCIPAL: ItemKey = ItemKey(0);

/// A table a built function takes the address of (`RefKind::Vtable`, by place in
/// `Built::vtables`): the concrete type and the principal trait with its arguments after `Self`,
/// types of the ground table. Placement makes the record ([`Shape::of`], [`Vtable::build`],
/// [`Vtable::record`]) once per program and fills the word with its address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VtableRef {
    pub concrete: PTy,
    pub principal: ItemKey,
    pub args: List,
}

/// A key naming one table: [`vtable_key`]'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VtableKey(pub ContentId);

const VTABLE_DOMAIN: &str = "blaze-build vtable key 1";

/// The key of `(concrete, principal<args>)`'s table, `shape` the principal's
/// [`ObjectTrait::shape`]: the types written as trees ([`instance_key`]'s form), never as
/// table indices.
pub fn vtable_key(concrete: PTy, principal: ItemKey, args: &[PTy], shape: ContentId, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<VtableKey, BuildError> {
    let mut code = Hasher::new(VTABLE_DOMAIN);
    code.id(&shape).update(&principal.0.to_le_bytes());
    let mut all = with alloc = scratch {
        crate::guarded::guard(blaze_own::cap::Vec::with_capacity(1 + args.len()), scratch)
    };
    with alloc = scratch {
        all.0.push(concrete);
        all.0.extend_from_slice(args);
    }
    let list = ground.intern_list(&all.0).map_err(|_| BuildError::Malformed { what: "the ground table is full" })?;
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
    h.id(&instance.0).update(&(reads.len() as u64).to_le_bytes());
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
    /// glue instance when `concrete` needs drop.
    pub fn build(
        shape: &Shape<'_>,
        concrete: PTy,
        args: &[PTy],
        size: u64,
        align: u64,
        drop: Option<Instance>,
        ground: &mut PortableTys<'_>,
        facts: &dyn LayoutFacts,
        scratch: Alloc<'_>,
        alloc: A,
    ) -> Result<Vtable<A>, BuildError> {
        let full = || BuildError::Malformed { what: "the ground table is full" };
        let words = shape.words.len() + HEADER_WORDS as usize;
        let mut bytes = Vec::with_capacity_in(8 * words, alloc);
        bytes.resize(8 * words, 0u8);
        bytes[8..16].copy_from_slice(&size.to_le_bytes());
        bytes[16..24].copy_from_slice(&align.to_le_bytes());
        let mut relocs = Vec::with_capacity_in(words, alloc);
        if let Some(glue) = drop {
            relocs.push((0, VtableTarget::Fn(glue)));
        }
        let mut with_args = with alloc = scratch {
            crate::guarded::guard(blaze_own::cap::Vec::with_capacity(1 + args.len()), scratch)
        };
        with alloc = scratch {
            with_args.0.push(concrete);
            with_args.0.extend_from_slice(args);
        }
        let principal_args = ground.intern_list(&with_args.0).map_err(|_| full())?;
        let shape_view = shape.tys.view();
        let mut picked = crate::guarded::guard(blaze_own::cap::Vec::new(), scratch);
        for (i, w) in shape.words.iter().enumerate() {
            let word_idx = u32::try_from(i).map_err(|_| BuildError::Malformed { what: "a vtable past 2^32 words" })?;
            let offset = 8 * (HEADER_WORDS + word_idx);
            let to = match *w {
                Word::Method { item, args: TraitArgs::Principal, by_value, .. } => {
                    let inst = Instance { item, args: principal_args };
                    if by_value { VtableTarget::ByValueShim(inst) } else { VtableTarget::Fn(inst) }
                }
                Word::Method { item, args: TraitArgs::At(list), by_value, .. } => {
                    let at = shape_view.list(list).map_err(|_| BuildError::Malformed { what: "a vtable word's arguments past its shape's table" })?;
                    picked.0.clear();
                    with alloc = scratch {
                        picked.0.push(concrete);
                    }
                    for &a in at {
                        let g = crate::instance::ground(shape_view, a, &with_args.0, ground, scratch, facts)?;
                        with alloc = scratch {
                            picked.0.push(g);
                        }
                    }
                    let args: List = ground.intern_list(&picked.0).map_err(|_| full())?;
                    let inst = Instance { item, args };
                    if by_value { VtableTarget::ByValueShim(inst) } else { VtableTarget::Fn(inst) }
                }
                Word::Super { trait_, args: TraitArgs::Principal } => {
                    let args: List = ground.intern_list(args).map_err(|_| full())?;
                    VtableTarget::Super(VtableRef { concrete, principal: trait_, args })
                }
                Word::Super { trait_, args: TraitArgs::At(list) } => {
                    let at = shape_view.list(list).map_err(|_| BuildError::Malformed { what: "a supertrait word's arguments past its shape's table" })?;
                    picked.0.clear();
                    for &a in at {
                        let g = crate::instance::ground(shape_view, a, &with_args.0, ground, scratch, facts)?;
                        with alloc = scratch {
                            picked.0.push(g);
                        }
                    }
                    let args: List = ground.intern_list(&picked.0).map_err(|_| full())?;
                    VtableTarget::Super(VtableRef { concrete, principal: trait_, args })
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

#[cfg(test)]
mod tests;
