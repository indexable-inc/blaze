//! A constant's value as a record (consteval.md, "The record"): bytes plus relocations, in a
//! form with no address and no machine in it (rule 25), keyed from text before the work.
//!
//! The data form is blaze-build's (`blaze_build::data`, the one home of it, agreed with the
//! build-support lane): the builder places a record as data without converting it.

use core::alloc::Allocator;

use blaze_build::vtable::{VtableKey, VtableRef};
use blaze_build::{Instance, InstanceKey};
pub use blaze_build::data::{DataAlloc, DataRecord, DataReloc, DataTarget};
use blaze_ids::{ContentId, Hasher};
use blaze_own::Vec;
use blaze_ty::TargetLayout;
use blaze_typeck::{ItemKey, PTy};

/// The key of a value's record: code identity, ground generic arguments and target pointer width,
/// known from text before the evaluation runs (rule 65). Equal keys evaluate to equal bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RecordKey(pub ContentId);

// Version 2 omitted the width, so even a 64-bit reader must miss old records.
const DOMAIN: &str = "blaze-consteval value 3";

impl RecordKey {
    /// The key for the default 64-bit layout used by bootstrap.
    pub fn of(instance: InstanceKey) -> RecordKey {
        Self::for_ptr_bytes(instance, blaze_build::layout::PTR_BYTES)
    }

    /// Use the same width encoding as existing on-disk records.
    pub fn for_target_layout(key: InstanceKey, layout: TargetLayout) -> RecordKey {
        Self::for_ptr_bytes(key, layout.ptr_bytes.bytes_u64())
    }

    /// Bind the layout before lookup. Relocation bounds alone cannot distinguish
    /// two word sizes, even when the record contains a wide pointer.
    pub fn for_ptr_bytes(instance: InstanceKey, ptr_bytes: u64) -> RecordKey {
        let mut h = Hasher::new(DOMAIN);
        h.id(&instance.0);
        h.update(&ptr_bytes.to_le_bytes());
        RecordKey(h.finish())
    }
}

#[cfg(test)]
#[test]
fn record_keys_isolate_pointer_widths_and_legacy_values() {
    let instance = InstanceKey(ContentId([7; 32]));
    let mut legacy = Hasher::new("blaze-consteval value 2");
    legacy.id(&instance.0);
    let old = RecordKey(legacy.finish());
    let narrow = RecordKey::for_ptr_bytes(instance, 4);
    let wide = RecordKey::for_ptr_bytes(instance, 8);
    assert_eq!(RecordKey::of(instance), wide);
    assert_ne!(narrow, wide);
    assert_ne!(old, narrow);
    assert_ne!(old, wide);
}

/// A fn instance a value's words name: the key a `DataTarget::Fn` word holds (a hash with no
/// inverse) and the instance the evaluator made it from: the fn item and its ground arguments,
/// or, for a closure coerced to a fn pointer, its `FnOnce::call_once` at `[closure, (inputs..)]`
/// (the instance blaze-build's `closure_fn_addr` takes for the same coercion). The arguments
/// are a list of the evaluation's ground table, the one the key was made over: a reader copies
/// them into its own table (blaze-ladder front2/consts.rs `Consts::fn_instance`), so a builder
/// that meets the word knows which instance to call without searching the program (the fn
/// is named in the constant's body, never in the function being built).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstFn {
    pub key: InstanceKey,
    pub instance: Instance,
}

/// A vtable a value's words name: the key a `DataTarget::Vtable` word holds (a hash with no
/// inverse) and the table reference (`VtableRef`: concrete type, principal trait and its
/// ground arguments after `Self`) the evaluator made it from. Its types live in the
/// evaluation's ground table, the one the key was made over: a reader copies them into its
/// own table (blaze-ladder front2/consts.rs `Consts::vtable_ref`), so a builder or static
/// entry that meets the word knows which vtable to emit without searching the program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstVtable {
    pub key: VtableKey,
    pub vtable: VtableRef,
    /// The interned Dynamic type proved by the coercion, including its associated
    /// type equalities and auto traits. The emitted table alone loses those facts.
    pub object: PTy,
}

/// What a `TypeId`'s 128 bits stand for, for the `#[rustc_comptime]` reflection intrinsics
/// (`core::mem::type_info`): a ground type (the bits are blaze-build
/// `instance::type_id_hash` of it: a Merkle hash of its tree, content-derived, no table index,
/// so one type has one id in every evaluation and every table), or a field of one, a
/// `FieldRepresentingType` (`type_id_field_representing_type`: the bits are [`frt_hash`] of
/// the base's id and the indices).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeIdTarget {
    Ty(PTy),
    Field { base: PTy, variant: u32, field: u32 },
}

/// A `TypeId` a value's bytes hold and what it stands for: the hash has no inverse, so a
/// record names each id its bytes carry, as it names each fn and vtable word ([`ConstFn`],
/// [`ConstVtable`]). An evaluation that decodes the record learns the ids with it, so a
/// `TypeId` made by ANOTHER evaluation (an associated constant `Q::ASK` holding
/// `TypeId::of::<dyn Trait>()`, read by a `const { .. }` block) is resolved where it is read.
/// Its types are of the evaluation's ground table, as [`ConstFn::instance`]'s are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConstTypeId {
    pub bits: u128,
    pub target: TypeIdTarget,
}

/// The 128 bits of the `FieldRepresentingType` `(base, variant, field)`, `base` the 128 bits of
/// the base type's id (`type_id_field_representing_type`): deterministic, from the base's
/// content-derived id and the two indices only. The one function both evaluators call.
pub fn frt_hash(base: u128, variant: u32, field: u32) -> u128 {
    let mix = |mut z: u64| -> u64 {
        z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = base.to_le_bytes();
    let lo_in = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
    let hi_in = u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]);
    let vf = (u64::from(variant) << 32) | u64::from(field);
    let lo = mix(lo_in ^ vf ^ 0x6672_745f_6c6f_3031);
    let hi = mix(hi_in ^ lo ^ vf.rotate_left(17) ^ 0x6672_745f_6869_3032);
    u128::from(lo) | (u128::from(hi) << 64)
}

/// One constant's record: its value, what the evaluation read, by content (each other value's
/// key and each body's text hash), sorted, each once (rule 25), the fn instances its words
/// name ([`ConstFn`], sorted by key, each once: exactly the keys of the value's
/// `DataTarget::Fn` words, a value read from another record's included), the vtables its
/// words name ([`ConstVtable`], sorted by key, each once: exactly the keys of the value's
/// `DataTarget::Vtable` words), and the `TypeId`s its bytes hold ([`ConstTypeId`], sorted by
/// bits, each once: every id the evaluation made or learned whose 16 little-endian bytes
/// appear in an allocation of the value). The record stands while every read is unchanged
/// (AGENTS.md: "valid by its key, or else by its read list").
pub struct ConstRecord<A: Allocator> {
    pub key: RecordKey,
    pub data: DataRecord<A>,
    /// Allocation-relative initialization bits in data.allocs order, low bit first.
    pub init_masks: Vec<Vec<u64, A>, A>,
    /// Sorted, unique mutable static targets of this record's relocations.
    pub mut_statics: Vec<ItemKey, A>,
    pub reads: Vec<ContentId, A>,
    pub fns: Vec<ConstFn, A>,
    pub vtables: Vec<ConstVtable, A>,
    pub type_ids: Vec<ConstTypeId, A>,
}

impl<A: Allocator> ConstRecord<A> {
    pub fn is_mut_static(&self, item: ItemKey) -> bool {
        self.mut_statics.binary_search(&item).is_ok()
    }

    /// The instance fn word `key` of this record names.
    pub fn fn_named(&self, key: InstanceKey) -> Option<ConstFn> {
        let Ok(at) = self.fns.binary_search_by_key(&key, |f| f.key) else { return None };
        self.fns.get(at).copied()
    }

    /// The vtable word `key` of this record names.
    pub fn vtable_named(&self, key: VtableKey) -> Option<ConstVtable> {
        let Ok(at) = self.vtables.binary_search_by_key(&key, |v| v.key) else { return None };
        self.vtables.get(at).copied()
    }
}

impl<A: Allocator> core::fmt::Debug for ConstRecord<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ConstRecord {{ key: {:?}, allocs: [", self.key)?;
        for a in self.data.allocs.iter() {
            write!(f, "{{ bytes: {:?}, align: {}, mutable: {}, relocs: {:?} }}", a.bytes.as_slice(), a.align, a.mutable, a.relocs.as_slice())?;
        }
        write!(f, "], reads: {} }}", self.reads.len())
    }
}
