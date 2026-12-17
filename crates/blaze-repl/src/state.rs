//! PL-first persistent cross-turn state table (`ReplStateTable`) and variable bindings.
//!
//! Collections use the caller's `Alloc` capability for growth and teardown.
//!
//! Live values survive in RAM across REPL turns with zero re-execution and zero `Serialize`
//! requirement: handles like `CodeDb` or `GpuBuf` live in typed slots owned by the host runtime,
//! keyed by variable name and guarded by a 32-byte BLAKE3 `layout_hash`.
//!
//! Whenever a `struct`, `enum`, or `type` item is redefined and its transitive `layout_hash`
//! changes, [`ReplStateTable::evict_stale`] evicts every live slot whose layout no longer matches
//! and returns [`EvictedSlot`] records carrying the old `(ptr, drop_fn)` so the JIT driver drops
//! them safely with their original destructor before any new-layout code runs.

#![blaze::sans_io]

use core::fmt;
use core::mem;

use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::{Alloc, DropWith, replace_linear};

/// Compact a survivor into a gap without dropping either linear owner.
#[inline]
pub(crate) fn swap_survivor<T>(#[blaze::consumes] items: &mut [T], index: usize, gap: usize) {
    if index < items.len() && gap < items.len() {
        items.swap(index, gap);
    }
}

/// Opaque address of a live heap-pinned variable value inside the JIT runtime.
///
/// Zero denotes a symbolic/unattached slot (e.g., during dry-run staging or sans-IO simulation).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct SlotAddr(pub usize);

impl SlotAddr {
    /// Unattached / symbolic address.
    pub const NONE: Self = Self(0);

    /// Whether this slot carries a live runtime address.
    pub const fn is_live(self) -> bool {
        self.0 != 0
    }
}

/// Opaque address of the type-erased destructor `unsafe extern "C" fn(*mut u8)` for a live slot.
///
/// Zero denotes a trivial (no-drop) or symbolic slot.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct DropFnAddr(pub usize);

impl DropFnAddr {
    /// Trivial / no-op destructor address.
    pub const NONE: Self = Self(0);

    /// Whether this slot has a non-trivial destructor to invoke on eviction.
    pub const fn has_drop(self) -> bool {
        self.0 != 0
    }
}

/// How a single REPL cell accesses an existing persistent variable.
///
/// Ordered as a join-semilattice: `Borrow < BorrowMut < Move`. If a cell both reads and mutates
/// a variable, the merged access is `BorrowMut`; if it reads and later consumes the variable, the
/// merged access is `Move`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VarAccess {
    /// Shared borrow (`&T`): read-only usage; value remains live in `ReplState`.
    Borrow,
    /// Exclusive borrow (`&mut T`): in-place mutation; mutated value remains live in `ReplState`.
    BorrowMut,
    /// Ownership transfer (`T`): moved out of `ReplState` and removed from live bindings on commit.
    Move,
}

impl VarAccess {
    /// Join two access requirements for the same variable within one cell.
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Move, Self::Move | Self::BorrowMut | Self::Borrow)
            | (Self::BorrowMut | Self::Borrow, Self::Move) => Self::Move,
            (Self::BorrowMut, Self::BorrowMut | Self::Borrow)
            | (Self::Borrow, Self::BorrowMut) => Self::BorrowMut,
            (Self::Borrow, Self::Borrow) => Self::Borrow,
        }
    }

    /// Canonical short name for diagnostics and generated comments.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Borrow => "borrow",
            Self::BorrowMut => "borrow_mut",
            Self::Move => "move",
        }
    }
}

/// Persistent variable metadata tracked by [`crate::ReplSession`] (zero stored allocator).
#[blaze::linear]
pub struct VarBinding {
    pub name: CompactString,
    pub ty_text: CompactString,
    pub layout_hash: [u8; 32],
    pub mutable: bool,
    pub defined_turn: u64,
}

impl VarBinding {
    /// Construct a new variable binding descriptor.
    pub const fn new(
        name: CompactString,
        ty_text: CompactString,
        layout_hash: [u8; 32],
        mutable: bool,
        defined_turn: u64,
    ) -> Self {
        Self { name, ty_text, layout_hash, mutable, defined_turn }
    }

    /// Clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            name: CompactString::from_str(self.name.as_str()),
            ty_text: CompactString::from_str(self.ty_text.as_str()),
            layout_hash: self.layout_hash,
            mutable: self.mutable,
            defined_turn: self.defined_turn,
        }
    }

    /// Consume and free all owned string buffers in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.ty_text.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for VarBinding {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for VarBinding {
    fn eq(&self, other: &VarBinding) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.ty_text.as_str() == other.ty_text.as_str()
            && self.layout_hash == other.layout_hash
            && self.mutable == other.mutable
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for VarBinding {}

impl fmt::Debug for VarBinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VarBinding")
            .field("name", &self.name.as_str())
            .field("ty_text", &self.ty_text.as_str())
            .field("layout_hash", &blaze_hex::Hex(&self.layout_hash))
            .field("mutable", &self.mutable)
            .field("defined_turn", &self.defined_turn)
            .finish()
    }
}

/// One live type-erased slot stored in [`ReplStateTable`] (zero stored allocator).
#[blaze::linear]
pub struct StateSlot {
    pub name: CompactString,
    pub ty_text: CompactString,
    pub layout_hash: [u8; 32],
    pub ptr: SlotAddr,
    pub drop_fn: DropFnAddr,
    pub defined_turn: u64,
}

impl StateSlot {
    /// Clone into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            name: CompactString::from_str(self.name.as_str()),
            ty_text: CompactString::from_str(self.ty_text.as_str()),
            layout_hash: self.layout_hash,
            ptr: self.ptr,
            drop_fn: self.drop_fn,
            defined_turn: self.defined_turn,
        }
    }

    /// Consume and free all owned string buffers in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.ty_text.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for StateSlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for StateSlot {
    fn eq(&self, other: &StateSlot) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.ty_text.as_str() == other.ty_text.as_str()
            && self.layout_hash == other.layout_hash
            && self.ptr == other.ptr
            && self.drop_fn == other.drop_fn
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for StateSlot {}

impl fmt::Debug for StateSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StateSlot")
            .field("name", &self.name.as_str())
            .field("ty_text", &self.ty_text.as_str())
            .field("layout_hash", &blaze_hex::Hex(&self.layout_hash))
            .field("ptr", &self.ptr)
            .field("drop_fn", &self.drop_fn)
            .field("defined_turn", &self.defined_turn)
            .finish()
    }
}

/// Why a live slot was evicted from [`ReplStateTable`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EvictReason {
    /// Consumed by a `VarAccess::Move` cell.
    Moved,
    /// Shadowed/rebound by a newer `let <name> = ...;` binding.
    Rebound,
    /// Evicted because a referenced `struct`/`enum`/`type` definition changed its `layout_hash`.
    StaleType,
    /// Evicted because the session was reset (`:reset`).
    SessionReset,
}

/// Record of a slot removed from [`ReplStateTable`], carrying the old `(ptr, drop_fn)` so the
/// host runtime can drop it with its original layout-compatible destructor.
#[blaze::linear]
pub struct EvictedSlot {
    pub name: CompactString,
    pub layout_hash: [u8; 32],
    pub ptr: SlotAddr,
    pub drop_fn: DropFnAddr,
    pub reason: EvictReason,
}

impl EvictedSlot {
    /// Consume and free the slot's name buffer in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for EvictedSlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for EvictedSlot {
    fn eq(&self, other: &EvictedSlot) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.layout_hash == other.layout_hash
            && self.ptr == other.ptr
            && self.drop_fn == other.drop_fn
            && self.reason == other.reason
    }
}

impl Eq for EvictedSlot {}

impl fmt::Debug for EvictedSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EvictedSlot")
            .field("name", &self.name.as_str())
            .field("layout_hash", &blaze_hex::Hex(&self.layout_hash))
            .field("ptr", &self.ptr)
            .field("drop_fn", &self.drop_fn)
            .field("reason", &self.reason)
            .finish()
    }
}

/// Typed refusal returned by [`ReplStateTable`] lookup/take operations (zero stored allocator).
#[blaze::linear]
pub enum StateError {
    /// No live slot exists for `name`.
    MissingSlot { name: CompactString },
    /// A slot exists for `name`, but its stored `layout_hash` does not match `expected`.
    LayoutMismatch { name: CompactString, expected: [u8; 32], found: [u8; 32] },
}

impl StateError {
    /// Consume and free any owned error string in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::MissingSlot { name } | Self::LayoutMismatch { name, .. } => name.free(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for StateError {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl fmt::Display for StateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSlot { name } => write!(f, "REPL state slot `{}` not found", name.as_str()),
            Self::LayoutMismatch { name, expected, found } => write!(
                f,
                "REPL state slot `{}` layout mismatch: expected {}, found {}",
                name.as_str(),
                blaze_hex::Hex(expected),
                blaze_hex::Hex(found),
            ),
        }
    }
}

impl fmt::Debug for StateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingSlot { name } => {
                f.debug_struct("MissingSlot").field("name", &name.as_str()).finish()
            }
            Self::LayoutMismatch { name, expected, found } => f
                .debug_struct("LayoutMismatch")
                .field("name", &name.as_str())
                .field("expected", &blaze_hex::Hex(expected))
                .field("found", &blaze_hex::Hex(found))
                .finish(),
        }
    }
}

/// Sans-IO protocol table mirroring the live type-erased slots held across turns.
///
/// Stores **zero allocators** (`16` bytes on 64-bit targets: one [`CompactVec`]). Every lookup
/// checks `layout_hash` before handing back a slot reference; any redefinition of a user type
/// triggers [`ReplStateTable::evict_stale`] so stale pointers are dropped cleanly and never
/// transmuted under a new layout.
#[blaze::linear]
pub struct ReplStateTable {
    slots: CompactVec<StateSlot>,
}

impl ReplStateTable {
    /// Create an empty state table with zero allocations.
    pub const fn new() -> Self {
        Self { slots: CompactVec::new() }
    }

    /// Number of live variable slots.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Whether no live slots are currently held.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Borrow all live slots in definition/insertion order.
    pub fn slots(&self) -> &[StateSlot] {
        self.slots.as_slice()
    }

    /// Look up a slot by variable name without checking its layout hash.
    pub fn get(&self, name: &str) -> Option<&StateSlot> {
        self.slots.iter().find(|s| s.name.as_str() == name)
    }

    /// Checked lookup verifying `expected_layout_hash` before allowing a shared/mutable borrow.
    pub fn check_slot(
        &self,
        name: &str,
        expected_layout_hash: [u8; 32],
    ) -> Result<&StateSlot, StateError> using alloc: Alloc<'_> {
        let Some(slot) = self.get(name) else {
            return Err(StateError::MissingSlot { name: CompactString::from_str(name) });
        };
        if slot.layout_hash != expected_layout_hash {
            return Err(StateError::LayoutMismatch {
                name: CompactString::from_str(name),
                expected: expected_layout_hash,
                found: slot.layout_hash,
            });
        }
        Ok(slot)
    }

    /// Store or replace a slot. If a slot with the same name already exists, it is replaced and
    /// returned as an [`EvictedSlot`] with [`EvictReason::Rebound`].
    pub fn store(
        &mut self,
        slot: StateSlot,
    ) -> Option<EvictedSlot> using alloc: Alloc<'_> {
        if let Some(pos) = self.slots.iter().position(|s| s.name.as_str() == slot.name.as_str()) {
            // Rebinding creates the newest definition, dropped first on reset.
            let old = self.slots.remove_shift(pos);
            self.slots.push(slot);
            old.ty_text.free();
            Some(EvictedSlot {
                name: old.name,
                layout_hash: old.layout_hash,
                ptr: old.ptr,
                drop_fn: old.drop_fn,
                reason: EvictReason::Rebound,
            })
        } else {
            self.slots.push(slot);
            None
        }
    }

    /// Move a slot out of the table after verifying `expected_layout_hash`.
    pub fn take(
        &mut self,
        name: &str,
        expected_layout_hash: [u8; 32],
    ) -> Result<EvictedSlot, StateError> using alloc: Alloc<'_> {
        let Some((pos, slot)) = self.slots.iter().enumerate().find(|(_, s)| s.name.as_str() == name) else {
            return Err(StateError::MissingSlot { name: CompactString::from_str(name) });
        };
        if slot.layout_hash != expected_layout_hash {
            return Err(StateError::LayoutMismatch {
                name: CompactString::from_str(name),
                expected: expected_layout_hash,
                found: slot.layout_hash,
            });
        }
        let old = self.slots.remove_shift(pos);
        old.ty_text.free();
        Ok(EvictedSlot {
            name: old.name,
            layout_hash: old.layout_hash,
            ptr: old.ptr,
            drop_fn: old.drop_fn,
            reason: EvictReason::Moved,
        })
    }

    /// Evict every live slot whose `layout_hash` disagrees with the newly computed expected hash
    /// supplied by `expected_hash(&slot.ty_text)`.
    ///
    /// Returns evicted slots in removal order with [`EvictReason::StaleType`].
    pub fn evict_stale(
        &mut self,
        mut expected_hash: impl FnMut(&str) -> [u8; 32],
    ) -> CompactVec<EvictedSlot> using alloc: Alloc<'_> {
        let mut evicted = CompactVec::new();
        self.evict_matching(EvictReason::StaleType, &mut evicted, |slot| {
            slot.layout_hash != expected_hash(slot.ty_text.as_str())
        });
        evicted
    }

    /// Compact survivors in place and transfer names in definition order. Repeated
    /// shift-removals would move each survivor once per preceding eviction.
    pub(crate) fn evict_matching(
        &mut self,
        reason: EvictReason,
        evicted: &mut CompactVec<EvictedSlot>,
        mut evict: impl FnMut(&StateSlot) -> bool,
    ) using alloc: Alloc<'_> {
        let mut kept = 0;
        let mut i = 0;
        while let Some(slot) = self.slots.as_mut_slice().get_mut(i) {
            if evict(slot) {
                evicted.push(EvictedSlot {
                    name: replace_linear(&mut slot.name, CompactString::new()),
                    layout_hash: slot.layout_hash,
                    ptr: slot.ptr,
                    drop_fn: slot.drop_fn,
                    reason,
                });
            } else {
                if i != kept {
                    swap_survivor(self.slots.as_mut_slice(), i, kept);
                }
                kept += 1;
            }
            i += 1;
        }
        while self.slots.len() > kept {
            if let Some(slot) = self.slots.pop() {
                slot.free();
            }
        }
    }

    /// Evict every slot on `:reset`, returning them in reverse definition order (LIFO drop order).
    pub fn clear(&mut self) -> CompactVec<EvictedSlot> using alloc: Alloc<'_> {
        let mut evicted = CompactVec::with_capacity(self.slots.len().min(crate::MAX_PREALLOC));
        while let Some(old) = self.slots.pop() {
            old.ty_text.free();
            evicted.push(
                EvictedSlot {
                    name: old.name,
                    layout_hash: old.layout_hash,
                    ptr: old.ptr,
                    drop_fn: old.drop_fn,
                    reason: EvictReason::SessionReset,
                },
            );
        }
        evicted
    }

    /// Clone the entire table into `alloc`.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut slots = CompactVec::with_capacity(self.slots.len().min(crate::MAX_PREALLOC));
        for slot in self.slots.iter() {
            slots.push(slot.clone_in());
        }
        Self { slots }
    }

    /// Consume and free all slots and backing storage in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.slots.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for ReplStateTable {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(mem::size_of::<ReplStateTable>() == 16);
    assert!(mem::size_of::<Option<ReplStateTable>>() == 16);
};
