//! PL-first persistent cross-turn state table (`ReplStateTable`) and variable bindings.
//!
//! Uses Blaze's hardware-floor branded unmanaged containers (`UnmanagedString<'id>`,
//! `UnmanagedVec<'id, T>`, `BrandedAlloc<'id, A>`, `DropWith`) with **zero stored allocators**.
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

use core::alloc::Allocator;
use core::fmt;
use core::mem;

use blaze_own::{BrandedAlloc, DropWith, UnmanagedString, UnmanagedVec, replace_linear};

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
            (Self::Move, _) | (_, Self::Move) => Self::Move,
            (Self::BorrowMut, _) | (_, Self::BorrowMut) => Self::BorrowMut,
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
pub struct VarBinding<'id> {
    pub name: UnmanagedString<'id>,
    pub ty_text: UnmanagedString<'id>,
    pub layout_hash: [u8; 32],
    pub mutable: bool,
    pub defined_turn: u64,
}

impl<'id> VarBinding<'id> {
    /// Construct a new variable binding descriptor.
    pub const fn new(
        name: UnmanagedString<'id>,
        ty_text: UnmanagedString<'id>,
        layout_hash: [u8; 32],
        mutable: bool,
        defined_turn: u64,
    ) -> Self {
        Self { name, ty_text, layout_hash, mutable, defined_turn }
    }

    /// Clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            name: self.name.clone_in(alloc),
            ty_text: self.ty_text.clone_in(alloc),
            layout_hash: self.layout_hash,
            mutable: self.mutable,
            defined_turn: self.defined_turn,
        }
    }

    /// Consume and free all owned string buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.ty_text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VarBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<VarBinding<'_>> for VarBinding<'_> {
    fn eq(&self, other: &VarBinding<'_>) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.ty_text.as_str() == other.ty_text.as_str()
            && self.layout_hash == other.layout_hash
            && self.mutable == other.mutable
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for VarBinding<'_> {}

impl fmt::Debug for VarBinding<'_> {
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
pub struct StateSlot<'id> {
    pub name: UnmanagedString<'id>,
    pub ty_text: UnmanagedString<'id>,
    pub layout_hash: [u8; 32],
    pub ptr: SlotAddr,
    pub drop_fn: DropFnAddr,
    pub defined_turn: u64,
}

impl<'id> StateSlot<'id> {
    /// Clone into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            name: self.name.clone_in(alloc),
            ty_text: self.ty_text.clone_in(alloc),
            layout_hash: self.layout_hash,
            ptr: self.ptr,
            drop_fn: self.drop_fn,
            defined_turn: self.defined_turn,
        }
    }

    /// Consume and free all owned string buffers in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.ty_text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StateSlot<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<StateSlot<'_>> for StateSlot<'_> {
    fn eq(&self, other: &StateSlot<'_>) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.ty_text.as_str() == other.ty_text.as_str()
            && self.layout_hash == other.layout_hash
            && self.ptr == other.ptr
            && self.drop_fn == other.drop_fn
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for StateSlot<'_> {}

impl fmt::Debug for StateSlot<'_> {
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
pub struct EvictedSlot<'id> {
    pub name: UnmanagedString<'id>,
    pub layout_hash: [u8; 32],
    pub ptr: SlotAddr,
    pub drop_fn: DropFnAddr,
    pub reason: EvictReason,
}

impl<'id> EvictedSlot<'id> {
    /// Consume and free the slot's name buffer in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EvictedSlot<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<EvictedSlot<'_>> for EvictedSlot<'_> {
    fn eq(&self, other: &EvictedSlot<'_>) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.layout_hash == other.layout_hash
            && self.ptr == other.ptr
            && self.drop_fn == other.drop_fn
            && self.reason == other.reason
    }
}

impl Eq for EvictedSlot<'_> {}

impl fmt::Debug for EvictedSlot<'_> {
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
pub enum StateError<'id> {
    /// No live slot exists for `name`.
    MissingSlot { name: UnmanagedString<'id> },
    /// A slot exists for `name`, but its stored `layout_hash` does not match `expected`.
    LayoutMismatch { name: UnmanagedString<'id>, expected: [u8; 32], found: [u8; 32] },
}

impl<'id> StateError<'id> {
    /// Consume and free any owned error string in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::MissingSlot { name } | Self::LayoutMismatch { name, .. } => name.free(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StateError<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Display for StateError<'_> {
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

impl fmt::Debug for StateError<'_> {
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
/// Stores **zero allocators** (`16` bytes on 64-bit targets: one [`UnmanagedVec`]). Every lookup
/// checks `layout_hash` before handing back a slot reference; any redefinition of a user type
/// triggers [`ReplStateTable::evict_stale`] so stale pointers are dropped cleanly and never
/// transmuted under a new layout.
#[blaze::linear]
pub struct ReplStateTable<'id> {
    slots: UnmanagedVec<'id, StateSlot<'id>>,
}

impl<'id> ReplStateTable<'id> {
    /// Create an empty state table with zero allocations.
    pub const fn new() -> Self {
        Self { slots: UnmanagedVec::new() }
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
    pub fn slots(&self) -> &[StateSlot<'id>] {
        self.slots.as_slice()
    }

    /// Look up a slot by variable name without checking its layout hash.
    pub fn get(&self, name: &str) -> Option<&StateSlot<'id>> {
        self.slots.iter().find(|s| s.name.as_str() == name)
    }

    /// Checked lookup verifying `expected_layout_hash` before allowing a shared/mutable borrow.
    pub fn check_slot<A: Allocator>(
        &self,
        name: &str,
        expected_layout_hash: [u8; 32],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<&StateSlot<'id>, StateError<'id>> {
        let Some(slot) = self.get(name) else {
            return Err(StateError::MissingSlot { name: UnmanagedString::from_str_in(alloc, name) });
        };
        if slot.layout_hash != expected_layout_hash {
            return Err(StateError::LayoutMismatch {
                name: UnmanagedString::from_str_in(alloc, name),
                expected: expected_layout_hash,
                found: slot.layout_hash,
            });
        }
        Ok(slot)
    }

    /// Store or replace a slot. If a slot with the same name already exists, it is replaced and
    /// returned as an [`EvictedSlot`] with [`EvictReason::Rebound`].
    pub fn store<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        slot: StateSlot<'id>,
    ) -> Option<EvictedSlot<'id>> {
        if let Some(pos) = self.slots.iter().position(|s| s.name.as_str() == slot.name.as_str()) {
            let old = replace_linear(&mut self.slots[pos], slot);
            old.ty_text.free(alloc);
            Some(EvictedSlot {
                name: old.name,
                layout_hash: old.layout_hash,
                ptr: old.ptr,
                drop_fn: old.drop_fn,
                reason: EvictReason::Rebound,
            })
        } else {
            self.slots.push(alloc, slot);
            None
        }
    }

    /// Move a slot out of the table after verifying `expected_layout_hash`.
    pub fn take<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
        expected_layout_hash: [u8; 32],
    ) -> Result<EvictedSlot<'id>, StateError<'id>> {
        let Some(pos) = self.slots.iter().position(|s| s.name.as_str() == name) else {
            return Err(StateError::MissingSlot { name: UnmanagedString::from_str_in(alloc, name) });
        };
        if self.slots[pos].layout_hash != expected_layout_hash {
            return Err(StateError::LayoutMismatch {
                name: UnmanagedString::from_str_in(alloc, name),
                expected: expected_layout_hash,
                found: self.slots[pos].layout_hash,
            });
        }
        let old = remove_shift_unmanaged(&mut self.slots, pos);
        old.ty_text.free(alloc);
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
    pub fn evict_stale<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        mut expected_hash: impl FnMut(&str) -> [u8; 32],
    ) -> UnmanagedVec<'id, EvictedSlot<'id>> {
        let mut evicted = UnmanagedVec::new();
        let mut i = 0;
        while i < self.slots.len() {
            let expected = expected_hash(self.slots[i].ty_text.as_str());
            if self.slots[i].layout_hash != expected {
                let old = remove_shift_unmanaged(&mut self.slots, i);
                old.ty_text.free(alloc);
                evicted.push(
                    alloc,
                    EvictedSlot {
                        name: old.name,
                        layout_hash: old.layout_hash,
                        ptr: old.ptr,
                        drop_fn: old.drop_fn,
                        reason: EvictReason::StaleType,
                    },
                );
            } else {
                i += 1;
            }
        }
        evicted
    }

    /// Evict every slot on `:reset`, returning them in reverse definition order (LIFO drop order).
    pub fn clear<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedVec<'id, EvictedSlot<'id>> {
        let mut evicted = UnmanagedVec::with_capacity_in(alloc, self.slots.len());
        while let Some(old) = self.slots.pop() {
            old.ty_text.free(alloc);
            evicted.push(
                alloc,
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
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut slots = UnmanagedVec::with_capacity_in(alloc, self.slots.len());
        for slot in self.slots.iter() {
            slots.push(alloc, slot.clone_in(alloc));
        }
        Self { slots }
    }

    /// Consume and free all slots and backing storage in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.slots.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ReplStateTable<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Safe order-preserving removal helper for [`UnmanagedVec`] (until `blaze-own` adds
/// `UnmanagedVecIdx::remove_shift` directly).
pub(crate) fn remove_shift_unmanaged<'id, T>(vec: &mut UnmanagedVec<'id, T>, index: usize) -> T {
    vec.as_mut_slice()[index..].rotate_left(1);
    vec.pop().expect("removal index < len")
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(mem::size_of::<ReplStateTable<'_>>() == 16);
    assert!(mem::size_of::<Option<ReplStateTable<'_>>>() == 16);
};
