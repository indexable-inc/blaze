//! The opaque key is a hash, so recovering an unfiled owner by trying every
//! function for *each* opaque is quadratic. Keep one reverse index per crate.
//! Free items take precedence and need no member enumeration on a hit.

use core::alloc::Allocator;
use std::sync::{Arc, OnceLock};

use blaze_hash::HashMap;
use blaze_id::ItemKey as LibKey;
use blaze_own::{Alloc, SharedAlloc};
use crate::guarded::SharedVec;
use blaze_typeck::ItemKey;

use super::{LazyProgram, LazyRefusal, PositionSource};
use crate::front2::keys::{MemberKind, checker_of, opaque_key};
use crate::front2::rpitit::default_key;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Owner {
    Free(LibKey),
    Alias(LibKey),
    Member(ItemKey),
    Twin(ItemKey),
}

struct Reverse<A: Allocator + Copy> {
    rows: SharedVec<Owner, A>,
    // The high 64 bits selected this crate. Both opaque_key and default_key
    // preserve that prefix, so all remaining identity bits fit in one word.
    by_key: HashMap<u64, usize, A>,
}

fn low_word(key: ItemKey) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = key.0.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

impl<A: Allocator + Copy> Reverse<A> {
    fn new_in(rows: SharedVec<Owner, A>, alloc: A) -> Self {
        // Four ordinals per owner, including a separate row for each twin. The
        // allocated rows already occupy at least four bytes per Owner (ItemKey
        // alone is 128 bits), so this count fits in the slice's byte length.
        let capacity = rows.len() * 4;
        let mut index = Self { by_key: HashMap::with_capacity_in(capacity, alloc), rows };
        for (at, &owner) in index.rows.iter().enumerate() {
            let key = match owner {
                Owner::Free(lib) | Owner::Alias(lib) => checker_of(lib),
                Owner::Member(key) => key,
                Owner::Twin(_) => continue,
            };
            for ordinal in 0..4 {
                let source = opaque_key(key, ordinal);
                index.by_key.entry(low_word(source)).or_insert(at);
                if let Owner::Member(_) = owner {
                    index.by_key.entry(low_word(default_key(source))).or_insert(at + 1);
                }
            }
        }
        index
    }

    fn members(alloc: A, list: impl FnOnce(&mut dyn FnMut(ItemKey))) -> Self {
        let mut keys = SharedVec::new_in(alloc);
        list(&mut |key| keys.push_in(key));
        // Collisions use the first owner, independently of the member map's order.
        keys.sort_unstable();
        let mut rows = SharedVec::new_in(alloc);
        for key in keys.into_items() {
            rows.push_in(Owner::Member(key));
            rows.push_in(Owner::Twin(key));
        }
        Self::new_in(rows, alloc)
    }

    fn get(&self, opaque: ItemKey) -> Option<Owner> {
        let at = *self.by_key.get(&(low_word(opaque)))?;
        self.rows.get(at).copied()
    }
}

pub(super) struct Catalog<A: Allocator + Copy> {
    free: OnceLock<Reverse<A>>,
    members: OnceLock<Reverse<A>>,
}

impl<A: Allocator + Copy> Catalog<A> {
    pub(super) fn new() -> Self {
        Self { free: OnceLock::new(), members: OnceLock::new() }
    }

    fn lookup<'n, S: PositionSource<'n>>(
        &self, program: &LazyProgram<'n, S>, krate: usize, opaque: ItemKey, alloc: A,
    ) -> Result<Option<Owner>, LazyRefusal> {
        // Enumeration can fail or call into a source. Hold no initialization
        // lock across those calls and publish only complete, successful reads.
        let free = if let Some(free) = self.free.get() {
            free
        } else {
            let mut rows = SharedVec::new_in(alloc);
            let complete = program.front.names.each_item_kind(krate, &mut |lib, kind, _ctor| {
                if kind == blaze_surface::ItemKind::Function {
                    rows.push_in(Owner::Free(lib));
                } else if kind == blaze_surface::ItemKind::TypeAlias {
                    rows.push_in(Owner::Alias(lib));
                }
            });
            if !complete || program.names_failed() {
                return Err(LazyRefusal::Unanswered {
                    question: "each_item_kind",
                    item: format!("crate {krate} (opaque owner of {:032x})", opaque.0).into_boxed_str(),
                });
            }
            // Only the winner hashes the four ordinals of every item.
            self.free.get_or_init(|| Reverse::new_in(rows, alloc))
        };
        if let Some(hit) = free.get(opaque) {
            return Ok(Some(hit));
        }
        if let Some(members) = self.members.get() {
            return Ok(members.get(opaque));
        }
        // Resolve the fallible source outside the cell. A refusal never
        // publishes an incomplete member table for a sibling worker.
        let members = if let Some(ix) = program.shared_crate_member_index(krate)? {
            self.members.get_or_init(|| Reverse::members(alloc, |add| ix.each_member_fn(add)))
        } else {
            program.member_index(krate)?;
            let rows = program.member_rows.borrow();
            let ix = rows.get(&krate).ok_or_else(|| LazyRefusal::Unanswered {
                question: "member_index",
                item: format!("crate {krate} (opaque owner of {:032x})", opaque.0).into_boxed_str(),
            })?;
            self.members.get_or_init(|| Reverse::members(alloc, |add| {
                for (&key, row) in ix.rows.iter() {
                    if row.as_ref().is_some_and(|r| r.kind == MemberKind::Fn) {
                        add(key);
                    }
                }
            }))
        };
        Ok(members.get(opaque))
    }
}

pub(super) type SharedCatalog = Arc<Catalog<SharedAlloc<'static>>, SharedAlloc<'static>>;

enum Index<'n> {
    Local(Catalog<Alloc<'n>>),
    Shared(SharedCatalog),
}

pub(super) struct Owners<'n> {
    crates: HashMap<usize, Index<'n>, Alloc<'n>>,
    seen: HashMap<ItemKey, (), Alloc<'n>>,
    twins: HashMap<ItemKey, ItemKey, Alloc<'n>>,
}

impl<'n> Owners<'n> {
    pub(super) fn new_in(alloc: Alloc<'n>) -> Self {
        Self { crates: HashMap::new_in(alloc), seen: HashMap::new_in(alloc), twins: HashMap::new_in(alloc) }
    }

    pub(super) fn loaded_twin(&mut self, store: &super::Store<'_>, opaque: ItemKey) -> Option<ItemKey> {
        // The store can contain a twin source beyond the cold search ordinals.
        // Keys only accumulate. Hash each source once, even across head fills.
        if self.seen.len() != store.opaques.len() {
            for &source in store.opaques.keys() {
                if self.seen.insert(source, ()).is_none() {
                    let winner = self.twins.entry(default_key(source)).or_insert(source);
                    *winner = (*winner).min(source);
                }
            }
        }
        let source = self.twins.get(&opaque)?;
        store.opaques.get(source).map(|&(owner, _)| owner)
    }
}

impl<'n, S: PositionSource<'n>> LazyProgram<'n, S> {
    pub(super) fn opaque_owner(&mut self, opaque: ItemKey) -> Result<Option<Owner>, LazyRefusal> {
        let names = self.front.names;
        let Some(krate) = super::locate::key_crate(names, opaque) else { return Ok(None) };
        if !self.opaque_owners.crates.contains_key(&krate) {
            let index = match (self.shared(), names.crate_key(krate)) {
                (Some(shared), Some(key)) => Index::Shared(shared.opaque_catalog(key)),
                (None, _) | (Some(_), None) => Index::Local(Catalog::new()),
            };
            self.opaque_owners.crates.insert(krate, index);
        }
        let catalog = self.opaque_owners.crates.get(&krate).ok_or_else(|| LazyRefusal::Unanswered {
            question: "opaque_owner",
            item: format!("crate {krate} (opaque catalog for {:032x})", opaque.0).into_boxed_str(),
        })?;
        match catalog {
            Index::Local(index) => index.lookup(self, krate, opaque, self.alloc),
            Index::Shared(index) => index.lookup(self, krate, opaque, *Arc::allocator(index)),
        }
    }
}

#[test]
fn same_crate_opaque_queries_share_one_reverse_index() {
    use blaze_id::CrateItemKey;
    use blaze_ids::ContentId;

    let alloc = blaze_own::testing::heap().shared();
    let shared = super::SharedLazyFront::new_in(alloc);
    let krate = CrateItemKey(ContentId([0x42; 32]));
    let first = shared.opaque_catalog(krate);
    let second = shared.opaque_catalog(krate);
    let prefix = u128::from(u64::from_be_bytes([0x42; 8])) << 64;
    let members = [ItemKey(prefix | 23), ItemKey(prefix | 47)];
    let function = LibKey(ContentId([0x42; 32]));
    let mut alias = function;
    alias.0.0[15] = 3;
    let mut rows = SharedVec::new_in(alloc);
    rows.push_in(Owner::Free(function));
    rows.push_in(Owner::Alias(alias));
    let free = first.free.get_or_init(|| Reverse::new_in(rows, alloc));
    let reused = second.free.get_or_init(|| panic!("rebuilt the free item index"));
    assert!(core::ptr::eq(free, reused));
    for ordinal in 0..4 {
        assert_eq!(free.get(opaque_key(checker_of(function), ordinal)), Some(Owner::Free(function)));
        assert_eq!(free.get(opaque_key(checker_of(alias), ordinal)), Some(Owner::Alias(alias)));
    }
    assert!(first.members.get().is_none());
    let build = || Reverse::members(alloc, |add| {
        for member in members {
            add(member);
        }
    });
    let cold = first.members.get_or_init(build);
    let hot = second.members.get_or_init(|| panic!("rescanned the same crate"));
    assert!(core::ptr::eq(cold, hot));
    for member in members {
        for ordinal in 0..4 {
            let source = opaque_key(member, ordinal);
            assert_eq!(hot.get(source), Some(Owner::Member(member)));
            assert_eq!(hot.get(default_key(source)), Some(Owner::Twin(member)));
        }
    }
    assert_eq!(hot.get(ItemKey(prefix)), None);
}
