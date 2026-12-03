//! Each `macro_rules!` and `macro` definition lexed and compiled (blaze-expand's `prepare`) once
//! per build, not at each call: [`Prepares`] holds each by the key of the item that defines it,
//! found before any work. The one home for item-position expansions (resolve.rs) and for the
//! calls in function bodies (blaze-lower's `scoped`).

use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_core::lock::ReadLock;
use blaze_expand::{Call, ExpandCx, ExpandError, Expanded, MacroDefinition, Prepared, expand, expand_prepared, prepare};
use blaze_file_items::nested::TextualEffect;
use blaze_hash::HashMap;
use blaze_id::ItemKey;
use blaze_own::{AVec, Alloc, Bump};

/// Number of 128-byte cache-line-padded shards for [`Prepares`]'s concurrent lookup tables
/// (power of two so shard selection is a single bitmask with zero false sharing across 18–128
/// cores; Rules 12, 86).
const PREPARES_SHARDS: usize = 64;

#[repr(align(128))]
struct CachePadded<T>(T);

impl<T> CachePadded<T> {
    const fn new(value: T) -> Self {
        Self(value)
    }
}

#[inline]
fn shard_of_item_key(key: ItemKey) -> usize {
    // Bytes 0..8 are crate prefix; bytes 8..32 are item hash.
    (usize::from(key.0.0[8]) ^ (usize::from(key.0.0[9]) << 1) ^ (usize::from(key.0.0[10]) << 2))
        & (PREPARES_SHARDS - 1)
}

struct PreparesShard<'d, V> {
    map: ReadLock<HashMap<ItemKey, V, Alloc<'d>>>,
    count: AtomicUsize,
}

/// 64-way cache-line-padded `ReadLock`-sharded lookup cache keyed by [`ItemKey`].
struct ShardedPreparesMap<'d, V> {
    shards: AVec<'d, CachePadded<PreparesShard<'d, V>>>,
}

impl<'d, V: Copy> ShardedPreparesMap<'d, V> {
    fn new_in(lock_name: &'static str, alloc: Alloc<'d>) -> Self {
        let mut shards = AVec::with_capacity_in(PREPARES_SHARDS, alloc);
        for _ in 0..PREPARES_SHARDS {
            shards.push(CachePadded::new(PreparesShard {
                map: ReadLock::new(lock_name, HashMap::new_in(alloc)),
                count: AtomicUsize::new(0),
            }));
        }
        Self { shards }
    }

    #[inline]
    fn get(&self, item: ItemKey) -> Option<V> {
        let shard = &self.shards.get(shard_of_item_key(item))?.0;
        shard.map.read().get(&item).copied()
    }

    fn get_or_insert(&self, item: ItemKey, value: V) -> V {
        let Some(padded) = self.shards.get(shard_of_item_key(item)) else {
            return value;
        };
        let shard = &padded.0;
        let mut guard = shard.map.write();
        if let Some(&existing) = guard.get(&item) {
            return existing;
        }
        guard.insert(item, value);
        shard.count.fetch_add(1, Ordering::Relaxed);
        value
    }

    fn len(&self) -> usize {
        self.shards.iter().map(|s| s.0.count.load(Ordering::Relaxed)).sum()
    }
}

/// Cached static textual-transparency classification for one macro definition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CachedTextualEffect {
    pub effect: TextualEffect,
    /// `true` when the definition makes an unqualified `<self>!` self-call at item position
    /// (sound to skip only when invoked by its exact unaliased single-segment name, or under
    /// `#[macro_export(local_inner_macros)]`).
    pub bare_self_call: bool,
}

/// Each declarative definition a call named, prepared once, by the key of its defining item:
/// its definition does not depend on the call's shape or site, so the key covers every input
/// of the value (rule 21). Bounded by the distinct macros called. The definitions and programs
/// live in `alloc` for `'d` (a build's or a crate's frame). Shared by threads: the lock is held
/// for a lookup or an insert, never across a prepare; two threads preparing one definition at
/// once build equal values and the first kept is the one every call uses.
pub struct Prepares<'d> {
    alloc: Bump<'d>,
    by_item: ShardedPreparesMap<'d, Kept<'d>>,
    /// Per definition, by the same key: whether its text may write an item
    /// ([`Prepares::may_declare`]). A property of the definition alone (rule 65).
    declares: ShardedPreparesMap<'d, bool>,
    /// Per definition, by the same key: conservative static classification of whether expanding
    /// the definition can add textual-scope entries ([`Prepares::textual_effect`]).
    textual_effects: ShardedPreparesMap<'d, CachedTextualEffect>,
}

/// One definition as an expansion takes it: compiled once, as written (a builtin or a proc
/// macro, which has nothing to compile; [`Prepares`] never keeps one), or failed to compile.
#[derive(Clone, Copy)]
pub enum Kept<'d> {
    Prepared(&'d Prepared<'d>),
    Written(&'d MacroDefinition<'d>),
    /// Its rules do not compile: the error [`prepare`] gave, kept once by the definition's key.
    /// Every call of it answers this error (what an unprepared [`expand`] gives first), never a
    /// compile tried again at each call.
    Failed { def: &'d MacroDefinition<'d>, error: ExpandError },
}

impl<'d> Kept<'d> {
    /// The definition, compiled or not.
    pub fn def(self) -> &'d MacroDefinition<'d> {
        match self {
            Kept::Prepared(prepared) => prepared.def(),
            Kept::Written(def) | Kept::Failed { def, .. } => def,
        }
    }

    /// `call` of this definition expanded: [`expand_prepared`] when it is compiled, [`expand`]
    /// of one as written, and the kept compile error of one that failed.
    pub fn expand<'a>(self, call: &Call<'_>, cx: &impl ExpandCx, alloc: Alloc<'a>) -> Result<Expanded<'a>, ExpandError> {
        match self {
            Kept::Prepared(prepared) => expand_prepared(prepared, call, cx, alloc),
            Kept::Written(def) => expand(def, call, cx, alloc),
            Kept::Failed { error, .. } => Err(error),
        }
    }
}

impl<'d> Prepares<'d> {
    /// An empty set, itself kept in `alloc` beside what it holds (it lives as long as they do,
    /// and every user borrows it for that long).
    pub fn new_in(alloc: Bump<'d>) -> &'d Prepares<'d> {
        let a = alloc.alloc();
        alloc.alloc_val(Prepares {
            alloc,
            by_item: ShardedPreparesMap::new_in("names.prepares.by_item", a),
            declares: ShardedPreparesMap::new_in("names.prepares.declares", a),
            textual_effects: ShardedPreparesMap::new_in("names.prepares.textual_effects", a),
        })
    }

    /// Conservative static classification of whether expanding macro definition `item` (with
    /// name `name`, `local_inner` flag, and `body`) can emit a textual-scope entry
    /// (`macro_rules!`, `#[macro_use] mod`, or non-transparent item-position macro call).
    /// Cached once per definition `ItemKey` across crates (rule 21).
    pub fn textual_effect(&self, item: ItemKey, name: &str, local_inner: bool, body: crate::task::MacroBody<'_>) -> CachedTextualEffect {
        if let Some(known) = self.textual_effects.get(item) {
            return known;
        }
        let answer = match body {
            crate::task::MacroBody::Rules(rules) => {
                let (effect, bare_self_call) = blaze_file_items::nested::textual_effect_rules_for(name, rules, local_inner);
                CachedTextualEffect { effect, bare_self_call }
            }
            crate::task::MacroBody::Macro2 { params, body } => {
                let (effect, bare_self_call) = blaze_file_items::nested::textual_effect_macro2_for(name, params, body);
                CachedTextualEffect { effect, bare_self_call }
            }
            crate::task::MacroBody::BuiltinFn(builtin) => {
                let effect = if blaze_file_items::nested::is_non_textual_builtin(builtin) {
                    TextualEffect::Never
                } else {
                    TextualEffect::Always
                };
                CachedTextualEffect { effect, bare_self_call: false }
            }
            crate::task::MacroBody::BuiltinDerive { .. } => CachedTextualEffect {
                effect: TextualEffect::Never,
                bare_self_call: false,
            },
            crate::task::MacroBody::BuiltinOther(_) | crate::task::MacroBody::Proc { .. } => CachedTextualEffect {
                effect: TextualEffect::Always,
                bare_self_call: false,
            },
        };
        self.textual_effects.get_or_insert(item, answer)
    }

    /// Whether the definition kept under `item`, whose text `text` is (a `macro_rules!`'s
    /// rules, or a `macro`'s parameters and body), may write an item
    /// ([`blaze_file_items::nested::may_declare`]): read once per definition per build, by its
    /// defining item's key, which covers the text (the key is the item's). The lock is held for
    /// the lookup and the insert, not across the read; two threads reading one definition at
    /// once find equal answers.
    pub fn may_declare(&self, item: ItemKey, text: &[&str]) -> bool {
        if let Some(known) = self.declares.get(item) {
            return known;
        }
        let answer = text.iter().any(|t| blaze_file_items::nested::may_declare(t));
        self.declares.get_or_insert(item, answer)
    }

    /// The allocator the definitions are kept in.
    pub fn alloc(&self) -> Alloc<'d> {
        self.alloc.alloc()
    }

    /// The bump arena the definitions are kept in.
    pub fn bump(&self) -> Bump<'d> {
        self.alloc
    }

    /// How many distinct definitions were prepared.
    pub fn len(&self) -> usize {
        self.by_item.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The definition kept under `item`, if one is.
    pub fn get(&self, item: ItemKey) -> Option<Kept<'d>> {
        self.by_item.get(item)
    }

    /// `def` prepared and kept under `item` (a compile error kept as [`Kept::Failed`]); the one
    /// kept first when another thread kept it meanwhile.
    pub fn keep(&self, item: ItemKey, def: MacroDefinition<'d>) -> Kept<'d> {
        let def: &'d MacroDefinition<'d> = self.alloc.alloc_val(def);
        let kept = match prepare(def) {
            Ok(prepared) => Kept::Prepared(self.alloc.alloc_val(prepared)),
            Err(error) => Kept::Failed { def, error },
        };
        self.by_item.get_or_insert(item, kept)
    }
}

#[cfg(test)]
mod tests {
    use core::alloc::{AllocError, Allocator, Layout};
    use core::ptr::NonNull;

    use blaze_id::ContentId;
    use blaze_mem::{LiveAtDrop, Root, RootOpts, Tag};
    use blaze_own::{BumpAlloc, Headed, Header};

    use super::*;

    #[repr(C)]
    struct SyncTestBump {
        header: Header,
        root: Root,
    }

    impl SyncTestBump {
        fn new() -> Self {
            let root = Root::new(RootOpts {
                reserve: 16 << 20,
                tag: Tag::Nameres,
                live_at_drop: LiveAtDrop::Freed,
            })
            .expect("test root");
            Self { header: Header::of::<Self>(), root }
        }
    }

    // SAFETY: delegates directly to thread-safe `blaze_mem::Root`.
    unsafe impl Allocator for SyncTestBump {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.root.allocate(layout)
        }
        fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.root.allocate_zeroed(layout)
        }
        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: forwarding caller's deallocate contract to `Root`.
            unsafe { self.root.deallocate(ptr, layout) };
        }
    }

    // SAFETY: `#[repr(C)]` with `Header::of::<Self>()` at offset 0.
    unsafe impl Headed for SyncTestBump {}

    // SAFETY: `Root` configured with `LiveAtDrop::Freed` retains bump storage until drop.
    unsafe impl BumpAlloc for SyncTestBump {}

    struct SyncPrepares<'a>(&'a Prepares<'a>);
    // SAFETY: `Prepares` is backed by thread-safe `SyncTestBump` (`Root`) and all internal tables
    // are guarded by `ReadLock`.
    unsafe impl Sync for SyncPrepares<'_> {}

    #[test]
    fn sharded_prepares_caches_consistently_across_threads() {
        let backing = SyncTestBump::new();
        let prepares = SyncPrepares(Prepares::new_in(Bump::of(&backing)));
        let keys: [ItemKey; 128] = core::array::from_fn(|i| {
            ItemKey(ContentId::of("sharded-prepares-test", &(i as u64).to_le_bytes()))
        });
        let par = crate::resolve::parallel_determinism_tests::ThreadPar::new(8);
        let mut ran = AVec::new_in(Bump::of(&backing).alloc());
        crate::task::Par::map(
            &par,
            8,
            |_| {
                for (idx, &key) in keys.iter().enumerate() {
                    let declares_struct = idx % 2 == 0;
                    let body = if declares_struct {
                        "() => { pub struct S; };"
                    } else {
                        "($x:expr) => { $x + 1 };"
                    };
                    assert_eq!(prepares.0.may_declare(key, &[body]), declares_struct);
                    let eff = prepares.0.textual_effect(
                        key,
                        "m",
                        false,
                        crate::task::MacroBody::Rules(body),
                    );
                    let expected_eff = if declares_struct {
                        TextualEffect::Never
                    } else {
                        TextualEffect::IfInputMay
                    };
                    assert_eq!(eff.effect, expected_eff);
                }
            },
            &mut ran,
        );
        assert_eq!(ran.len(), 8);
        assert_eq!(prepares.0.len(), 0);
        assert!(prepares.0.is_empty());
    }
}
