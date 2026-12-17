//! Each `macro_rules!` and `macro` definition lexed and compiled (blaze-expand's `prepare`) once
//! per build, not at each call: [`Prepares`] holds each by the key of the item that defines it,
//! found before any work. The one home for item-position expansions (resolve.rs) and for the
//! calls in function bodies (blaze-ladder's `ScopedBy`).

use crate::shards::ShardedReadMap;
use blaze_expand::{Call, ExpandCx, ExpandError, Expanded, MacroDefinition, Prepared, expand, expand_prepared, prepare};
use blaze_zir::nested::TextualEffect;
use blaze_id::ItemKey;
use blaze_own::{Alloc, Bump};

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
    by_item: ShardedReadMap<'d, ItemKey, Kept<'d>>,
    /// Per definition, by the same key: whether its text may write an item
    /// ([`Prepares::may_declare`]). A property of the definition alone (rule 65).
    declares: ShardedReadMap<'d, ItemKey, bool>,
    /// Per definition, by the same key: conservative static classification of whether expanding
    /// the definition can add textual-scope entries ([`Prepares::textual_effect`]).
    textual_effects: ShardedReadMap<'d, ItemKey, CachedTextualEffect>,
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
        Self::new_unique_in(alloc)
    }

    /// Preserve the arena's exclusive access until the owner publishes the cache.
    pub(crate) fn new_unique_in(alloc: Bump<'d>) -> &'d mut Prepares<'d> {
        let a = alloc.alloc();
        alloc.alloc_val(Prepares {
            alloc,
            by_item: ShardedReadMap::new_in("names.prepares.by_item", a),
            declares: ShardedReadMap::new_in("names.prepares.declares", a),
            textual_effects: ShardedReadMap::new_in("names.prepares.textual_effects", a),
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
                let (effect, bare_self_call) = blaze_zir::nested::textual_effect_rules_for(name, rules, local_inner);
                CachedTextualEffect { effect, bare_self_call }
            }
            crate::task::MacroBody::Macro2 { params, body } => {
                let (effect, bare_self_call) = blaze_zir::nested::textual_effect_macro2_for(name, params, body);
                CachedTextualEffect { effect, bare_self_call }
            }
            crate::task::MacroBody::BuiltinFn(builtin) => {
                let effect = if blaze_zir::nested::is_non_textual_builtin(builtin) {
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
    /// ([`blaze_zir::nested::may_declare`]): read once per definition per build, by its
    /// defining item's key, which covers the text (the key is the item's). The lock is held for
    /// the lookup and the insert, not across the read; two threads reading one definition at
    /// once find equal answers.
    pub fn may_declare(&self, item: ItemKey, text: &[&str]) -> bool {
        if let Some(known) = self.declares.get(item) {
            return known;
        }
        let answer = text.iter().any(|t| blaze_zir::nested::may_declare(t));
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

#[cfg(all(test, feature = "parallel"))]
mod tests {
    use blaze_id::ContentId;

    use super::*;
    use crate::tests::SyncFrame;

    struct SyncPrepares<'a>(&'a Prepares<'a>);
    // SAFETY: only the test below constructs this wrapper, with a mutex-backed
    // SyncFrame outliving the scoped workers. They access only the two locked
    // classification maps, whose results are copied values without arena handles.
    unsafe impl Sync for SyncPrepares<'_> {}

    #[test]
    fn sharded_prepares_caches_consistently_across_threads() {
        let backing = SyncFrame::new();
        let prepares = SyncPrepares(Prepares::new_in(backing.bump()));
        let keys: [ItemKey; 128] = core::array::from_fn(|i| {
            ItemKey(ContentId::of("sharded-prepares-test", &(i as u64).to_le_bytes()))
        });
        let check = |shared: &SyncPrepares<'_>| {
            for (idx, &key) in keys.iter().enumerate() {
                let declares_struct = idx % 2 == 0;
                let (body, expected) = if declares_struct {
                    ("() => { pub struct S; };", TextualEffect::Never)
                } else {
                    ("($x:expr) => { $x + 1 };", TextualEffect::IfInputMay)
                };
                assert_eq!(shared.0.may_declare(key, &[body]), declares_struct);
                let eff = shared.0.textual_effect(key, "m", false, crate::task::MacroBody::Rules(body));
                assert_eq!(eff.effect, expected);
            }
        };
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| check(&prepares));
            }
        });
        assert_eq!(prepares.0.declares.len(), keys.len());
        assert_eq!(prepares.0.textual_effects.len(), keys.len());
        assert_eq!(prepares.0.len(), 0);
        assert!(prepares.0.is_empty());
    }
}
