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

/// One definition as an expansion takes it: prepared once, borrowed as written, or failed
/// to compile.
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
            Kept::Failed { def, error } => {
                // A cached preparation error must not mask the caller's policy.
                blaze_expand::check_macro_allowed_for_cx(def, cx)?;
                Err(error)
            }
        }
    }
}

impl<'d> Prepares<'d> {
    /// An empty set, itself kept in `alloc` beside what it holds (it lives as long as they do,
    /// and every user borrows it for that long).
    pub fn new_in(alloc: Bump<'d>) -> &'d Prepares<'d> {
        alloc.alloc_val(Self::empty(alloc))
    }

    pub(crate) fn empty(alloc: Bump<'d>) -> Self {
        let a = alloc.alloc();
        Self {
            alloc,
            by_item: ShardedReadMap::new_in("names.prepares.by_item", a),
            declares: ShardedReadMap::new_in("names.prepares.declares", a),
            textual_effects: ShardedReadMap::new_in("names.prepares.textual_effects", a),
        }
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

    /// Every public handle borrows the cache. The arena parameter can be
    /// erased inside SharedPrepares and must never determine an output lifetime.
    pub fn alloc(&self) -> Alloc<'_> {
        self.alloc.alloc()
    }

    /// The bump arena the definitions are kept in.
    pub fn bump(&self) -> Bump<'_> {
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
    pub fn get(&self, item: ItemKey) -> Option<Kept<'_>> {
        self.by_item.get(item)
    }

    /// Copy `def` into the cache arena and prepare it under `item`, keeping even a compile
    /// error as [`Kept::Failed`]. Concurrent callers share the first entry inserted.
    pub fn keep(&self, item: ItemKey, def: MacroDefinition<'_>) -> Kept<'_> {
        let owned = def.clone_in(self.alloc.alloc());
        self.insert(item, owned)
    }

    /// Lex directly in the destination arena on the resolver's cold path.
    pub(crate) fn keep_source<'m>(
        &self, item: ItemKey, mac: crate::task::MacroSrc<'m>, krate: blaze_id::CrateItemKey,
        runner: Option<blaze_id::CrateItemKey>, edition: blaze_surface::Edition, shape: blaze_surface::CallShape,
        library_macro: bool,
    ) -> Result<Kept<'_>, crate::resolve::ExpandNote<'m>> {
        let def = crate::resolve::definition_of_in(mac, krate, runner, edition, shape, self.alloc.alloc())?
            .with_library_macro(library_macro);
        Ok(self.insert(item, def))
    }

    fn insert(&self, item: ItemKey, def: MacroDefinition<'d>) -> Kept<'_> {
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
    use crate::resolve::SharedPrepares;
    use blaze_expand::{DefAt, DefSite, Edition, Export, LocalInner, MacroDefinition, ProcKind, lex};
    use blaze_id::{ContentId, ItemKey};
    use blaze_mem::{SharedBump, Tag};
    use blaze_zir::nested::TextualEffect;

    #[test]
    fn stage_owns_streams_and_proc_names_after_the_input_frame_drops() -> Result<(), std::boxed::Box<dyn core::error::Error>> {
        let stage = SharedPrepares::new(
            SharedBump::new(128 << 20, Tag::Nameres)?,
            blaze_own::testing::heap().shared(),
        );
        let key = ItemKey(ContentId([5; 32]));
        let proc_key = ItemKey(ContentId([6; 32]));
        let at = DefAt {
            site: DefSite { krate: blaze_id::CrateItemKey(ContentId([3; 32])), module: None },
            edition: Edition::E2021,
            export: Export::Exported,
            local_inner: LocalInner::No,
            transparency: None,
        };
        {
            let frame = blaze_mem::Frame::new(Tag::Nameres)?;
            let erased = blaze_own::Erased::new(&frame);
            let params = lex("$x:expr", at.edition, erased.handle())?;
            let body = lex("$x", at.edition, erased.handle())?;
            stage.prepares().keep(key, MacroDefinition::macro2(Some(params), body, at).with_library_macro(true));
            let derive = MacroDefinition::proc_macro(
                at.site.krate, ProcKind::Derive, "Encode", &["skip", "rename"], at, erased.handle(),
            )?;
            stage.prepares().keep(proc_key, derive);
        }
        let cache = stage.prepares();
        let def = cache.get(key).ok_or("missing declarative macro")?.def();
        assert!(def.is_library_macro());
        assert!(def.body().allocator().same(cache.alloc()));
        assert!(def.params().ok_or("missing parameters")?.allocator().same(cache.alloc()));
        let derive = cache.get(proc_key).ok_or("missing derive macro")?.def();
        assert_eq!(derive.proc_name(), Some("Encode"));
        assert!(derive.helpers().eq(["skip", "rename"]));
        assert!(!derive.is_library_macro());
        Ok(())
    }

    #[test]
    fn sharded_prepares_caches_consistently_across_threads() -> Result<(), blaze_mem::MemError> {
        let owner = SharedPrepares::new(
            SharedBump::new(128 << 20, Tag::Nameres)?,
            blaze_own::testing::heap().shared(),
        );
        let stage = owner.share();
        drop(owner);
        let mut keys = [ItemKey(ContentId([0; 32])); 128];
        for (i, key) in (0u64..).zip(keys.iter_mut()) {
            *key = ItemKey(ContentId::of("sharded-prepares-test", &i.to_le_bytes()));
        }
        let check = |owner: &SharedPrepares<SharedBump>| {
            let shared = owner.prepares();
            for (idx, &key) in keys.iter().enumerate() {
                let declares_struct = idx % 2 == 0;
                let (body, expected) = if declares_struct {
                    ("() => { pub struct S; };", TextualEffect::Never)
                } else {
                    ("($x:expr) => { $x + 1 };", TextualEffect::IfInputMay)
                };
                assert_eq!(shared.may_declare(key, &[body]), declares_struct);
                let eff = shared.textual_effect(key, "m", false, crate::task::MacroBody::Rules(body));
                assert_eq!(eff.effect, expected);
            }
        };
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| check(&stage));
            }
        });
        let prepares = stage.prepares();
        assert_eq!(prepares.declares.len(), keys.len());
        assert_eq!(prepares.textual_effects.len(), keys.len());
        assert_eq!(prepares.len(), 0);
        assert!(prepares.is_empty());
        Ok(())
    }
}
