//! D189, point 3: one [`MacroEffect`] per macro DEFINITION, keyed by the definition (rule 65):
//! whether an expansion of it may write something seen outside the body it is called in
//! (`emits_surface`) and whether it may bind, at the top of the calling block, a name a later
//! call's path starts with (`binds_at_top`).
//!
//! A `macro_rules!` or `macro` is read by its text
//! ([`blaze_zir::nested::effect_through`]), each call it makes through `$crate`
//! resolved in the DEFINING crate's finished names (the Reference, "Macros by example",
//! "Hygiene": `$crate` "refers to the crate defining the macro") and joined with that
//! definition's effect, read the same way. That the names are finished is what makes the
//! answer exact: a dependency's always are, and this crate's are once its module names are
//! solved, which D189's order puts before any body is read (the surface pass runs after
//! Names). A builtin's effect is known by its name; a proc macro, a builtin derive or
//! attribute, a path that resolves to nothing, a definition no record holds, and a chain
//! deeper than [`MAX_EFFECT_DEPTH`] are [`MacroEffect::ANY`].
//!
//! The walk is sans-IO: every name and definition it reads comes through [`EffectNames`],
//! whose implementation notes each read in the asker's read list (rule 21: a finished crate
//! whose answer moves enters the asker again). [`Effects`] keeps the answers for one asker.

use blaze_zir::nested::{MacroEffect, effect_through};
use blaze_hash::HashMap;
use blaze_id::ItemKey;
use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_surface::{BindingState, Namespace};

use crate::guarded::{GuardedVec, guard};
use crate::task::{MacroBody, MacroSrc};

/// The most definitions deep [`Effects::of`] follows `$crate` calls (rule 18): one reached
/// deeper is [`MacroEffect::ANY`], never [`MacroEffect::NONE`].
pub const MAX_EFFECT_DEPTH: usize = 16;

/// Encodes a [`MacroEffect`] into one canonical byte (`0..=3`, rule 25):
/// bit 0 = `emits_surface`, bit 1 = `binds_at_top`.
#[inline]
pub const fn encode_effect(effect: MacroEffect) -> u8 {
    (if effect.emits_surface { 1 } else { 0 }) | (if effect.binds_at_top { 2 } else { 0 })
}

/// Decodes a canonical [`MacroEffect`] byte (`0..=3`); returns `None` for any byte > 3.
#[inline]
pub const fn decode_effect(byte: u8) -> Option<MacroEffect> {
    if byte > 3 {
        return None;
    }
    Some(MacroEffect {
        emits_surface: (byte & 1) != 0,
        binds_at_top: (byte & 2) != 0,
    })
}

/// The finished names the walk reads, each read noted by the implementation in its asker's
/// read list.
pub trait EffectNames<'a> {
    /// The root module of the crate that defines `def` (what its `$crate` names), from that
    /// crate's finished names; `None` when no finished names hold `def`.
    fn root_of(&self, def: ItemKey) -> Option<ItemKey>;
    /// What `name` is bound to in `module`'s finished scope, in `ns`.
    fn lookup(&self, module: ItemKey, ns: Namespace, name: &'a str) -> Option<ItemKey>;
    /// Macro `def`'s source, from its crate's record.
    fn source(&self, def: ItemKey) -> Option<MacroSrc<'a>>;
    /// Precomputed [`MacroEffect`] of `def` when persisted in its defining crate's record
    /// (`ScopeRecord` / `ItemsRecord`); `None` when not persisted and computed from
    /// [`EffectNames::source`].
    fn effect_of(&self, _def: ItemKey) -> Option<MacroEffect> {
        None
    }
}

/// A builtin function-like macro's effect, by its name (core `macros/mod.rs`): `include!`
/// parses a file as items or an expression, so it may do anything; `global_asm!` emits
/// symbols to the link; every other builtin expands to an expression, a literal or nothing.
pub fn builtin_effect(name: &str) -> MacroEffect {
    match name {
        "include" => MacroEffect::ANY,
        "global_asm" => MacroEffect { emits_surface: true, binds_at_top: false },
        _ => MacroEffect::NONE,
    }
}

/// The effects answered for one asker, by definition.
pub struct Effects<'k> {
    known: HashMap<ItemKey, MacroEffect, Alloc<'k>>,
}

impl<'k> Effects<'k> {
    pub fn new_in(alloc: Alloc<'k>) -> Effects<'k> {
        Effects { known: HashMap::new_in(alloc) }
    }

    /// How many definitions have an answer kept.
    pub fn len(&self) -> usize {
        self.known.len()
    }

    pub fn is_empty(&self) -> bool {
        self.known.is_empty()
    }

    /// `def`'s effect, `mac` its source (already read by the asker). Kept by `def`; each
    /// definition reached is kept too when its answer is whole (see [`Effects::step`]).
    /// `scratch` holds the walk's stack.
    pub fn of<'a, N: EffectNames<'a>>(&mut self, names: &N, def: ItemKey, mac: MacroSrc<'a>, scratch: Alloc<'_>) -> MacroEffect {
        if let Some(known) = self.known.get(&def) {
            return *known;
        }
        if let Some(persisted) = names.effect_of(def) {
            self.known.insert(def, persisted);
            return persisted;
        }
        let mut open = guard(Vec::<ItemKey>::new(), scratch);
        // Every definition a cycle cut is on the walk from `def`, so `def`'s answer is whole.
        let (effect, _) = with alloc = scratch { self.step(names, def, mac, &mut open.0) };
        self.known.insert(def, effect);
        effect
    }

    /// `def`'s effect with `open` the definitions being read on the walk to it: `(effect,
    /// cut)`. A call back to one of `open` (tokio's `select!` calls `$crate::select!`) adds
    /// nothing the walk does not read already, so it answers NONE there and `cut` is set: an
    /// answer that leaned on a cut holds for this walk only and is not kept, unless it is
    /// [`MacroEffect::ANY`], which nothing can raise.
    fn step<'a, N: EffectNames<'a>>(&mut self, names: &N, def: ItemKey, mac: MacroSrc<'a>, open: &mut Vec<ItemKey>) -> (MacroEffect, bool) using alloc: Alloc<'_> {
        let texts: [&'a str; 2] = match mac.body {
            MacroBody::Rules(rules) => [rules, ""],
            MacroBody::Macro2 { params, body } => [params.unwrap_or(""), body],
            MacroBody::BuiltinFn(name) => return (builtin_effect(name), false),
            // D189: "A proc macro is `emits_surface`"; what it binds is not known either.
            MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) | MacroBody::Proc { .. } => return (MacroEffect::ANY, false),
        };
        if mac.dollar_crate.is_some() {
            // `$crate` in this macro names another crate than `def`'s owner: conservatively treat
            // its effect as `ANY` rather than walking `$crate` in the wrong crate's root.
            return (MacroEffect::ANY, false);
        }
        let Some(root) = names.root_of(def) else { return (MacroEffect::ANY, false) };
        self.walk(names, def, root, texts, open)
    }

    /// The effect of a `macro_rules!` written in a body (D189, point 4: a call the body's own
    /// textual scope resolves), `rules` its rules and `root` the root module of the body's
    /// crate (what its `$crate` names). Not kept: it has no definition key; `def` names it on
    /// the walk only (a key derived from the body and the rules, unique to it).
    pub fn of_local<'a, N: EffectNames<'a>>(&mut self, names: &N, def: ItemKey, root: ItemKey, rules: &'a str, scratch: Alloc<'_>) -> MacroEffect {
        let mut open = guard(Vec::<ItemKey>::new(), scratch);
        with alloc = scratch { self.walk(names, def, root, [rules, ""], &mut open.0).0 }
    }

    /// The walk of `def`'s texts, each `$crate` call resolved from `root`: `(effect, cut)` as
    /// [`Effects::step`] answers.
    fn walk<'a, N: EffectNames<'a>>(&mut self, names: &N, def: ItemKey, root: ItemKey, texts: [&'a str; 2], open: &mut Vec<ItemKey>) -> (MacroEffect, bool) using alloc: Alloc<'_> {
        if open.len() >= MAX_EFFECT_DEPTH {
            return (MacroEffect::ANY, false);
        }
        open.push(def);
        let mut cut = false;
        let mut callee = |segments: &[&'a str]| -> MacroEffect {
            let Some((&last, through)) = segments.split_last() else { return MacroEffect::ANY };
            let mut module = root;
            for &segment in through {
                match names.lookup(module, Namespace::Types, segment) {
                    Some(next) => module = next,
                    None => return MacroEffect::ANY,
                }
            }
            let Some(key) = names.lookup(module, Namespace::Macros, last) else { return MacroEffect::ANY };
            if open.contains(&key) {
                cut = true;
                return MacroEffect::NONE;
            }
            if let Some(known) = self.known.get(&key) {
                return *known;
            }
            if let Some(persisted) = names.effect_of(key) {
                self.known.insert(key, persisted);
                return persisted;
            }
            let Some(src) = names.source(key) else { return MacroEffect::ANY };
            let (effect, inner_cut) = self.step(names, key, src, &mut *open);
            if !inner_cut || effect == MacroEffect::ANY {
                self.known.insert(key, effect);
            }
            cut |= inner_cut;
            effect
        };
        let mut effect = MacroEffect::NONE;
        for text in texts {
            if effect == MacroEffect::ANY {
                break;
            }
            effect = effect.or(effect_through(text, &mut callee));
        }
        open.pop();
        (effect, cut)
    }
}

/// Finished-names adapter over a crate's [`CrateNames`] and optional finished dependencies
/// (`Built`), used to compute persisted [`MacroEffect`] rows for `ScopeRecord` and
/// `ItemsRecord`. Cross-crate definitions with a persisted `DepRecord::macro_effect` are
/// answered in O(log M) without re-lexing their text.
struct CrateEffectNames<'r, 'a> {
    names: &'r crate::resolve::CrateNames<'a>,
    built: Option<&'r crate::resolve::Built<'r, 'a>>,
    alloc: Alloc<'r>,
}

impl<'a> EffectNames<'a> for CrateEffectNames<'_, 'a> {
    fn root_of(&self, def: ItemKey) -> Option<ItemKey> {
        if self.names.tables.macros.contains_key(&def) {
            return Some(self.names.root);
        }
        self.built.and_then(|b| b.of(def)).map(|d| d.root())
    }

    fn lookup(&self, module: ItemKey, ns: Namespace, name: &'a str) -> Option<ItemKey> {
        if module.crate_prefix() != self.names.key.prefix() {
            // A failed read is recorded separately and forces ANY in Effects::walk.
            let binding = match crate::attr_values::dep_lookup(self.built?, module, ns, name, self.alloc) {
                Ok(found) => found?,
                Err(_) => return None,
            };
            return (binding.state == BindingState::Determined).then_some(binding.def.key);
        }
        let scope = &self.names.done.get(&module)?.scope.0;
        if let Some(binding) = scope.get(ns, name) {
            return (binding.state == BindingState::Determined).then_some(binding.def.key);
        }
        if scope.globs.is_empty() {
            return None;
        }
        // An ambiguous or incomplete walk has unknown effect (ANY in Effects::walk).
        let mut scratch = blaze_surface::ThroughScratch::new_in(self.alloc);
        let source = blaze_surface::Def::module(module);
        match crate::attr_values::glob_binding(self.names, self.built?, source, ns, name, self.alloc, &mut scratch) {
            Ok(Some(binding)) => Some(binding.def.key),
            Ok(None) | Err(_) => None,
        }
    }

    fn source(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        if def.crate_prefix() == self.names.key.prefix() {
            return self.names.tables.macros.get(&def).copied();
        }
        let built = self.built?;
        let source = built.of(def)?.macro_of(def);
        if let Some(asked) = built.asked {
            asked.ask_macro(def, source);
        }
        source
    }

    fn effect_of(&self, def: ItemKey) -> Option<MacroEffect> {
        if def.crate_prefix() == self.names.key.prefix() {
            return None;
        }
        let built = self.built?;
        let effect = built.of(def)?.macro_effect(def);
        built.ask(|| crate::asked::Question::macro_effect(def, effect));
        effect
    }
}

/// Computes the deterministic [`MacroEffect`] of every macro definition in `names`, sorted by
/// definition key (rule 25), for persistence into `ItemsRecord`.
pub fn compute_crate_effects<'a, 'b>(
    names: &crate::resolve::CrateNames<'a>,
    built: Option<&crate::resolve::Built<'_, 'a>>,
    alloc: Alloc<'b>,
) -> GuardedVec<'b, (ItemKey, MacroEffect)> {
    with alloc = alloc {
        let mut keys = guard(Vec::with_capacity(names.tables.macros.len()), alloc);
        keys.0.extend_from_iter(names.tables.macros.keys().copied());
        effects_for(names, built, &mut keys.0, alloc)
    }
}

/// Each half of the scope record starts its own effect walk over local macro keys.
pub(crate) fn effects_for<'a, 'b>(
    names: &crate::resolve::CrateNames<'a>,
    built: Option<&crate::resolve::Built<'_, 'a>>,
    keys: &mut [ItemKey],
    alloc: Alloc<'b>,
) -> GuardedVec<'b, (ItemKey, MacroEffect)> {
    let mut out = GuardedVec::with_capacity_in(keys.len(), alloc);
    with alloc = alloc {
        emit_effects(names, built, keys, |row| out.push(row));
    }
    out
}

fn emit_effects<'a>(
    names: &crate::resolve::CrateNames<'a>,
    built: Option<&crate::resolve::Built<'_, 'a>>,
    keys: &mut [ItemKey],
    mut emit: impl FnMut((ItemKey, MacroEffect)),
) using alloc: Alloc<'_> {
    keys.sort_unstable();
    if keys.is_empty() {
        return;
    }
    let view = CrateEffectNames { names, built, alloc };
    let mut effects = Effects::new_in(alloc);
    for &def in keys.iter() {
        // A missing source has the same conservative effect as in walk.
        let eff = match names.tables.macros.get(&def) {
            Some(&src) => effects.of(&view, def, src, alloc),
            None => MacroEffect::ANY,
        };
        emit((def, eff));
    }
}

#[cfg(test)]
mod tests {
    use crate::guarded::GuardedVec;
    use blaze_own::Alloc;

    use blaze_zir::nested::MacroEffect;
    use blaze_id::{ContentId, ItemKey};
    use blaze_surface::Namespace;

    use super::{EffectNames, Effects};
    use crate::task::{MacroBody, MacroSrc};

    fn key(name: &str) -> ItemKey {
        ItemKey(ContentId::of("a macro_effect test key", name.as_bytes()))
    }

    /// Two crates' finished names as lists: `dep` (root `dep`) and `user` (root `user`). Every
    /// read is counted, so a test sees the walk ask.
    struct Lists<'a> {
        /// (module, namespace, name, what it binds).
        names: GuardedVec<'a, (ItemKey, Namespace, &'static str, ItemKey)>,
        /// (definition, its crate's root, its source).
        defs: GuardedVec<'a, (ItemKey, ItemKey, MacroSrc<'static>)>,
        reads: core::cell::Cell<usize>,
    }

    impl EffectNames<'static> for Lists<'_> {
        fn root_of(&self, def: ItemKey) -> Option<ItemKey> {
            self.defs.iter().find(|d| d.0 == def).map(|d| d.1)
        }
        fn lookup(&self, module: ItemKey, ns: Namespace, name: &'static str) -> Option<ItemKey> {
            self.reads.set(self.reads.get() + 1);
            self.names.iter().find(|n| n.0 == module && n.1 == ns && n.2 == name).map(|n| n.3)
        }
        fn source(&self, def: ItemKey) -> Option<MacroSrc<'static>> {
            self.reads.set(self.reads.get() + 1);
            self.defs.iter().find(|d| d.0 == def).map(|d| d.2)
        }
    }

    fn rules(name: &'static str, text: &'static str) -> MacroSrc<'static> {
        MacroSrc { name, body: MacroBody::Rules(text), module: key("dep"), export: true, local_inner: false, dollar_crate: None }
    }

    /// The `dep` crate: `format!`-shaped (one `$crate` call of `inner!`, an expression),
    /// `emits_impl!` (its `$crate` callee writes an `impl`), `binds!` (writes a
    /// `macro_rules!` at the block's top), `again!` (calls itself through `$crate`, as tokio's
    /// `select!` does), and a proc macro `derived`.
    fn dep<'a>(alloc: Alloc<'a>) -> Lists<'a> {
        let root = key("dep");
        let export = key("dep::__export");
        let mut names = GuardedVec::new_in(alloc);
        let mut defs = GuardedVec::new_in(alloc);
        let mut def = |name: &'static str, src: MacroSrc<'static>, at: ItemKey, as_name: &'static str| {
            names.push((at, Namespace::Macros, as_name, key(name)));
            defs.push((key(name), root, src));
        };
        def("format", rules("format", "($($a:tt)*) => { $crate::__export::inner!($($a)*) }"), root, "format");
        def("inner", rules("inner", "($($a:tt)*) => { 0 }"), export, "inner");
        def("emits_impl", rules("emits_impl", "() => { $crate::__export::writes!() }"), root, "emits_impl");
        def("writes", rules("writes", "() => { { impl $crate::Marker for u8 {} 0 } }"), export, "writes");
        def("binds", rules("binds", "() => { macro_rules! local { () => {} } }"), root, "binds");
        def("again", rules("again", "(@ $($a:tt)*) => { 0 }; ($($a:tt)*) => { $crate::again!(@ $($a)*) }"), root, "again");
        let derived = MacroSrc { name: "derived", body: MacroBody::Proc { kind: blaze_surface::ProcKind::FnLike, helpers: "" }, module: root, export: true, local_inner: false, dollar_crate: None };
        def("derived", derived, root, "derived");
        names.push((root, Namespace::Types, "__export", export));
        Lists { names, defs, reads: core::cell::Cell::new(0) }
    }

    fn effect(lists: &Lists<'_>, effects: &mut Effects<'_>, name: &str) -> MacroEffect {
        let def = key(name);
        let src = lists.defs.iter().find(|d| d.0 == def).map(|d| d.2).expect("a listed definition");
        let heap = blaze_own::testing::heap();
        effects.of(lists, def, src, heap.alloc())
    }

    /// D189, point 3: a `format!`-shaped definition is NONE (no surface), read through its
    /// `$crate` call of an expression macro; the twin `emits_impl!`, whose `$crate` callee
    /// writes an `impl`, emits surface; `binds!` binds at top and emits nothing; a proc macro
    /// is ANY; a self-call through `$crate` is cut and adds nothing. The planted control: the
    /// same `format!` with its `$crate` callee unresolvable (the `__export` module missing) is
    /// ANY, so the NONE is the walk's answer and not the text's. Each answer is kept: asking
    /// again reads nothing. Prints nothing.
    #[test]
    fn a_definition_s_effect_follows_its_crate_calls() {
        let heap = blaze_own::testing::heap();
        let lists = dep(heap.alloc());
        let mut effects = Effects::new_in(heap.alloc());
        assert_eq!(effect(&lists, &mut effects, "format"), MacroEffect::NONE, "format!-shaped: no surface");
        assert_eq!(effect(&lists, &mut effects, "emits_impl"), MacroEffect { emits_surface: true, binds_at_top: false }, "its callee writes an impl");
        assert_eq!(effect(&lists, &mut effects, "binds"), MacroEffect { emits_surface: false, binds_at_top: true }, "a macro_rules! at the top");
        assert_eq!(effect(&lists, &mut effects, "derived"), MacroEffect::ANY, "a proc macro");
        assert_eq!(effect(&lists, &mut effects, "again"), MacroEffect::NONE, "a self-call adds nothing");
        let reads = lists.reads.get();
        assert_eq!(effect(&lists, &mut effects, "format"), MacroEffect::NONE);
        assert_eq!(lists.reads.get(), reads, "a kept answer reads nothing");
        let mut cut = dep(heap.alloc());
        assert_eq!(cut.names.pop().expect("the export module").2, "__export");
        let mut fresh = Effects::new_in(heap.alloc());
        assert_eq!(effect(&cut, &mut fresh, "format"), MacroEffect::ANY, "the control: an unresolved `$crate` call may do anything");
    }

    #[test]
    fn effect_byte_round_trip_and_invalid_rejected() {
        for emits in [false, true] {
            for binds in [false, true] {
                let eff = MacroEffect { emits_surface: emits, binds_at_top: binds };
                let b = super::encode_effect(eff);
                assert!(b <= 3);
                assert_eq!(super::decode_effect(b), Some(eff));
            }
        }
        assert_eq!(super::decode_effect(4), None);
        assert_eq!(super::decode_effect(255), None);
    }

    #[test]
    fn persisted_effect_fast_path_skips_source_reads() {
        struct PersistedOnly {
            def: ItemKey,
            effect: MacroEffect,
            source_reads: core::cell::Cell<usize>,
        }
        impl EffectNames<'static> for PersistedOnly {
            fn root_of(&self, _: ItemKey) -> Option<ItemKey> {
                self.source_reads.set(self.source_reads.get() + 1);
                None
            }
            fn lookup(&self, _: ItemKey, _: Namespace, _: &'static str) -> Option<ItemKey> {
                self.source_reads.set(self.source_reads.get() + 1);
                None
            }
            fn source(&self, _: ItemKey) -> Option<MacroSrc<'static>> {
                self.source_reads.set(self.source_reads.get() + 1);
                None
            }
            fn effect_of(&self, def: ItemKey) -> Option<MacroEffect> {
                (def == self.def).then_some(self.effect)
            }
        }
        let heap = blaze_own::testing::heap();
        let def = key("persisted_mac");
        let want = MacroEffect { emits_surface: true, binds_at_top: false };
        let names = PersistedOnly { def, effect: want, source_reads: core::cell::Cell::new(0) };
        let mut effects = Effects::new_in(heap.alloc());
        let got = effects.of(&names, def, rules("persisted_mac", "() => { 0 }"), heap.alloc());
        assert_eq!(got, want);
        assert_eq!(names.source_reads.get(), 0, "persisted effect_of must avoid re-lexing source");
    }
}
