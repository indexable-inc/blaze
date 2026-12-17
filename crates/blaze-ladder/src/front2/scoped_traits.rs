//! Trait discipline and lexical witness selection for impl buckets.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};
use crate::guarded::Covariant;

use super::{ItemKey, LibKey, Name, Shape, Want};

/// The two distinct impl keys are retained for an ambiguity diagnostic.
#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessResolution {
    Missing,
    Resolved(LibKey),
    Ambiguous(LibKey, LibKey),
}

struct Scope(Covariant<'static, Map<(ItemKey, Shape, Option<Name>), WitnessResolution>>);

impl Clone for Scope {
    fn clone(&self) -> Self {
        let (bindings, owner) = self.0.get();
        with alloc = *owner {
            Self(Covariant::new(bindings.clone_in(), *owner))
        }
    }
}

/// A named binding participates in both implicit and explicit lookup. Each
/// scope records its own result so leaving it restores both lookups together.
#[derive(Clone)]
pub struct ScopedWitnessTable {
    root: Scope,
    scopes: Covariant<'static, Vec<Scope>>,
}

impl Default for ScopedWitnessTable {
    fn default() -> Self {
        Self::new_in(Alloc::global())
    }
}

impl ScopedWitnessTable {
    pub fn new_in(alloc: Alloc<'static>) -> Self {
        Self {
            root: Scope(Covariant::new(Map::new(), alloc)),
            scopes: Covariant::new(Vec::new(), alloc),
        }
    }

    pub fn push_scope(&mut self) {
        let owner = self.scopes.get().1;
        with alloc = owner {
            self.scopes.push(Scope(Covariant::new(Map::new(), owner)));
        }
    }

    /// Returns false if there is no scope to leave.
    pub fn pop_scope(&mut self) -> bool {
        self.scopes.pop().is_some()
    }

    /// Registering the same impl again, including under another name, does
    /// not introduce a second candidate for implicit lookup.
    pub fn register(&mut self, trait_: ItemKey, shape: Shape, name: Option<Name>, key: LibKey) {
        let scope = self.scopes.last_mut().unwrap_or(&mut self.root);
        with alloc = scope.0.get().1 {
            for selector in core::iter::once(None).chain(name.map(Some)) {
                let entry = scope.0.entry((trait_, shape, selector)).or_insert(WitnessResolution::Resolved(key));
                if let WitnessResolution::Resolved(first) = *entry {
                    if first != key {
                        *entry = WitnessResolution::Ambiguous(first, key);
                    }
                }
            }
        }
    }

    /// Enter a child scope with one binding. Popping it restores the parent.
    pub fn with_override(&mut self, trait_: ItemKey, shape: Shape, name: Option<Name>, key: LibKey) {
        self.push_scope();
        self.register(trait_, shape, name, key);
    }

    pub fn resolve(&self, trait_: ItemKey, shape: Shape) -> WitnessResolution {
        self.lookup(trait_, shape, None)
    }

    pub fn resolve_named(&self, trait_: ItemKey, shape: Shape, name: Name) -> WitnessResolution {
        self.lookup(trait_, shape, Some(name))
    }

    fn lookup(&self, trait_: ItemKey, shape: Shape, name: Option<Name>) -> WitnessResolution {
        self.scopes.iter().rev()
            .chain(core::iter::once(&self.root))
            .find_map(|scope| scope.0.get().0.get(&(trait_, shape, name)).copied())
            .unwrap_or(WitnessResolution::Missing)
    }
}

#[cfg(test)]
mod witness_tests {
    use super::{ItemKey, LibKey, Name, ScopedWitnessTable, Shape, WitnessResolution::{Ambiguous, Missing, Resolved}};
    use blaze_id::ContentId;

    #[test]
    fn named_siblings_require_selection_and_nested_overrides_restore_ambiguity() {
        let codec = ItemKey(1);
        let foreign = Shape::Foreign(ItemKey(2));
        let json = Name::of("JsonSer");
        let cbor = Name::of("CborSer");
        let a = LibKey(ContentId([3; 32]));
        let b = LibKey(ContentId([4; 32]));
        let mut outer = ScopedWitnessTable::default();
        assert_eq!(outer.resolve(codec, foreign), Missing);
        outer.register(codec, foreign, Some(json), a);
        outer.register(codec, foreign, None, a);
        assert_eq!(outer.resolve(codec, foreign), Resolved(a));
        outer.register(codec, foreign, Some(cbor), b);
        assert_eq!(outer.resolve(codec, foreign), Ambiguous(a, b));
        assert_eq!(outer.resolve_named(codec, foreign, json), Resolved(a));
        assert_eq!(outer.resolve_named(codec, foreign, cbor), Resolved(b));
        assert_eq!(outer.resolve_named(codec, foreign, Name::of("Other")), Missing);
        assert_eq!(outer.resolve(ItemKey(5), foreign), Missing);
        assert_eq!(outer.resolve(codec, Shape::Bool), Missing);

        let mut inner = outer.clone();
        inner.with_override(codec, foreign, None, b);
        assert_eq!(inner.resolve(codec, foreign), Resolved(b));
        assert_eq!(outer.resolve(codec, foreign), Ambiguous(a, b));
        inner.push_scope();
        inner.register(codec, foreign, Some(cbor), a);
        assert_eq!(inner.resolve(codec, foreign), Resolved(a));
        assert_eq!(inner.resolve_named(codec, foreign, cbor), Resolved(a));
        assert!(inner.pop_scope());
        assert_eq!(inner.resolve_named(codec, foreign, cbor), Resolved(b));
        assert_eq!(inner.resolve(codec, foreign), Resolved(b));
        assert!(inner.pop_scope());
        assert_eq!(inner.resolve(codec, foreign), Ambiguous(a, b));
        assert!(!inner.pop_scope());
    }

    #[test]
    fn same_name_and_anonymous_siblings_are_both_ambiguous() {
        let t = ItemKey(8);
        let s = Shape::Adt(ItemKey(9));
        let a = LibKey(ContentId([10; 32]));
        let b = LibKey(ContentId([11; 32]));
        let name = Name::of("Order");
        let mut table = ScopedWitnessTable::default();
        table.register(t, s, None, a);
        table.register(t, s, None, b);
        assert_eq!(table.resolve(t, s), Ambiguous(a, b));
        table.push_scope();
        table.register(t, s, Some(name), b);
        table.register(t, s, Some(name), a);
        assert_eq!(table.resolve_named(t, s, name), Ambiguous(b, a));
        assert_eq!(table.resolve(t, s), Ambiguous(b, a));
    }
}

/// Only explicit trait declaration attributes change Rust coherence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraitDiscipline {
    GlobalRust,
    CanonicalTypeOwned,
    ScopedWitness,
}

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DisciplinePlan {
    GlobalRust([Option<Want>; 2]),
    CanonicalTypeOwned(usize),
    ScopedWitness,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConflictingAttributes;

impl ConflictingAttributes {
    pub(super) fn message(self, name: Option<&str>) -> &'static str {
        if name.is_some_and(is_builtin_canonical) {
            "conflicting #[blaze::canonical] and #[blaze::scoped] on a law trait"
        } else {
            "a trait cannot be both #[blaze::canonical] and #[blaze::scoped]"
        }
    }
}

/// Names are diagnostic hints only. A user-defined Ord can be scoped and
/// an unmarked core::cmp::Ord keeps Rust's existing implementations.
pub fn is_builtin_canonical(name: &str) -> bool {
    matches!(name, "Eq" | "Ord" | "Hash" | "Copy" | "Send" | "Sync" | "Drop" | "DropWith")
}

impl TraitDiscipline {
    /// Fold one cfg-expanded ZIR attribute path, never arbitrary item text.
    pub fn attribute(self, path: &str) -> Result<Self, ConflictingAttributes> {
        let lexed = parser::LexedStr::new(parser::Edition::Edition2024, path);
        let mut tokens = (0..lexed.len()).filter(|&i| !lexed.kind(i).is_trivia()).map(|i| lexed.text(i));
        let (Some("blaze"), Some(":"), Some(":"), Some(mark), None) =
            (tokens.next(), tokens.next(), tokens.next(), tokens.next(), tokens.next())
        else {
            return Ok(self);
        };
        match self {
            Self::GlobalRust => {
                if mark == "canonical" {
                    Ok(Self::CanonicalTypeOwned)
                } else if mark == "scoped" {
                    Ok(Self::ScopedWitness)
                } else {
                    Ok(self)
                }
            }
            Self::CanonicalTypeOwned if mark == "scoped" => Err(ConflictingAttributes),
            Self::ScopedWitness if mark == "canonical" => Err(ConflictingAttributes),
            Self::CanonicalTypeOwned | Self::ScopedWitness => Ok(self),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnershipError {
    UnknownImplCrate,
    Remote { owner: usize, defining: usize },
}

/// Reflection expands at the type declaration. The expansion's crate is
/// authoritative, so a foreign impl cannot claim an exemption by annotation.
pub fn check_canonical_impl_ownership(owner: usize, defining: Option<usize>) -> Result<(), OwnershipError> {
    let defining = defining.ok_or(OwnershipError::UnknownImplCrate)?;
    if owner == defining {
        Ok(())
    } else {
        Err(OwnershipError::Remote { owner, defining })
    }
}

#[cfg(test)]
mod discipline_tests {
    use super::{
        ConflictingAttributes, OwnershipError,
        TraitDiscipline::{CanonicalTypeOwned, GlobalRust, ScopedWitness},
        check_canonical_impl_ownership, is_builtin_canonical,
    };

    #[test]
    fn only_explicit_marks_change_rust_coherence() {
        for name in ["Eq", "Ord", "Hash", "Copy", "Send", "Sync", "Drop", "DropWith"] {
            assert!(is_builtin_canonical(name));
            assert_eq!(GlobalRust.attribute(name), Ok(GlobalRust));
        }
        for other in ["scoped", "other::canonical", "blaze::scoped_impl", "blaze::canonical::extra"] {
            assert_eq!(GlobalRust.attribute(other), Ok(GlobalRust));
        }
        assert_eq!(GlobalRust.attribute("blaze :: canonical"), Ok(CanonicalTypeOwned));
        assert_eq!(GlobalRust.attribute("blaze /* :: */ :: scoped"), Ok(ScopedWitness));
        assert_eq!(GlobalRust.attribute("blaze::scoped"), Ok(ScopedWitness));
        assert_eq!(CanonicalTypeOwned.attribute("blaze::scoped"), Err(ConflictingAttributes));
        assert_eq!(ScopedWitness.attribute("blaze::canonical"), Err(ConflictingAttributes));
    }

    #[test]
    fn ownership_includes_local_expansions_and_fails_closed() {
        assert_eq!(check_canonical_impl_ownership(4, Some(4)), Ok(()));
        assert_eq!(check_canonical_impl_ownership(4, Some(7)), Err(OwnershipError::Remote { owner: 4, defining: 7 }));
        assert_eq!(check_canonical_impl_ownership(4, None), Err(OwnershipError::UnknownImplCrate));
    }
}
