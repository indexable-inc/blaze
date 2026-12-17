//! Where a key the lazy program is asked about COLD comes from: a checker key the key map has
//! no row for yet, because nothing made in this command named it (the process's first call; a
//! callee a FOUND code record declares, whose caller was never checked here).
//!
//! The from-source program files every key before it is asked (`Front2::new` files each item,
//! variant, module and impl; a container's head files its members; a body's lowering files its
//! local items, `Locals::keep`). Over records nothing is filed when the program is made, so
//! each kind of fn is found here from what the records hold, and filed:
//!
//! - AN ITEM (a fn written in a file, or by a macro call's expansion at module level: an
//!   attribute, a derive, the implicit `bstd::main`, a `macro_rules!` call, a call a call
//!   wrote; a fn of a block the names library writes as a module): a row of its crate's items
//!   record, found by its key's first 16 bytes (`Keys::library_in`, source.rs
//!   `find_beginning`). Not here: `target_of` asks that first.
//! - A MEMBER of a trait or an impl, and a struct's constructor: its key is a function of its
//!   container's key, its kind and its name (keys.rs `member_key_of`), so the crate's
//!   containers' member rows are each keyed so ([`LazyProgram::member_rows`], once per crate
//!   per command) and the one asked for is filed under its container. Its container's head is
//!   then made by `target_of`'s want, on demand.
//! - AN ITEM DECLARED IN A BODY (`ItemKey::INNER`): its key is derived from its enclosing
//!   body's (locals.rs), so the bodies around it are found by the one derivation over TEXT
//!   (nested_exports.rs `walk_every`, the derivation `Locals::keep` keys by) and lowered,
//!   outermost first, which files it as the from-source program files it. The process's own
//!   exported start declared in a body (bstd's `main!` declares `bstd_hosted_start` in the
//!   `main` it writes) is found by the start rule's chain (nested_exports.rs
//!   `enclosing_bodies`) without a search. A body whose local keys the text cannot give (a
//!   statement macro call before them: [`Unkeyed::AfterCall`]) is lowered to read them.
//! - A CLOSURE's or a COROUTINE's instance is tabled as its owner fn (run/make_one.rs
//!   `name_ref`): its owner is one of the kinds above.
//!
//! A key none of these finds is [`LazyRefusal::NotFound`], naming the crate and what was
//! searched.

use super::super::{Alloc, Box, ItemKey, LibKey, MemberKind, Vec, checker_of, format};
use super::{CapVec, Covariant, LazyProgram, LazyRefusal, Map, NamesSource, PositionSource, SharedLazyFront};

use crate::front2::keys::{Keys, member_key_of, member_kind};
use crate::front2::lower_made::{LowerTarget, lower_made};
use crate::front2::nested_exports::{Reading, Top, Unkeyed, walk_every_with_verification};
use crate::front2::start::Entry2;
use blaze_surface::{ItemDetail, ItemKind};

/// The most bodies one cold search lowers or reads (rule 18).
pub const MOST_SEARCHED: usize = 1 << 14;

/// One member of a crate's containers, as [`LazyProgram::member_rows`] keys it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct MemberRow<'n> {
    pub container: LibKey,
    pub kind: MemberKind,
    pub name: &'n str,
}

impl MemberRow<'_> {
    /// The probe, both member indexes and the local walk derive this exact
    /// (container, kind, name) key via member_key_of before handing it here.
    fn file(self, keys: &Keys, key: ItemKey) -> Result<(), LazyRefusal> {
        let clash = |c: crate::front2::keys::KeyClash| LazyRefusal::Head {
            item: format!("{:x}", self.container).into_boxed_str(),
            why: format!("{c}").into_boxed_str(),
        };
        let container = keys.item(self.container).map_err(clash)?;
        keys.file_member(key, container, self.kind, self.name).map_err(clash)?;
        Ok(())
    }
}

/// What a crate's member rows were keyed to: each member's checker key, `None` where two
/// members' keys are one (rule 21: refused when asked), and how many containers were read.
pub(super) struct MemberIndex<'n> {
    pub rows: Map<ItemKey, Option<MemberRow<'n>>, Alloc<'n>>,
    pub containers: u32,
}

/// One body-local item derivation entry in [`LocalIndex`]: optional enclosing trait/impl member
/// row to file first, plus the outermost-first lowering chain.
#[derive(Clone)]
pub(super) struct LocalEntry<'n> {
    pub member: Option<(ItemKey, MemberRow<'n>)>,
    pub chain: Chain<'n>,
}

/// Per-crate cache of body-local item derivation chains built once on the first unhinted
/// `locate_local` miss in a crate, eliminating repeated O(crate_fns) lex scans.
pub(super) struct LocalIndex<'n> {
    pub by_key: Map<ItemKey, LocalEntry<'n>, Alloc<'n>>,
    pub after_call: Vec<LocalEntry<'n>, Alloc<'n>>,
    pub after_call_next: usize,
    pub nested_queue: Vec<Chain<'n>, Alloc<'n>>,
    pub read: usize,
}

/// Narrow sans-IO seam for indexing crate members without reading member source text
/// (`MemberWant::NameOnly`), directly testable with a counting spy.
trait MemberCatalog<'n>: Copy {
    fn catalog_each_lang(self, krate: usize, each: &mut dyn FnMut(&'n str, LibKey));
    fn catalog_each_item_kind(self, krate: usize, each: &mut dyn FnMut(LibKey, ItemKind, bool)) -> bool;
    fn catalog_kind_of_item(self, key: LibKey) -> Option<ItemKind>;
    fn catalog_is_ctor(self, key: LibKey) -> bool;
    fn catalog_each_member_matching(
        self,
        owner: LibKey,
        want: &mut dyn FnMut(ItemKind, Option<&'n str>) -> crate::front2::source::MemberWant,
        each: &mut dyn FnMut(crate::front2::source::MemberOf<'n>),
    ) -> bool;
}

impl<'n, S: NamesSource<'n>> MemberCatalog<'n> for S {
    fn catalog_each_lang(self, krate: usize, each: &mut dyn FnMut(&'n str, LibKey)) {
        self.each_lang(krate, each);
    }
    fn catalog_each_item_kind(self, krate: usize, each: &mut dyn FnMut(LibKey, ItemKind, bool)) -> bool {
        self.each_item_kind(krate, each)
    }
    fn catalog_kind_of_item(self, key: LibKey) -> Option<ItemKind> {
        self.kind_of_item(key)
    }
    fn catalog_is_ctor(self, key: LibKey) -> bool {
        self.is_ctor(key)
    }
    fn catalog_each_member_matching(
        self,
        owner: LibKey,
        want: &mut dyn FnMut(ItemKind, Option<&'n str>) -> crate::front2::source::MemberWant,
        each: &mut dyn FnMut(crate::front2::source::MemberOf<'n>),
    ) -> bool {
        self.each_member_matching(owner, want, each)
    }
}

/// Deliver only keyed names. Neither a single probe nor an index build opens source files.
fn each_member_key<'n, C: MemberCatalog<'n>>(
    catalog: C,
    container: LibKey,
    mut put: impl FnMut(ItemKey, MemberRow<'n>),
) {
    use crate::front2::source::MemberWant;
    let ck = checker_of(container);
    catalog.catalog_each_member_matching(
        container,
        &mut |kind, name| {
            if name.is_some() && member_kind(kind).is_some() {
                MemberWant::NameOnly
            } else {
                MemberWant::Skip
            }
        },
        &mut |m| {
            let (Some(name), Some(kind)) = (m.name, member_kind(m.kind)) else { return };
            put(member_key_of(ck, kind, name), MemberRow { container, kind, name });
        },
    );
}

fn probe_container_member<'n, C: MemberCatalog<'n>>(
    catalog: C,
    container: LibKey,
    target: ItemKey,
) -> Option<MemberRow<'n>> {
    let mut found = None;
    each_member_key(catalog, container, |key, row| {
        if key == target && found.is_none() {
            found = Some(row);
        }
    });
    found
}

// Collect before reading members so the source never has to reenter its item iterator.
type Containers<'n> = Covariant<'n, CapVec<(LibKey, ItemKind)>>;

fn lang_containers<'n, C: MemberCatalog<'n>>(catalog: C, krate: usize, alloc: Alloc<'n>) -> Containers<'n> {
    let mut containers = Covariant::new(CapVec::new(), alloc);
    catalog.catalog_each_lang(krate, &mut |_, lib| match catalog.catalog_kind_of_item(lib) {
        Some(kind @ (ItemKind::Trait | ItemKind::Impl)) => with alloc = alloc { containers.push((lib, kind)) },
        Some(ItemKind::Struct) if catalog.catalog_is_ctor(lib) => with alloc = alloc { containers.push((lib, ItemKind::Struct)) },
        Some(ItemKind::Function | ItemKind::Const | ItemKind::Static
        | ItemKind::Struct | ItemKind::Enum | ItemKind::Union
        | ItemKind::TypeAlias | ItemKind::Module | ItemKind::MacroRules | ItemKind::Use
        | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Macro2
        | ItemKind::TraitAlias | ItemKind::ExternBlock | ItemKind::MacroCall
        | ItemKind::Error | ItemKind::Unhandled) | None => {}
    });
    containers
}

fn crate_containers<'n, C: MemberCatalog<'n>>(catalog: C, krate: usize, alloc: Alloc<'n>) -> Option<Containers<'n>> {
    let mut containers = Covariant::new(CapVec::new(), alloc);
    let listed = catalog.catalog_each_item_kind(krate, &mut |lib, kind, ctor| {
        if matches!(kind, ItemKind::Trait | ItemKind::Impl) || (kind == ItemKind::Struct && ctor) {
            with alloc = alloc { containers.push((lib, kind)) }
        }
    });
    listed.then_some(containers)
}

fn index_members<'n, C: MemberCatalog<'n>>(
    catalog: C,
    containers: Containers<'n>,
    mut put: impl FnMut(ItemKey, MemberRow<'n>),
) {
    for &(container, kind) in containers.iter() {
        if kind == ItemKind::Struct {
            let key = member_key_of(checker_of(container), MemberKind::Ctor, "");
            put(key, MemberRow { container, kind: MemberKind::Ctor, name: "" });
        } else {
            each_member_key(catalog, container, &mut put);
        }
    }
}

fn member_index<'n, C: MemberCatalog<'n>>(
    catalog: C,
    containers: Containers<'n>,
    alloc: Alloc<'n>,
) -> MemberIndex<'n> {
    let count = u32::try_from(containers.len()).unwrap_or(u32::MAX);
    let mut rows = Map::new_in(alloc);
    index_members(catalog, containers, |key, row| match rows.get(&key) {
        Some(Some(first)) if *first != row => { rows.insert(key, None); }
        Some(_) => {}
        None => { rows.insert(key, Some(row)); }
    });
    MemberIndex { rows, containers: count }
}

fn shared_member_index<'n, C: MemberCatalog<'n>>(
    catalog: C,
    containers: Containers<'n>,
    alloc: blaze_own::SharedAlloc<'static>,
) -> super::shared::SharedMemberIndex {
    let count = u32::try_from(containers.len()).unwrap_or(u32::MAX);
    let mut ix = super::shared::SharedMemberIndex::new_in(count, alloc);
    index_members(catalog, containers, |key, row| ix.put(key, row.container, row.kind, row.name));
    ix
}

/// A body the search lowers: a free fn's (its library key), a member fn's (its checker key),
/// in the program's allocator.
type Chain<'n> = Vec<LowerTarget, Alloc<'n>>;

/// Intern paths in encounter order. Each edge retains the full target,
/// including the library key suffix that checker_of would truncate.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ChainEdge {
    Free(usize, LibKey),
    Member(usize, ItemKey),
}

fn first_chain(seen: &mut Map<ChainEdge, (usize, bool), Alloc<'_>>, chain: &[LowerTarget]) -> Option<bool> {
    let mut parent = 0;
    for (i, &target) in chain.iter().enumerate() {
        let edge = match target {
            LowerTarget::Free(lib) => ChainEdge::Free(parent, lib),
            LowerTarget::Member(key) => ChainEdge::Member(parent, key),
        };
        let next = seen.len() + 1;
        let (node, terminal) = seen.entry(edge).or_insert((next, false));
        if i + 1 == chain.len() {
            return Some(!core::mem::replace(terminal, true));
        }
        parent = *node;
    }
    None
}

fn local_member_text(
    sorted: &[(ItemKind, &str)], kind: ItemKind, name: Option<&str>,
) -> crate::front2::source::MemberWant {
    use crate::front2::source::MemberWant;
    if matches!(kind, ItemKind::Function | ItemKind::Const)
        && name.is_some_and(|n| sorted.binary_search(&(kind, n)).is_ok())
    {
        MemberWant::WithText
    } else {
        MemberWant::Skip
    }
}

/// A fn whose body holds items, read by text in the search: its library key, for a member its
/// container's library key and its own checker key, its text and its name.
#[derive(Clone, Copy)]
struct Searched<'n> {
    lib: LibKey,
    member: Option<(LibKey, ItemKey, MemberKind)>,
    text: &'n str,
    name: &'n str,
}

pub(super) type SharedIndex = std::sync::Arc<super::shared::SharedMemberIndex, blaze_own::SharedAlloc<'static>>;

// A shared row borrows its index's name buffer. Keep the index alive through filing.
enum SharedSearch<'n> {
    Loaded(MemberRow<'n>),
    Indexed(SharedIndex),
}

impl SharedSearch<'_> {
    fn get(&self, key: ItemKey) -> Option<Option<MemberRow<'_>>> {
        match self {
            Self::Loaded(row) => Some(Some(*row)),
            Self::Indexed(ix) => ix.get(key).map(|hit| {
                hit.map(|(container, kind, name)| MemberRow { container, kind, name })
            }),
        }
    }
}

/// Resolve a checker key's crate prefix without opening its records.
pub fn key_crate<'n, S: NamesSource<'n>>(names: S, key: ItemKey) -> Option<usize> {
    let mut whole = [0; 32];
    whole.get_mut(..16)?.copy_from_slice(&key.0.to_be_bytes());
    names.crate_of(LibKey(blaze_ids::ContentId(whole)))
}

impl<'n, S: PositionSource<'n>> LazyProgram<'n, S> {
    fn known_key(&self, key: ItemKey) -> bool {
        self.front.keys.origin(key).is_some() || self.front.keys.library_in(self.front.names, key).is_some()
    }

    /// Hints the cold lookup of a body-local item `key` (`LibKey::INNER` set) by lowering each
    /// hinted enclosing body in `enclosers` (outermost first) until `key` is filed in
    /// `self.front.keys`. Used by parallel `CodePool` workers (and partial-warm serial runs)
    /// when a macro-generated local fn (e.g. `const_eval_select!` -> `is_null::runtime`) was
    /// declared by a caller compiled on another worker or loaded from CAS, filing `key` in O(1)
    /// without scanning every body in the crate.
    ///
    /// A hint that cannot be located or does not file `key` is ignored so the caller falls
    /// through cleanly to [`LazyProgram::locate`].
    pub(crate) fn prepare_local(&mut self, key: ItemKey, enclosers: &[ItemKey]) {
        if !super::shared::is_body_local(key) {
            return;
        }
        for &encloser in enclosers {
            if self.known_key(key) {
                return;
            }
            if self.store.locals.body(encloser).is_some() {
                continue;
            }
            if self.locate(encloser).is_err() {
                continue;
            }
            let target = if let Some(lib) = self.front.keys.library_in(self.front.names, encloser) {
                LowerTarget::Free(lib)
            } else if matches!(self.front.keys.origin(encloser), Some(crate::front2::keys::Origin::Member { kind: MemberKind::Fn | MemberKind::Const, .. })) {
                LowerTarget::Member(encloser)
            } else {
                continue;
            };
            let _ = self.lower_chain(key, &[target]);
        }
    }

    /// Test-only accessor for verifying whether `key` has a filed `Origin` in `self.front.keys`.
    #[cfg(test)]
    pub(crate) fn debug_origin(&self, key: ItemKey) -> Option<&crate::front2::keys::Origin> {
        self.front.keys.origin(key)
    }

    /// Files `Origin::Member` (and its container's `Origin::Item`) for an unfiled member key
    /// under `&self` so `LazyProgram::resolve` never calls `resolve_instance` on an unfiled trait
    /// method key (where `BodyWorld::assoc_parent_once` would return `Ok(None)` and silently
    /// resolve a trait method with a default body—such as `core::ops::Drop::drop`—to itself
    /// instead of selecting the ADT's `impl Drop`).
    pub(super) fn ensure_member_origin(&self, key: ItemKey) -> Result<(), LazyRefusal> {
        if self.known_key(key) {
            return Ok(());
        }
        let names = self.front.names;
        let Some(krate) = key_crate(names, key) else {
            return Ok(());
        };
        if let Some(search) = self.shared_search(key, krate) {
            let hit = search?;
            if let Some(found) = hit.get(key) {
                return self.file_indexed_member(key, krate, found);
            }
            return Ok(());
        }
        if !self.member_rows.borrow().contains_key(&krate) {
            if let Some(found) = self.probe_fast_member(key, krate) {
                return self.file_indexed_member(key, krate, found);
            }
            self.member_index(krate)?;
        }
        // A complete index answers negative probes too (closures, anonymous items).
        let found = self.member_rows.borrow().get(&krate).and_then(|ix| ix.rows.get(&key).copied());
        if let Some(row) = found {
            self.file_indexed_member(key, krate, row)?;
        }
        Ok(())
    }

    fn file_indexed_member(&self, key: ItemKey, krate: usize, found: Option<MemberRow<'_>>) -> Result<(), LazyRefusal> {
        let row = found.ok_or_else(|| LazyRefusal::NotFound {
            key, krate: self.crate_shown(krate), searched: Box::from("two members of its crate are keyed alike (rule 21)"),
        })?;
        row.file(&self.front.keys, key)
    }

    /// Files `key` in the key map from the records (module docs), or refuses naming what was
    /// searched. `Ok` when the key map already knows it or the names source finds its row.
    pub(super) fn locate(&mut self, key: ItemKey) -> Result<(), LazyRefusal> {
        if self.known_key(key) {
            return Ok(());
        }
        let names = self.front.names;
        let Some(krate) = key_crate(names, key) else {
            return Err(LazyRefusal::NotFound { key, krate: Box::from("no crate of the program"), searched: Box::from("its key's crate prefix is no crate's of the program") });
        };
        let (members, containers) = if let Some(search) = self.shared_search(key, krate) {
            let search = search?;
            match search {
                SharedSearch::Loaded(row) => return row.file(&self.front.keys, key),
                SharedSearch::Indexed(ref ix) => {
                    if let Some(found) = search.get(key) {
                        return self.file_indexed_member(key, krate, found);
                    }
                    (ix.len(), ix.containers)
                }
            }
        } else {
            if !self.member_rows.borrow().contains_key(&krate) {
                if let Some(found) = self.probe_fast_member(key, krate) {
                    return self.file_indexed_member(key, krate, found);
                }
            }
            let containers = self.member_index(krate)?;
            let cache = self.member_rows.borrow();
            let ix = cache.get(&krate).ok_or_else(|| self.unlisted_crate(krate))?;
            if let Some(found) = ix.rows.get(&key) {
                return self.file_indexed_member(key, krate, *found);
            }
            (ix.rows.len(), containers)
        };
        // A member's eighth byte is a hash byte. Only check the inner bit after ruling it out.
        let rows = format!("its item, module and variant rows; the {members} members' keys of its {containers} traits, impls and tuple or unit structs");
        if !super::shared::is_body_local(key) {
            return Err(LazyRefusal::NotFound { key, krate: self.crate_shown(krate), searched: format!("{rows}; not an item declared in a body (its key's inner bit is clear)").into_boxed_str() });
        }
        self.locate_local(key, krate, &rows)
    }

    fn unlisted_crate(&self, krate: usize) -> LazyRefusal {
        LazyRefusal::Unanswered { question: "each_item", item: self.crate_shown(krate) }
    }

    /// An existing complete index is decisive. Otherwise try lang and loaded containers
    /// before asking a single worker to enumerate the crate.
    fn shared_search(&self, key: ItemKey, krate: usize) -> Option<Result<SharedSearch<'n>, LazyRefusal>> {
        if let Some(ix) = self.shared_members.borrow().get(&krate) {
            return Some(Ok(SharedSearch::Indexed(ix.clone())));
        }
        let shared = self.shared()?;
        let names = self.front.names;
        let crate_key = names.crate_key(krate)?;
        if let Some(ix) = shared.get_crate_members(crate_key) {
            self.shared_members.borrow_mut().insert(krate, ix.clone());
            return Some(Ok(SharedSearch::Indexed(ix)));
        }
        let lang = if let Some(lang) = shared.get_lang_members(crate_key) {
            lang
        } else {
            let containers = lang_containers(names, krate, self.alloc);
            let index = shared_member_index(names, containers, shared.alloc());
            if self.names_failed() {
                return Some(Err(self.unlisted_crate(krate)));
            }
            shared.put_lang_members(crate_key, index)
        };
        if lang.get(key).is_some() {
            return Some(Ok(SharedSearch::Indexed(lang)));
        }
        if let Some(row) = self.probe_loaded_containers(key) {
            return Some(Ok(SharedSearch::Loaded(row)));
        }
        Some(self.full_index(&shared, krate, crate_key).map(SharedSearch::Indexed))
    }

    // A record reader can report a partial enumeration through its log even
    // when the outer iterator reached the end. Never share that partial index.
    pub(super) fn names_failed(&self) -> bool {
        self.front.names.obligation_records().is_some_and(|records| !records.log().is_empty())
    }

    fn full_index(&self, shared: &SharedLazyFront, krate: usize, crate_key: blaze_id::CrateItemKey) -> Result<SharedIndex, LazyRefusal> {
        let names = self.front.names;
        let alloc = self.alloc;
        if let Some(ix) = self.shared_members.borrow().get(&krate) {
            return Ok(ix.clone());
        }
        let ix = shared.get_or_build_crate_members(crate_key, || {
            let containers = crate_containers(names, krate, alloc).ok_or(())?;
            let index = shared_member_index(names, containers, shared.alloc());
            if self.names_failed() { return Err(()); }
            Ok(index)
        }).map_err(|()| self.unlisted_crate(krate))?;
        self.shared_members.borrow_mut().insert(krate, ix.clone());
        Ok(ix)
    }

    pub(super) fn shared_crate_member_index(&self, krate: usize) -> Result<Option<SharedIndex>, LazyRefusal> {
        let Some(shared) = self.shared() else { return Ok(None) };
        let Some(crate_key) = self.front.names.crate_key(krate) else { return Ok(None) };
        self.full_index(&shared, krate, crate_key).map(Some)
    }

    /// Probes already-loaded `store.maps.traits` / `store.impls` matching `key`'s crate prefix.
    fn probe_loaded_containers(&self, key: ItemKey) -> Option<MemberRow<'n>> {
        let names = self.front.names;
        // Bound speculative work before committing to the complete index.
        if self.store.maps.traits.len().saturating_add(self.store.impls.len()) > 32 {
            return None;
        }
        let key_bytes = key.0.to_be_bytes();
        let prefix = key_bytes.get(..8)?;
        let mut traits = Vec::new_in(self.alloc);
        traits.extend(self.store.maps.traits.iter().map(|(&key, _)| key));
        traits.sort_unstable();
        for trait_lib in traits {
            if trait_lib.0.0.get(..8) == Some(prefix) {
                if let Some(row) = probe_container_member(names, trait_lib, key) {
                    return Some(row);
                }
            }
        }
        let mut impls = Vec::new_in(self.alloc);
        impls.extend(self.store.impls.iter().map(|(&key, _)| key));
        impls.sort_unstable();
        for impl_ck in impls {
            let impl_bytes = impl_ck.0.to_be_bytes();
            if impl_bytes.get(..8) == Some(prefix) {
                let lib = self.front.keys.library_in(names, impl_ck);
                if let Some(row) = lib.and_then(|k| probe_container_member(names, k, key)) {
                    return Some(row);
                }
            }
        }
        None
    }

    /// Probes targeted containers in `krate` (`#[lang]` items cached once per crate, plus already
    /// loaded `store.maps.traits` / `store.impls` matching `key`'s crate prefix) using
    /// `MemberWant::NameOnly` so common `core`/`std` members like `PartialEq::eq` resolve without
    /// scanning all ~5k containers in `core`.
    fn probe_fast_member(&self, key: ItemKey, krate: usize) -> Option<Option<MemberRow<'n>>> {
        let names = self.front.names;
        if !self.lang_member_rows.borrow().contains_key(&krate) {
            let ix = member_index(names, lang_containers(names, krate, self.alloc), self.alloc);
            self.lang_member_rows.borrow_mut().insert(krate, ix);
        }
        if let Some(found) = self.lang_member_rows.borrow().get(&krate).and_then(|ix| ix.rows.get(&key).copied()) {
            return Some(found);
        }
        self.probe_loaded_containers(key).map(Some)
    }

    /// Crate `krate` as a refusal shows it: its index and its key.
    fn crate_shown(&self, krate: usize) -> Box<str> {
        match self.front.names.crate_key(krate) {
            Some(k) => format!("crate {krate} ({k:x})"),
            None => format!("crate {krate}"),
        }
        .into_boxed_str()
    }

    /// The member index of `krate`, made once: each trait's and impl's members keyed as their
    /// container's head files them (heads.rs: a fn, const or type by its name), and each tuple
    /// or unit struct's constructor (`MemberKind::Ctor`, named ""). Uses `MemberWant::NameOnly`
    /// so zero source files are opened or outlined. Returns how many containers were read.
    pub(super) fn member_index(&self, krate: usize) -> Result<u32, LazyRefusal> {
        if let Some(ix) = self.member_rows.borrow().get(&krate) {
            return Ok(ix.containers);
        }
        let names = self.front.names;
        let Some(containers) = crate_containers(names, krate, self.alloc) else {
            return Err(self.unlisted_crate(krate));
        };
        let ix = member_index(names, containers, self.alloc);
        if self.names_failed() {
            return Err(self.unlisted_crate(krate));
        }
        let n = ix.containers;
        self.member_rows.borrow_mut().insert(krate, ix);
        Ok(n)
    }

    /// Builds `krate`'s [`LocalIndex`] once on the first unhinted `locate_local` miss: scans
    /// every fn in `krate` with `body_holds_items == true`, derives every text-keyable local item's
    /// lowering chain into `by_key`, and records any `Unkeyed::AfterCall` chains for one-time
    /// demand lowering.
    fn ensure_local_index(&mut self, key: ItemKey, krate: usize, rows: &str) -> Result<(), LazyRefusal> {
        if self.local_rows.contains_key(&krate) {
            return Ok(());
        }
        let names = self.front.names;
        let alloc = self.alloc;
        let (Some(crate_key), Some(edition), Some(atoms)) = (names.crate_key(krate), names.edition_of(krate), names.cfg_atoms(krate)) else {
            return Err(LazyRefusal::Unanswered { question: "crate_key, edition_of, cfg_atoms", item: self.crate_shown(krate) });
        };
        // The crate's fns, consts and statics whose body holds items, free and members, in key order.
        let mut tops = Covariant::new(CapVec::new(), alloc);
        let mut containers = Covariant::new(CapVec::new(), alloc);
        let mut unread = 0u32;
        let listed = names.each_item(krate, &mut |lib, _module| match names.kind_of_item(lib) {
            Some(ItemKind::Function | ItemKind::Const | ItemKind::Static) => {
                if matches!(
                    names.detail_of(lib),
                    Some(
                        ItemDetail::Fn { body_holds_items: true }
                            | ItemDetail::Const { body_holds_items: true }
                            | ItemDetail::Static { body_holds_items: true }
                    )
                ) {
                    match names.text_of(lib) {
                        Some(it) => with alloc = alloc { tops.push(Searched { lib, member: None, text: it.text, name: it.name.unwrap_or("_") }) },
                        None => unread += 1,
                    }
                }
            }
            Some(ItemKind::Trait | ItemKind::Impl) => with alloc = alloc { containers.push(lib) },
            Some(ItemKind::Struct | ItemKind::Enum | ItemKind::Union
            | ItemKind::TypeAlias | ItemKind::Module | ItemKind::MacroRules | ItemKind::Use
            | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::Macro2
            | ItemKind::TraitAlias | ItemKind::ExternBlock | ItemKind::MacroCall
            | ItemKind::Error | ItemKind::Unhandled) | None => {}
        });
        if !listed {
            return Err(self.unlisted_crate(krate));
        }
        let mut matching_names = Covariant::new(CapVec::new(), alloc);
        for &container in containers.iter() {
            matching_names.clear();
            names.each_member_matching(
                container,
                &mut |kind, mname| {
                    if matches!(kind, ItemKind::Function | ItemKind::Const) && mname.is_some() {
                        crate::front2::source::MemberWant::NameOnly
                    } else {
                        crate::front2::source::MemberWant::Skip
                    }
                },
                &mut |m| {
                    if !m.body_holds_items {
                        return;
                    }
                    if let Some(name) = m.name {
                        with alloc = alloc { matching_names.push((m.kind, name)); }
                    }
                },
            );
            if matching_names.is_empty() {
                continue;
            }
            matching_names.as_mut_slice().sort_unstable();
            names.each_member_matching(
                container,
                &mut |kind, mname| local_member_text(matching_names.as_slice(), kind, mname),
                &mut |m| {
                    if !m.body_holds_items {
                        return;
                    }
                    if let (Some(mkind @ (MemberKind::Fn | MemberKind::Const)), Some(name)) = (member_kind(m.kind), m.name) {
                        let mk = member_key_of(checker_of(container), mkind, name);
                        names.read_member_body(m.key, m.written_by);
                        with alloc = alloc { tops.push(Searched { lib: m.key, member: Some((container, mk, mkind)), text: m.text, name }); }
                    }
                },
            );
        }
        if unread > 0 {
            return Err(LazyRefusal::Unanswered { question: "text_of", item: format!("{unread} fns of {} whose bodies hold items", self.crate_shown(krate)).into_boxed_str() });
        }
        let verification = names.verification_enabled(krate);
        let reading = Reading { edition, atoms, cfg_version: names.has_feature(krate, "cfg_version").unwrap_or(false), alloc };
        // A member iterator can finish after logging a row or text read failure.
        // Do not cache a partial walk as a definitive miss.
        if self.names_failed() {
            return Err(LazyRefusal::Unanswered { question: "local item records", item: self.crate_shown(krate) });
        }
        let mut by_key: Map<ItemKey, LocalEntry<'n>, Alloc<'n>> = Map::new_in(alloc);
        let mut after_call: Vec<LocalEntry<'n>, Alloc<'n>> = Vec::new_in(alloc);
        let mut seen_chains = Map::new_in(alloc);
        let mut read = 0usize;
        for &Searched { lib, member, text, name } in tops.iter() {
            read += 1;
            if read > MOST_SEARCHED {
                return Err(LazyRefusal::NotFound { key, krate: self.crate_shown(krate), searched: format!("{rows}; more fns whose bodies hold items than the most one search reads ({MOST_SEARCHED})").into_boxed_str() });
            }
            let top = Top { text, name, library: Some((crate_key, lib)) };
            let top_body = member.map(|(container, mk, _)| (container, mk));
            let walked = walk_every_with_verification(top, top_body, reading, verification).map_err(|r| LazyRefusal::Head { item: self.refused_shown(checker_of(lib)), why: format!("the items declared in its body did not read: {r}").into_boxed_str() })?;
            let first: LowerTarget = match member {
                Some((_, mk, _)) => LowerTarget::Member(mk),
                None => LowerTarget::Free(lib),
            };
            let member_row = member.map(|(container, mk, mkind)| (mk, MemberRow { container, kind: mkind, name }));
            // The chain of bodies down to the encloser `within`: `Ok(None)` when an encloser on
            // it has no key of its own (`Unkeyed`: a block module's container, or one after a
            // statement macro call, whose locals are reached by their own route below); a
            // walk that could not read the line is the walk's refusal, never "not indexed".
            let chain_of = |within: u32| -> Result<Option<Chain<'n>>, LazyRefusal> {
                let keys = match walked.chain_to(within, alloc) {
                    Ok(Ok(keys)) => keys,
                    Ok(Err(_unkeyed)) => return Ok(None),
                    Err(r) => {
                        return Err(LazyRefusal::Head { item: self.refused_shown(checker_of(lib)), why: format!("the chain to an item declared in its body did not read: {r}").into_boxed_str() });
                    }
                };
                let mut c: Chain<'n> = Vec::new_in(alloc);
                c.push(first);
                c.extend(keys.iter().skip(1).map(|&k| LowerTarget::Free(k)));
                Ok(Some(c))
            };
            for l in walked.locals.iter() {
                match l.key {
                    Ok(k) => {
                        let ck = checker_of(k);
                        if !by_key.contains_key(&ck) {
                            if let Some(chain) = chain_of(l.within)? {
                                by_key.insert(ck, LocalEntry { member: member_row, chain });
                            }
                        }
                    }
                    Err(Unkeyed::AfterCall) => {
                        if let Some(chain) = chain_of(l.within)? {
                            let fresh = first_chain(&mut seen_chains, &chain).ok_or_else(|| LazyRefusal::Head {
                                item: self.refused_shown(checker_of(lib)),
                                why: "an after-call chain lacks its outermost body".into(),
                            })?;
                            if fresh {
                                after_call.push(LocalEntry { member: member_row, chain });
                            }
                        }
                    }
                    // Declared in a module, impl or trait written in a block: its key is the
                    // names library's block module's item, located as a module item is, never
                    // through a body's local index.
                    Err(Unkeyed::InContainer) => {}
                    // The walk was given this top's library key (`Top::library` above), so no
                    // local of it is unkeyed for want of one.
                    Err(Unkeyed::NoLibrary) => {
                        return Err(LazyRefusal::Head { item: self.refused_shown(checker_of(lib)), why: Box::from("an item declared in its body was walked without its library key, which the walk was given") });
                    }
                }
            }
        }
        self.local_rows.insert(krate, LocalIndex { by_key, after_call, after_call_next: 0, nested_queue: Vec::new_in(alloc), read });
        Ok(())
    }

    /// An item declared in a body: the start's chain, else the crate's cached [`LocalIndex`]
    /// (built once per crate), by text, else by lowering any unlowered `AfterCall` bodies.
    fn locate_local(&mut self, key: ItemKey, krate: usize, rows: &str) -> Result<(), LazyRefusal> {
        let names = self.front.names;
        let alloc = self.alloc;
        // The process's start, declared in a body: its chain by the start rule.
        if let Some(Entry2::Hosted(lib) | Entry2::CMain(lib)) = self.start {
            if checker_of(lib) == key {
                let chain = crate::front2::nested_exports::enclosing_bodies(names, alloc, lib).map_err(|r| LazyRefusal::Row { function: self.refused_shown(key), refusal: Box::new(r) })?;
                let mut targets: Chain<'n> = Vec::new_in(alloc);
                targets.extend(chain.iter().map(|&k| LowerTarget::Free(k)));
                return self.lower_chain(key, &targets).and_then(|()| self.filed_local(key, krate, "the start rule's chain of the bodies around the process's exported start"));
            }
        }
        self.ensure_local_index(key, krate, rows)?;
        if let Some(entry) = self.local_rows.get(&krate).and_then(|ix| ix.by_key.get(&key)).cloned() {
            if let Some((mk, mrow)) = entry.member {
                mrow.file(&self.front.keys, mk)?;
            }
            return self.lower_chain(key, &entry.chain).and_then(|()| self.filed_local(key, krate, "the chain its body's text derives"));
        }
        if self.front.keys.local_kind(key).is_some() {
            return Ok(());
        }
        // By lowering: advance through any not-yet-lowered `AfterCall` chains in `krate`, then
        // any nested local fn chains they produce; each chain is lowered at most once per crate.
        let mut lowered = 0usize;
        let read = self.local_rows.get(&krate).map_or(0, |ix| ix.read);
        loop {
            let next_work: Option<(Option<(ItemKey, MemberRow<'n>)>, Chain<'n>)> = {
                let Some(ix) = self.local_rows.get_mut(&krate) else { break };
                if let Some(chain) = ix.nested_queue.pop() {
                    Some((None, chain))
                } else if let Some(entry) = ix.after_call.get(ix.after_call_next).cloned() {
                    ix.after_call_next += 1;
                    Some((entry.member, entry.chain))
                } else {
                    None
                }
            };
            let Some((member_row, chain)) = next_work else { break };
            lowered += chain.len();
            if lowered > MOST_SEARCHED {
                return Err(LazyRefusal::NotFound { key, krate: self.crate_shown(krate), searched: format!("{rows}; more bodies than the most one search lowers ({MOST_SEARCHED})").into_boxed_str() });
            }
            if let Some((mk, mrow)) = member_row {
                mrow.file(&self.front.keys, mk)?;
            }
            if self.lower_chain(key, &chain).is_err() {
                continue;
            }
            // The fns its lowering kept that hold items of their own: queue for later if needed.
            if let Some(&last) = chain.last() {
                let owner = match last {
                    LowerTarget::Free(k) => checker_of(k),
                    LowerTarget::Member(k) => k,
                };
                if let (Some(body), Some(ix)) = (self.store.locals.body(owner), self.local_rows.get_mut(&krate)) {
                    for row in body.rows.iter().filter(|r| {
                        matches!(
                            r.kind,
                            crate::front2::locals::LocalKind::Fn
                                | crate::front2::locals::LocalKind::Const
                                | crate::front2::locals::LocalKind::Static
                        )
                    }) {
                        let mut next = chain.clone();
                        next.push(LowerTarget::Free(row.key));
                        ix.nested_queue.push(next);
                    }
                }
            }
            if self.front.keys.local_kind(key).is_some() {
                return Ok(());
            }
        }
        Err(LazyRefusal::NotFound {
            key,
            krate: self.crate_shown(krate),
            searched: format!("{rows}; the items declared in its {read} fns whose bodies hold items, by text, and {lowered} bodies lowered").into_boxed_str(),
        })
    }

    /// Each body of `chain` lowered, outermost first: what files its local items (locals.rs
    /// `Locals::keep`, run by the lowering) and makes the heads the next one reads.
    fn lower_chain(&mut self, key: ItemKey, chain: &[LowerTarget]) -> Result<(), LazyRefusal> {
        let prepared = self.prepared;
        for &target in chain.iter() {
            let owner = match target {
                LowerTarget::Free(k) => checker_of(k),
                LowerTarget::Member(k) => k,
            };
            if self.store.locals.body(owner).is_some() {
                continue;
            }
            let lowered = {
                let mut r = self.records(true);
                lower_made(&mut r, prepared, target).map(drop)
            };
            lowered.map_err(|error| LazyRefusal::Lower { function: format!("{} (lowered to find the item {:032x} declared in it)", self.shown(owner), key.0).into_boxed_str(), error })?;
        }
        Ok(())
    }

    /// `key` filed after its chain was lowered, or refused: the chain's derivation and the
    /// lowering's disagree.
    fn filed_local(&self, key: ItemKey, krate: usize, how: &str) -> Result<(), LazyRefusal> {
        match self.front.keys.local_kind(key) {
            Some(_) => Ok(()),
            None => Err(LazyRefusal::NotFound { key, krate: self.crate_shown(krate), searched: format!("{how} was lowered and filed no local item under its key").into_boxed_str() }),
        }
    }
}

#[cfg(test)]
mod locate_tests {
    use super::{
        Box, ItemKind, Keys, LazyRefusal, LibKey, LowerTarget, Map, MemberCatalog, MemberKind, MemberRow,
        checker_of, crate_containers, first_chain, lang_containers, local_member_text, member_index,
        member_key_of, probe_container_member,
    };
    use core::cell::Cell;

    #[test]
    fn after_call_keeps_the_first_occurrence_of_each_exact_chain() {
        let free = LibKey(blaze_ids::ContentId([1; 32]));
        let mut same_prefix = free;
        same_prefix.0.0[31] = 2;
        let a = LowerTarget::Free(free);
        let b = LowerTarget::Free(same_prefix);
        let member = LowerTarget::Member(checker_of(free));
        let paths: &[&[LowerTarget]] = &[
            &[a, b], &[a], &[member, b], &[b], &[a, b], &[b, b], &[a], &[a, b, b], &[member, b],
        ];
        let mut seen = Map::new_in(blaze_own::testing::heap().alloc());
        for (at, &path) in paths.iter().enumerate() {
            assert_eq!(first_chain(&mut seen, path), Some(!paths[..at].contains(&path)));
        }
        assert_eq!(first_chain(&mut seen, &[]), None);
    }

    #[test]
    fn local_member_text_matches_both_kind_and_name() {
        use crate::front2::source::MemberWant;
        let mut names = [(ItemKind::Const, "z"), (ItemKind::Function, "b"), (ItemKind::Function, "b")];
        names.sort_unstable();
        assert_eq!(local_member_text(&names, ItemKind::Function, Some("b")), MemberWant::WithText);
        assert_eq!(local_member_text(&names, ItemKind::Const, Some("z")), MemberWant::WithText);
        assert_eq!(local_member_text(&names, ItemKind::Const, Some("b")), MemberWant::Skip);
        assert_eq!(local_member_text(&names, ItemKind::Function, None), MemberWant::Skip);
    }

    #[test]
    fn derived_member_keys_file_the_container_and_refuse_clashes() {
        let alloc = blaze_own::testing::heap().alloc();
        let keys = Keys::new_in(alloc);
        let container = LibKey(blaze_ids::ContentId([3; 32]));
        let row = MemberRow { container, kind: MemberKind::Fn, name: "method" };
        let key = member_key_of(checker_of(container), row.kind, row.name);
        crate::must_ok(row.file(&keys, key), "file derived member");
        assert_eq!(keys.filed_member(checker_of(container), row.kind, row.name), Some(key));
        assert_eq!(keys.origin(key), Some(&crate::front2::keys::Origin::Member {
            container: checker_of(container), kind: row.kind, name: Box::from(row.name),
        }));
        assert_eq!(keys.origin(checker_of(container)), Some(&crate::front2::keys::Origin::Item(container)));

        let conflict = Keys::new_in(alloc);
        let mut other = container;
        other.0.0[..16].copy_from_slice(&key.0.to_be_bytes());
        crate::must_ok(conflict.item(other), "file colliding item");
        assert!(matches!(row.file(&conflict, key), Err(LazyRefusal::Head { .. })));
    }

    struct SpyMember {
        key: LibKey,
        kind: ItemKind,
        name: Option<&'static str>,
    }

    struct SpyContainer {
        lib: LibKey,
        kind: ItemKind,
        lang: Option<&'static str>,
        ctor: bool,
        members: &'static [SpyMember],
    }

    struct SpyCatalog<'a> {
        containers: &'a [SpyContainer],
        each_item_calls: Cell<usize>,
        name_only_calls: Cell<usize>,
        with_text_calls: Cell<usize>,
        skip_calls: Cell<usize>,
    }

    impl<'a> SpyCatalog<'a> {
        fn new(containers: &'a [SpyContainer]) -> Self {
            Self {
                containers,
                each_item_calls: Cell::new(0),
                name_only_calls: Cell::new(0),
                with_text_calls: Cell::new(0),
                skip_calls: Cell::new(0),
            }
        }
    }

    impl MemberCatalog<'static> for &SpyCatalog<'_> {
        fn catalog_each_lang(self, _krate: usize, each: &mut dyn FnMut(&'static str, LibKey)) {
            for c in self.containers {
                if let Some(lang) = c.lang {
                    each(lang, c.lib);
                }
            }
        }

        fn catalog_each_item_kind(self, _krate: usize, each: &mut dyn FnMut(LibKey, ItemKind, bool)) -> bool {
            self.each_item_calls.set(self.each_item_calls.get() + 1);
            for c in self.containers {
                each(c.lib, c.kind, c.ctor);
            }
            true
        }

        fn catalog_kind_of_item(self, key: LibKey) -> Option<ItemKind> {
            self.containers.iter().find(|c| c.lib == key).map(|c| c.kind)
        }

        fn catalog_is_ctor(self, key: LibKey) -> bool {
            self.containers.iter().find(|c| c.lib == key).is_some_and(|c| c.ctor)
        }

        fn catalog_each_member_matching(
            self,
            owner: LibKey,
            want: &mut dyn FnMut(ItemKind, Option<&'static str>) -> crate::front2::source::MemberWant,
            each: &mut dyn FnMut(crate::front2::source::MemberOf<'static>),
        ) -> bool {
            let Some(c) = self.containers.iter().find(|c| c.lib == owner) else {
                return false;
            };
            for m in c.members {
                match want(m.kind, m.name) {
                    crate::front2::source::MemberWant::Skip => {
                        self.skip_calls.set(self.skip_calls.get() + 1);
                    }
                    crate::front2::source::MemberWant::NameOnly => {
                        self.name_only_calls.set(self.name_only_calls.get() + 1);
                        each(crate::front2::source::MemberOf {
                            key: m.key,
                            name: m.name,
                            item: blaze_surface::ItemIndex(0),
                            kind: m.kind,
                            body_holds_items: false,
                            detail: None,
                            text: "",
                            written_by: None,
                        });
                    }
                    crate::front2::source::MemberWant::WithText => {
                        self.with_text_calls.set(self.with_text_calls.get() + 1);
                        each(crate::front2::source::MemberOf {
                            key: m.key,
                            name: m.name,
                            item: blaze_surface::ItemIndex(0),
                            kind: m.kind,
                            body_holds_items: false,
                            detail: None,
                            text: "fn dummy() {}",
                            written_by: None,
                        });
                    }
                }
            }
            true
        }
    }

    #[test]
    fn member_lookup_uses_name_only_and_lang_fast_path_skips_each_item() -> Result<(), &'static str> {
        const EQ_MEMBERS: [SpyMember; 2] = [
            SpyMember { key: LibKey(blaze_ids::ContentId([0x41; 32])), kind: ItemKind::Function, name: Some("eq") },
            SpyMember { key: LibKey(blaze_ids::ContentId([0x42; 32])), kind: ItemKind::MacroCall, name: None },
        ];
        const IMPL_MEMBERS: [SpyMember; 1] = [
            SpyMember { key: LibKey(blaze_ids::ContentId([0x43; 32])), kind: ItemKind::Function, name: Some("push") },
        ];
        let partial_eq = LibKey(blaze_ids::ContentId([0x11; 32]));
        let other_impl = LibKey(blaze_ids::ContentId([0x22; 32]));
        let tuple_struct = LibKey(blaze_ids::ContentId([0x33; 32]));
        let containers = [
            SpyContainer { lib: partial_eq, kind: ItemKind::Trait, lang: Some("eq"), ctor: false, members: &EQ_MEMBERS },
            SpyContainer { lib: other_impl, kind: ItemKind::Impl, lang: None, ctor: false, members: &IMPL_MEMBERS },
            SpyContainer { lib: tuple_struct, kind: ItemKind::Struct, lang: None, ctor: true, members: &[] },
        ];
        let spy = SpyCatalog::new(&containers);
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Targeted lang fast path resolves `PartialEq::eq` with 0 `each_item` calls and 0 `WithText` calls!
        let lang_ix = member_index(&spy, lang_containers(&spy, 0, alloc), alloc);
        let eq_key = member_key_of(checker_of(partial_eq), MemberKind::Fn, "eq");
        assert_eq!(
            lang_ix.rows.get(&eq_key).copied().flatten(),
            Some(MemberRow { container: partial_eq, kind: MemberKind::Fn, name: "eq" }),
        );
        assert_eq!(spy.each_item_calls.get(), 0, "lang fast path must never scan all crate items");
        assert_eq!(spy.with_text_calls.get(), 0, "member indexing must never request WithText");
        assert_eq!(spy.name_only_calls.get(), 1, "only the fn member is read as NameOnly");
        assert_eq!(spy.skip_calls.get(), 1, "MacroCall member is skipped without reading");

        // 2. Single-container probe finds non-lang impl method with 0 `each_item` and 0 `WithText`.
        let push_key = member_key_of(checker_of(other_impl), MemberKind::Fn, "push");
        assert_eq!(
            probe_container_member(&spy, other_impl, push_key),
            Some(MemberRow { container: other_impl, kind: MemberKind::Fn, name: "push" }),
        );
        assert_eq!(spy.each_item_calls.get(), 0);
        assert_eq!(spy.with_text_calls.get(), 0);

        // 3. Full crate fallback also uses NameOnly (0 WithText) and indexes tuple struct ctors.
        let full_ix = member_index(&spy, crate_containers(&spy, 0, alloc).ok_or("missing crate containers")?, alloc);
        assert_eq!(spy.each_item_calls.get(), 1);
        assert_eq!(spy.with_text_calls.get(), 0, "full crate member_index must never read source text");
        let ctor_key = member_key_of(checker_of(tuple_struct), MemberKind::Ctor, "");
        assert_eq!(
            full_ix.rows.get(&ctor_key).copied().flatten(),
            Some(MemberRow { container: tuple_struct, kind: MemberKind::Ctor, name: "" }),
        );
        assert_eq!(
            full_ix.rows.get(&push_key).copied().flatten(),
            Some(MemberRow { container: other_impl, kind: MemberKind::Fn, name: "push" }),
        );
        Ok(())
    }
}
