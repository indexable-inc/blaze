//! The program's impl and lang-item indexes, built once from the names library's per-crate
//! tables (`tables.impls`: every impl of a crate, `tables.langs`: every `#[lang]` item), never
//! by scanning texts (rule 30: the library found them; this only gathers them across crates).
//!
//! An impl's header is lowered when selection first asks for its trait or self shape
//! (`items.rs`); here an impl is only its crate, its key and its module.

use core::borrow::Borrow;
use core::hash::{Hash, Hasher};

use blaze_hash::cap::{Entry, Map};
use blaze_id::ItemKey as LibKey;
use blaze_mem::Frame;
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_scope::resolve::Names;

use super::linked::Linked;
use crate::guarded::{Covariant, dedup_sorted};

/// One impl of the program's crates.
#[derive(Clone, Copy, Debug)]
pub struct ImplAt<'n> {
    pub krate: usize,
    pub key: LibKey,
    pub module: LibKey,
    /// The header's text as the library read it (`impl<T> Tr for S<T>`), for messages.
    pub header: &'n str,
}

/// A lang item declared twice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LangTwice {
    pub name: std::string::String,
    pub first: LibKey,
    pub second: LibKey,
    /// Each declaring crate's name and root file (rule 19: the refusal names both).
    pub crates: [(std::string::String, std::string::String); 2],
}

impl core::fmt::Display for LangTwice {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let [(a, a_root), (b, b_root)] = &self.crates;
        write!(f, "the lang item `{}` is declared twice: {:x} (crate `{a}`, {a_root}) and {:x} (crate `{b}`, {b_root})", self.name, self.first, self.second)
    }
}

/// The lang items by name, and the deterministic reverse map by key (for O(1) `lang_name_of`).
fn keys_of<'n>(found: &Map<&'n str, (LibKey, usize)>, scope: Covariant<'n, Vec<usize>>) -> IndexOwned<'n>
using alloc: Alloc<'n>
{
    let mut langs = Covariant::new(Map::with_capacity(found.len()), alloc);
    let mut lang_by_key = Covariant::new(Map::with_capacity(found.len()), alloc);
    for (&name, &(key, _)) in found.iter() {
        langs.insert(name, key);
        // Aliases use the lexicographically smallest name, regardless of iteration order.
        lang_by_key.entry(key).and_modify(|prev| {
            if name < *prev {
                *prev = name;
            }
        }).or_insert(name);
    }
    IndexOwned { langs, lang_by_key, scope }
}

fn copy_scope<'a>(scope: &[usize]) -> Covariant<'a, Vec<usize>> using alloc: Alloc<'a> {
    let mut copy = Covariant::new(Vec::from_slice(scope), alloc);
    copy.sort_unstable();
    dedup_sorted(&mut copy);
    copy
}

/// Collects every `#[lang]` item declared by `lang_crates`, skipping proc-macro units.
fn collect_source_langs<'n, 'a, S: super::source::NamesSource<'n>>(
    names: S,
    lang_crates: &[usize],
) -> Result<Covariant<'a, Map<&'n str, (LibKey, usize)>>, LangTwice>
using alloc: Alloc<'a>
{
    let mut langs = Covariant::new(Map::new(), alloc);
    let mut twice: Option<LangTwice> = None;
    // A source of names by records holds no crate's name: its crate key and index name it.
    let named = |krate: usize| (std::format!("{:?}", names.crate_key(krate)), std::format!("crate {krate} of the records"));
    for &krate in lang_crates {
        if names.proc_macro(krate) == Some(true) {
            continue;
        }
        names.each_lang(krate, &mut |name, key| match langs.get().0.get(name) {
            Some(&(first, in_crate)) if first != key => {
                if twice.is_none() {
                    twice = Some(LangTwice { name: name.into(), first, second: key, crates: [named(in_crate), named(krate)] });
                }
            }
            Some(_) => {}
            None => {
                with alloc = alloc { langs.insert(name, (key, krate)) };
            }
        });
        if let Some(twice) = twice {
            return Err(twice);
        }
    }
    Ok(langs)
}

struct IndexName(Covariant<'static, String>);

impl Borrow<str> for IndexName {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

impl PartialEq for IndexName {
    fn eq(&self, other: &Self) -> bool {
        self.0.as_str() == other.0.as_str()
    }
}

impl Eq for IndexName {}

impl Hash for IndexName {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.as_str().hash(state);
    }
}

/// Thread-safe, group-scoped lang-item index allocated in [`blaze_own::SharedAlloc<'static>`]
/// so a member group can build it once across all stretches with zero `Global` allocations and
/// lend it to every body and lazy head freezer via [`IndexIn::borrow`].
pub struct IndexIn {
    langs: Covariant<'static, Map<IndexName, LibKey>>,
    lang_by_key: Covariant<'static, Map<LibKey, IndexName>>,
    scope: Covariant<'static, Vec<usize>>,
}

// SAFETY: all the guards, including the string guards, use the same allocator from the only
// constructor's SharedAlloc. Its allocator supports calls from any thread, including on drop.
// Once constructed the index only lends shared access to its strings, keys and scope.
unsafe impl Send for IndexIn {}
unsafe impl Sync for IndexIn {}

impl IndexIn {
    pub fn from_source_in<'n, S: super::source::NamesSource<'n>>(
        names: S,
        lang_crates: &[usize],
        alloc: blaze_own::SharedAlloc<'static>,
    ) -> Result<IndexIn, LangTwice> {
        let alloc = alloc.local();
        with alloc = alloc {
            let found = collect_source_langs(names, lang_crates)?;
            let scope = copy_scope(lang_crates);
            let mut langs = Covariant::new(Map::with_capacity(found.len()), alloc);
            let mut lang_by_key = Covariant::new(Map::<LibKey, IndexName>::with_capacity(found.len()), alloc);
            for (&name, &(key, _)) in found.iter() {
                langs.insert(IndexName(Covariant::new(String::from_str(name), alloc)), key);
                // Aliases use the lexicographically smallest name, regardless of iteration order.
                match lang_by_key.entry(key) {
                    Entry::Occupied(mut entry) => {
                        let prev = &mut entry.get_mut().0;
                        if name < prev.as_str() {
                            prev.clear();
                            prev.push_str(name);
                        }
                    }
                    Entry::Vacant(entry) => {
                        entry.insert(IndexName(Covariant::new(String::from_str(name), alloc)));
                    }
                }
            }
            Ok(IndexIn { langs, lang_by_key, scope })
        }
    }

    /// Borrows this shared index as an [`Index<'n>`] with zero heap allocation.
    pub fn borrow<'n>(&'n self) -> Index<'n> {
        Index { impls: Default::default(), data: IndexData::Borrowed(self) }
    }
}

struct IndexOwned<'n> {
    langs: Covariant<'n, Map<&'n str, LibKey>>,
    lang_by_key: Covariant<'n, Map<LibKey, &'n str>>,
    /// What the lang rows are a function of (with the names; rule 21): the roots of the
    /// program they were filed for ([`Linked::roots`]), or, from records, the lang crates
    /// given, sorted. Two indexes of different scope are two programs' and never shared.
    scope: Covariant<'n, Vec<usize>>,
}

enum IndexData<'n> {
    Owned(IndexOwned<'n>),
    Borrowed(&'n IndexIn),
}

/// Every impl, and every lang item of ONE program by its name.
pub struct Index<'n> {
    /// Made once, by key, in the command's frame ([`Index::new`]); empty from records.
    pub impls: &'n [ImplAt<'n>],
    data: IndexData<'n>,
}

impl<'n> Index<'n> {
    /// The impls and the lang items of the program `linked`: each linked crate's own rows
    /// (the names library's `tables.impls` and `tables.langs`, filed once per crate) joined
    /// over the closure. A crate the program does not link adds no row: another binary of the
    /// workspace, a test or example unit (`#[global_allocator]` and `#[panic_handler]` are one
    /// per program, not per workspace), and the macro side (a member proc macro and the
    /// wasm32 core, alloc and std only it reaches: a second core's impls of one trait for one
    /// type beside the target core's would be duplicate impls, as its lang rows were
    /// duplicate lang items). Two linked crates declaring one lang name differently is
    /// [`LangTwice`], naming both crates. The impls and the lang maps are in `frame` (the
    /// command's, which the `Front2` holding the index lives within).
    pub fn new(names: &'n Names<'n>, linked: &Linked<'_>, frame: &'n Frame) -> Result<Index<'n>, LangTwice> {
        let alloc: Alloc<'n> = frame.alloc(blaze_own::Erased::new(frame)).handle();
        let mut impls = Covariant::new(Vec::new(), alloc);
        let mut langs = Covariant::new(Map::new(), alloc);
        let named = |krate: usize| {
            let c = &names.crates()[krate];
            (std::string::String::from(c.name), c.files.first().map_or(std::string::String::from("no file"), |file| std::string::String::from(file.path)))
        };
        // One rule for impls and lang rows: the linked crates. It covers what two special
        // cases did before: a `#![no_core]` root's closure holds no toolchain crate, and a
        // proc-macro unit is never linked (it runs at build time in the sandbox), nor is what
        // only it reaches (linked.rs). A ROOT that is a proc-macro unit (a proc macro's own
        // program) is linked, as its own.
        for (krate, c) in names.crates().iter().enumerate() {
            if !linked.links(krate) {
                continue;
            }
            with alloc = alloc {
                impls.extend_from_iter(c.tables.impls.iter().map(|i| ImplAt { krate, key: i.key, module: i.module, header: i.header }));
            };
            for l in c.tables.langs.iter() {
                match langs.get().0.get(l.name) {
                    Some(&(first, in_crate)) if first != l.key => {
                        return Err(LangTwice { name: l.name.into(), first, second: l.key, crates: [named(in_crate), named(krate)] });
                    }
                    Some(_) => {}
                    None => {
                        with alloc = alloc { langs.insert(l.name, (l.key, krate)) };
                    }
                }
            }
        }
        // By key: the order selection reads them in is a function of the records.
        impls.sort_by_key(|i| i.key);
        let impls: &'n [ImplAt<'n>] = frame.alloc_slice_copy(&impls);
        let data = with alloc = alloc {
            let scope = Covariant::new(Vec::from_slice(linked.roots()), alloc);
            keys_of(&langs, scope)
        };
        Ok(Index { impls, data: IndexData::Owned(data) })
    }

    /// What the lang rows are a function of: the program's roots (or, from records, the lang
    /// crates given), sorted.
    pub fn scope(&self) -> &[usize] {
        match &self.data {
            IndexData::Owned(owned) => &owned.scope,
            IndexData::Borrowed(shared) => &shared.scope,
        }
    }

    /// The lang items the crates `lang_crates` declare, from any source of names, and no impl
    /// (`impls` stays empty: over records an impl is filed by `buckets::Buckets::lazy_in` when a
    /// question's home admits its crate, never listed up front). A proc-macro unit's lang rows
    /// are skipped as [`Index::new`] skips the unit. Crates are read in the order given, so
    /// which of two clashing declarations is `first` is a function of that order alone.
    ///
    /// The old form: the ambient process heap, kept only for the caller outside this crate
    /// (blaze-cli engine_head_consts.rs `lang_index`); it moves to [`Index::from_source_in`]
    /// with the allocator it holds, then this goes.
    pub fn from_source<S: super::source::NamesSource<'n>>(names: S, lang_crates: &[usize]) -> Result<Index<'n>, LangTwice> {
        Self::from_source_in(names, lang_crates, Alloc::global())
    }

    /// As [`Index::from_source`], the lang maps and the scope in `alloc` (alive as long as the
    /// index: the command's frame, or a world's allocator).
    pub fn from_source_in<S: super::source::NamesSource<'n>>(names: S, lang_crates: &[usize], alloc: Alloc<'n>) -> Result<Index<'n>, LangTwice> {
        with alloc = alloc {
            let langs = collect_source_langs(names, lang_crates)?;
            let data = IndexData::Owned(keys_of(&langs, copy_scope(lang_crates)));
            Ok(Index { impls: Default::default(), data })
        }
    }

    /// The item `#[lang = "name"]` declares.
    pub fn lang(&self, name: &str) -> Option<LibKey> {
        match &self.data {
            IndexData::Owned(owned) => owned.langs.get().0.get(name).copied(),
            IndexData::Borrowed(shared) => shared.langs.get().0.get(name).copied(),
        }
    }

    /// The fn the back half calls on its own account as `l`, under any of the names a library
    /// declares it by ([`crate::front_words::FnLang::declared_as`], the pinned core's first). Two
    /// different items under two of its names is no answer: [`Index::fn_lang_clash`] names it.
    pub fn fn_lang(&self, l: crate::front_words::FnLang) -> Option<LibKey> {
        if self.fn_lang_clash(l).is_some() {
            return None;
        }
        l.declared_as().iter().find_map(|n| self.lang(n))
    }

    /// Two different items declaring fn lang `l` under two of its names: the two.
    pub fn fn_lang_clash(&self, l: crate::front_words::FnLang) -> Option<(LibKey, LibKey)> {
        let mut found = l.declared_as().iter().filter_map(|n| self.lang(n));
        let first = found.next()?;
        found.find(|k| *k != first).map(|second| (first, second))
    }

    /// The `#[lang]` name `key` is declared under, if any (O(1) reverse map lookup).
    pub fn lang_name_of(&self, key: LibKey) -> Option<&'n str> {
        match &self.data {
            IndexData::Owned(owned) => owned.lang_by_key.get().0.get(&key).copied(),
            IndexData::Borrowed(shared) => shared.lang_by_key.get().0.get(&key).map(|s| s.0.as_str()),
        }
    }

    pub fn lang_count(&self) -> usize {
        match &self.data {
            IndexData::Owned(owned) => owned.langs.len(),
            IndexData::Borrowed(shared) => shared.langs.len(),
        }
    }
}
