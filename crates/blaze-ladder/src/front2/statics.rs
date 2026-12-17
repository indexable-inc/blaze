//! The program's `static` items for the back half: each static a checked body names
//! (`Def::Static` in its `expr_defs`), and each static another static's value points at,
//! evaluated ONCE by front2's constant evaluator (consts.rs `Consts::value`, the one that
//! evaluates `const` items), its record the static's first bytes in the program's image
//! (run.rs `static_image`, blaze-build's `StaticImage`).
//!
//! The Reference, "Static items": "Static initializers are constant expressions evaluated at
//! compile time"; "A static item is similar to a constant, except that it represents an
//! allocation in the program that is initialized with the initializer expression. All
//! references and raw pointers to the static refer to the same allocation." So a static is
//! evaluated once, here, and a body's path to it is a place (the builder's `Def::Static`): the
//! address of its one allocation in the image, never a copy of its record.
//!
//! A pointer in an initializer (`static P: &u8 = &A[1];`, `static S: &str = "abc";`, a `fn`
//! pointer) is a relocation of the record (blaze-build data.rs, "The form"): to another
//! allocation of the record, to a static (`DataTarget::Static`: that static is then evaluated
//! too, by the work list below, so the image holds every static a relocation names), or to a
//! fn instance (placed by the image's `fill`; one the build did not make is the image's
//! `NoFn`, by key). The image is one writable block (data.rs, "Statics"): a `static mut` and a
//! static with interior mutability are written in place; an immutable static's pages are not
//! made read-only yet, which is a hardening, not a meaning.
//!
//! A static's kind ([`StaticItem`]) is its head's mutability (heads.rs `Store::statics`, made
//! with its type through the same `fn_head` a `const` item's head is made by) and whether it
//! carries `#[thread_local]` (read from its signature's attribute rows, as program.rs
//! `symbols_of` reads a fn's): a thread-local's record is the thread's template (run.rs
//! `static_image`, blaze-build tls.rs), the same path the old front's statics take.

use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_build::StaticItem;
use blaze_build::data::{DataRecord, DataTarget};
use blaze_own::Alloc;
use blaze_typeck as tc;
use blaze_typeck::{Checked, ItemKey};
use blaze_zir::body::head;

use super::check::Records;
use super::heads::CrateCfg;
use super::source::NamesSource;

/// The most statics one program evaluates: a bound on the work list (rule 18); past it the
/// program is refused by the static it stopped at.
pub const MOST_STATICS: usize = 65_536;

/// Every static the program's bodies reach, each evaluated once.
pub struct Statics {
    /// Each static's record, sorted by key: the seam's `static_records`.
    pub values: Vec<(ItemKey, DataRecord<Global>), Global>,
    /// Each static's kind, sorted by key: the seam's `static_item`.
    pub kinds: Vec<(ItemKey, StaticItem), Global>,
    /// Each static an `extern` block declares, with its C symbol, sorted by key: the seam's
    /// `foreign_static`. Its kind is in `kinds`; it has no record in `values` (no initializer).
    pub foreign: Vec<(ItemKey, Box<str>), Global>,
}

impl Statics {
    /// Static `item`'s kind; `None` for an item that is no static of the program.
    pub fn kind(&self, item: ItemKey) -> Option<StaticItem> {
        let at = self.kinds.binary_search_by_key(&item, |(k, _)| *k).ok()?;
        Some(self.kinds.get(at)?.1)
    }

    /// Static `item`'s C symbol when an `extern` block declares it; `None` for any other.
    pub fn foreign(&self, item: ItemKey) -> Option<&str> {
        let at = self.foreign.binary_search_by_key(&item, |(k, _)| *k).ok()?;
        Some(&self.foreign.get(at)?.1)
    }
}

/// Every static `bodies` name (`Def::Static`), and every static a record among them points
/// at, evaluated once by the evaluator in `r.consts`, by a work list in key order. Returns the
/// statics made and each static refused with its words (the evaluator's refusal, no head, an
/// attribute row that does not read): a run stops at the first, a survey files them.
///
/// A static an `extern` block declares is never evaluated (the Reference, "External blocks",
/// "Statics": it has no initializer; its storage is the foreign object's): its kind and C
/// symbol are filed (program.rs `foreign_static_symbol`, the one rule), and a body's path to
/// it is a place at that symbol (code_records.rs `InstanceNames::c_statics`). secp256k1-sys's
/// `extern "C" { pub static secp256k1_context_no_precomp: *const Context; }` was evaluated
/// as a Rust static and refused for its missing initializer (tempo t1855d).
pub fn static_values<'c, 'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    bodies: impl Iterator<Item = &'c Checked<'static>>,
) -> (Statics, Vec<(ItemKey, Box<str>), Alloc<'static>>) {
    static_values_by_key(r, bodies.flat_map(|c| c.expr_defs.column::<1>().iter().filter_map(|d| {
        if let tc::Def::Static(k, _) = *d { Some(k) } else { None }
    })))
}

/// Eager and lazy programs must walk the same relocations, even on a cache hit.
/// The stack fixes visit order. Membership never shifts a sorted prefix.
pub(crate) struct StaticWorklist {
    todo: Vec<ItemKey, Alloc<'static>>,
    done: blaze_hash::HashSet<ItemKey, Alloc<'static>>,
}

impl StaticWorklist {
    pub(crate) fn new(keys: impl IntoIterator<Item = ItemKey>, lists: Alloc<'static>) -> Self {
        let mut todo = Vec::new_in(lists);
        todo.extend(keys);
        todo.sort_unstable_by(|a, b| b.cmp(a));
        todo.dedup();
        Self { todo, done: blaze_hash::HashSet::new_in(lists) }
    }

    pub(crate) fn next_key(&mut self) -> Result<Option<ItemKey>, (ItemKey, Box<str>)> {
        while let Some(k) = self.todo.pop() {
            if !self.done.insert(k) {
                continue;
            }
            if self.done.len() > MOST_STATICS {
                return Err((k, format!("more than {MOST_STATICS} statics reached (the work list's bound)").into_boxed_str()));
            }
            return Ok(Some(k));
        }
        Ok(None)
    }

    pub(crate) fn follow(&mut self, record: &DataRecord<Global>) {
        for a in &record.allocs {
            for reloc in &a.relocs {
                if let DataTarget::Static(s) = reloc.target {
                    if !self.done.contains(&s) {
                        self.todo.push(s);
                    }
                }
            }
        }
    }
}

pub(crate) fn static_values_by_key<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    keys: impl IntoIterator<Item = ItemKey>,
) -> (Statics, Vec<(ItemKey, Box<str>), Alloc<'static>>) {
    // Head creation may reset per-body scratch while walking relocations.
    let lists = r.store.tys.alloc();
    let mut work = StaticWorklist::new(keys, lists);
    let mut values: Vec<(ItemKey, DataRecord<Global>), Global> = Vec::new_in(Global);
    let mut kinds: Vec<(ItemKey, StaticItem), Global> = Vec::new_in(Global);
    let mut refused: Vec<(ItemKey, Box<str>), Alloc<'static>> = Vec::new_in(lists);
    let mut foreign: Vec<(ItemKey, Box<str>), Global> = Vec::new_in(Global);
    loop {
        let k = match work.next_key() {
            Ok(Some(k)) => k,
            Ok(None) => break,
            Err(error) => {
                refused.push(error);
                break;
            }
        };
        let mut out = blaze_own::String::new_in(lists);
        match foreign_static_of(r, k, &mut out) {
            Ok(Some(kind)) => {
                kinds.push((k, kind));
                foreign.push((k, out.as_str().into()));
                continue;
            }
            Ok(None) => {}
            Err(()) => {
                refused.push((k, out.as_str().into()));
                continue;
            }
        }
        match one_static(r, k) {
            Ok((record, kind)) => {
                work.follow(&record);
                values.push((k, record));
                kinds.push((k, kind));
            }
            Err(why) => refused.push((k, why)),
        }
    }
    values.sort_unstable_by_key(|(k, _)| *k);
    kinds.sort_unstable_by_key(|(k, _)| *k);
    foreign.sort_unstable_by_key(|(k, _)| *k);
    (Statics { values, kinds, foreign }, refused)
}

enum StaticHeadError {
    Want(super::fill::FillError),
    Ensure(super::heads::Want, super::program::WantError),
}

/// The ONE home for deciding whether static `k` is declared in an `extern` block (module-level
/// or inside a body; shared by [`static_values`], `LazyProgram::make_static_value`, and
/// `LazyProgram::ensure_foreign_static`). Ensures `k`'s head is filed first:
/// - `Ok(Some(kind))`: `k` is a foreign static; its C symbol is written into `out` (never
///   evaluated as a Rust constant body).
/// - `Ok(None)`: `k` is a Rust static (`out` untouched).
/// - `Err(())`: `k`'s head or attributes were refused; the refusal words are written into `out`.
pub(crate) fn foreign_static_of<'n, 'a, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    k: ItemKey,
    out: &mut blaze_own::String<Alloc<'a>>,
) -> Result<Option<StaticItem>, ()> {
    out.clear();
    if let Err(err) = ensure_static_head(r, k) {
        match err {
            StaticHeadError::Want(e) => {
                let _ = core::fmt::write(out, format_args!("{e}"));
            }
            StaticHeadError::Ensure(
                want,
                super::program::WantError::Const { key: c, error: e },
            ) => {
                let _ = core::fmt::write(
                    out,
                    format_args!(
                        "static head asked {want:?}: the constant {c:x} its head names: {e:?}"
                    ),
                );
            }
            StaticHeadError::Ensure(want, super::program::WantError::Head(e)) => {
                let shown = super::item_shown::head_error_shown(r.names, &e);
                let _ = core::fmt::write(out, format_args!("static head asked {want:?}: {shown}"));
            }
        }
        return Err(());
    }
    match super::program::foreign_static_symbol(r.names, &*r.keys, &*r.store, k) {
        Ok(Some(symbol)) => match foreign_kind(r, k) {
            Ok(kind) => {
                out.push_str(&symbol);
                Ok(Some(kind))
            }
            Err(why) => {
                out.push_str(&why);
                Err(())
            }
        },
        Ok(None) => Ok(None),
        Err(why) => {
            out.push_str(&why);
            Err(())
        }
    }
}

/// Ensures static `k`'s head is filed in `r.store.fns` and `r.store.statics` (including for
/// cold cached-`Typed` runs and transitive `DataTarget::Static` relocations pointing to foreign
/// statics whose heads were never loaded by `check_body`), via the shared [`super::program::ensure_want`].
fn ensure_static_head<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    k: ItemKey,
) -> Result<(), StaticHeadError> {
    if r.store.fns.contains_key(&k) && r.store.statics.contains_key(&k) {
        return Ok(());
    }
    let want = super::fill::want_of_key(r.names, &*r.keys, k).map_err(StaticHeadError::Want)?;
    super::program::ensure_want(r, want).map_err(|e| StaticHeadError::Ensure(want, e))
}

/// Static `k`'s record (copied out of the evaluator's arena) and its kind. The run's static
/// rows (lazy/fill.rs `static_value`) ask one static by this, the work list above many.
pub(crate) fn one_static<'n, S: NamesSource<'n>>(
    r: &mut Records<'_, 'n, S>,
    k: ItemKey,
) -> Result<(DataRecord<Global>, StaticItem), Box<str>> {
    let Some((consts, prepared)) = r.consts.take() else {
        return Err(Box::from("no evaluator: the program's records hold none"));
    };
    // The one copy of an evaluator's record into the builder's form (const_at.rs).
    let made = consts.value(r, prepared, k).map(super::const_at::data_record);
    r.consts = Some((consts, prepared));
    // The refusal WHOLE, on one line (rule 19: a cut at 200 characters hid Class Q's gap, the
    // key that had no row, in the middle of its number; hello run 8s, 2026-11-16).
    let record = made.map_err(|e| {
        let said = format!("{e}");
        said.chars().map(|c| if c == '\n' { ' ' } else { c }).collect::<Box<str>>()
    })?;
    // The head is made by the path's resolution (world_paths.rs) or by the evaluation's check.
    let Some(&m) = r.store.statics.get(&k) else {
        return Err(Box::from("no static head in the store (heads.rs `Store::statics`)"));
    };
    let (thread_local, extern_weak, single_threaded_wasm) = static_attrs_of(r, k)?;
    if extern_weak {
        return Err("`#[linkage = \"extern_weak\"]` is only supported on foreign statics".into());
    }
    Ok((
        record,
        StaticItem {
            thread_local: thread_local && !single_threaded_wasm,
            mutable: matches!(m, tc::Mutbl::Mut),
            extern_weak: false,
        },
    ))
}

/// Static `k`'s kind when an `extern` block declares it: its head's mutability, nothing
/// evaluated (it has no initializer: the Reference, "External blocks", "Statics"). A foreign
/// `#[thread_local]` is refused on multi-threaded targets (no foreign TLS is built), while on
/// single-threaded WebAssembly targets (`target_family = "wasm"` without `target_feature = "atomics"`)
/// thread-locals are plain statics.
pub(crate) fn foreign_kind<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    k: ItemKey,
) -> Result<StaticItem, Box<str>> {
    let Some(&m) = r.store.statics.get(&k) else {
        return Err(Box::from("no static head in the store (heads.rs `Store::statics`)"));
    };
    let (thread_local, extern_weak, single_threaded_wasm) = static_attrs_of(r, k)?;
    if thread_local && !single_threaded_wasm {
        return Err(Box::from(
            "a `#[thread_local]` static an `extern` block declares: no foreign thread-local is built (statics.rs `foreign_kind`)",
        ));
    }
    Ok(StaticItem { thread_local: false, mutable: matches!(m, tc::Mutbl::Mut), extern_weak })
}

/// Whether static `k`'s signature carries `#[thread_local]` and/or `#[linkage = "extern_weak"]`
/// (its attribute rows, read as program.rs `symbols_of` reads a fn's; any other `#[linkage]`
/// but `external` is refused, program.rs `Linkage::carried`), plus whether its crate
/// targets single-threaded WebAssembly (`target_family = "wasm"` without `target_feature = "atomics"`).
pub(super) fn static_attrs_of<'n, S: NamesSource<'n>>(
    r: &Records<'_, 'n, S>,
    k: ItemKey,
) -> Result<(bool, bool, bool), Box<str>> {
    let refuse = |why: String| Box::<str>::from(format!("its attributes: {why}"));
    let f = r.store.fns.get(&k).ok_or_else(|| refuse(String::from("no head in the store")))?;
    let krate =
        r.names.crate_of(f.lib).ok_or_else(|| refuse(format!("no crate holds {:x}", f.lib)))?;
    let atoms = r.names.cfg_atoms(krate).ok_or_else(|| {
        refuse(format!("crate {krate}'s cfg was not answered by the names source"))
    })?;
    let mut is_wasm = false;
    let mut has_atomics = false;
    for &(name, value) in atoms {
        if name == "target_family" && value == Some("wasm") {
            is_wasm = true;
        } else if name == "target_feature" && value == Some("atomics") {
            has_atomics = true;
        }
    }
    let single_threaded_wasm = is_wasm && !has_atomics;
    let edition = r.names.edition_of(krate).ok_or_else(|| {
        refuse(format!("crate {krate}'s edition was not answered by the names source"))
    })?;
    let sig = blaze_zir::body::lower_signature(
        f.text,
        edition,
        &mut CrateCfg::of(r.names, krate, atoms),
        r.store.work_alloc(),
    )
    .map_err(|_| refuse(String::from("its signature needs a `cfg` the crate does not answer")))?;
    let v = sig.view();
    let mut thread_local = false;
    let mut extern_weak = false;
    let text = |r| v.text_at(r).map_err(|e| refuse(format!("{e:?}")));
    for &n in v.rows(v.list(head::ATTRS)).map_err(|e| refuse(format!("{e:?}")))? {
        let a = v.attr(n).map_err(|e| refuse(format!("{e:?}")))?;
        let path = text(a.path)?.trim();
        if path == "thread_local" {
            thread_local = true;
        } else if path == "linkage" {
            // Every value read, none taken as absent (program.rs `linkage_of`): `external` is
            // what the static already is, `extern_weak` is a foreign static's (refused on a Rust
            // static by `one_static`), and the rest are refused.
            match super::program::linkage_of(a.meta, text(a.args)?)
                .map_err(|refused| refuse(format!("{refused}")))?
            {
                super::program::Linkage::ExternWeak => extern_weak = true,
                super::program::Linkage::External => {}
                value => {
                    return Err(refuse(format!(
                        "{}",
                        super::program::LinkageRefused::Unsupported { value }
                    )));
                }
            }
        }
    }
    Ok((thread_local, extern_weak, single_threaded_wasm))
}
