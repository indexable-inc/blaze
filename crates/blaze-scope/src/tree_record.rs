//! A crate's module tree as its own small record: each module's place (parent, name, file,
//! directories), its `mod` lines with their `#[macro_use]` bit, what the walk read of its text
//! ([`WalkRow`]) and how many macros it exports; with the crate root's record as the whole solve
//! wrote it before the cells ran, and the root's tools and attributes.
//!
//! Every names solve writes it (`CrateNames::tree_record`). A one-group solve reads it instead of
//! outlining and walking every file and lowering every module (`resolve_one` in members mode): it
//! reads, outlines and lowers its members' files alone, and checks each member against its row
//! here; a member whose walk rows, `mod` lines or macro exports moved, or that is in no row,
//! moved the record's inputs: the solve makes the tree again from the files (every file walked
//! and lowered, as a whole solve does) and its `tree_record` is the new one.
//!
//! It also lists every enum a module's own text declares, with its variants: a one-group solve
//! answers an enum of a module it does not lower from here (a member whose enums are not its
//! rows' moved the record's inputs too).
//!
//! What it is a function of: the `mod` lines, enums and inner attributes of every module's text, the
//! file set (which of `x.rs` and `x/mod.rs` exist), the cfg, the root's attributes and the
//! dependencies' roots (the crate root). A caller hands it to a one-group solve only while the
//! texts outside the members and the file set are the ones it was written from.

use blaze_format::cursor::{self, Reader};
use blaze_id::{ContentId, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;

use crate::guarded::GuardedVec;
use crate::task::{Variant, WalkRow};

const MAGIC: [u8; 4] = *b"BZMT";
const VERSION: u32 = 6;
const NONE: u32 = u32::MAX;

/// One module of the tree, root first, each after its parent (the walk's order).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TreeModule<'r> {
    pub key: ItemKey,
    /// Its parent's index in [`TreeRecord::modules`].
    pub parent: Option<u32>,
    pub name: Option<&'r str>,
    /// The path of the file it is in.
    pub file: &'r str,
    /// The inline `mod` item it is in `file`; `None` for a file's own items.
    pub item: Option<u32>,
    pub dir: &'r str,
    pub path_dir: &'r str,
    pub no_implicit_prelude: bool,
    pub macro_use: bool,
    /// `krate::a::b`.
    pub path: &'r str,
    /// Its `mod` lines as its `ModuleDecls` hold them: each child and its `#[macro_use]` bit.
    pub lines: GuardedVec<'r, (ItemKey, bool)>,
    /// What the walk read of its text.
    pub rows: GuardedVec<'r, WalkRow<'r>>,
    /// For a file's own items: the file's inner `#![cfg]` verdict, `#![no_implicit_prelude]`,
    /// and `#![macro_use]`.
    pub file_attrs: Option<(bool, bool, bool)>,
    /// How many `#[macro_export]` macros its text defines (the crate root lists them).
    pub exports: u32,
    /// How many macros (`macro_rules!`, `macro`) its own text defines: a one-group solve
    /// lowers each module with any for the crate's macro table (a member's call expands by
    /// the definition's text as it is now; its digest is the call's expansion read), never
    /// for its scope, which is its record's.
    pub macros: u32,
}

/// An enum a module's own text declares, with its variants as the lowering made them: what a
/// one-group solve answers a path or a glob through an enum of a module it does not lower by
/// (`use Cow::*;` in a module outside the members: alloc's `borrow`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TreeEnum<'r> {
    pub key: ItemKey,
    /// Its module's index in [`TreeRecord::modules`].
    pub module: u32,
    /// In declaration order.
    pub variants: GuardedVec<'r, Variant<&'r str>>,
}

/// The module tree record, decoded (or to be written).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TreeRecord<'r> {
    pub modules: GuardedVec<'r, TreeModule<'r>>,
    /// The enums the modules' own texts declare, sorted by key, each once (an enum an
    /// expansion writes is not here: its call's solve makes it).
    pub enums: GuardedVec<'r, TreeEnum<'r>>,
    /// The root's `#![register_tool]`s.
    pub tools: GuardedVec<'r, &'r str>,
    pub no_std: bool,
    pub no_core: bool,
    pub arbitrary_ints: bool,
    pub recursion_limit: u32,
    /// The crate root's `CrateRoot` record as the solve read it (before the cells added the
    /// macro-written `extern crate`s and exports).
    pub crate_root: &'r [u8],
}

/// Why a tree record was not written or read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreeRecordError {
    /// A record table allocation failed.
    Allocation { what: &'static str, error: blaze_own::AllocFailure },
    /// A list or text too large to encode.
    TooLong { what: &'static str },
    /// The bytes ended early.
    Short(cursor::Error),
    /// Not a tree record of this version.
    NotTree,
    /// A parent index past the modules before it, or a flag byte not 0 or 1.
    Malformed { what: &'static str },
}

struct Out<'b> {
    bytes: GuardedVec<'b, u8>,
}

impl Out<'_> {
    fn u32(&mut self, v: usize, what: &'static str) -> Result<(), TreeRecordError> {
        let v = u32::try_from(v).map_err(|_| TreeRecordError::TooLong { what })?;
        self.bytes.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    fn opt(&mut self, v: Option<u32>) -> Result<(), TreeRecordError> {
        if v == Some(NONE) {
            return Err(TreeRecordError::TooLong { what: "optional module index" });
        }
        self.bytes.extend_from_slice(&v.unwrap_or(NONE).to_le_bytes());
        Ok(())
    }

    fn flag(&mut self, v: bool) {
        self.bytes.push(u8::from(v));
    }

    fn key(&mut self, k: ItemKey) {
        self.bytes.extend_from_slice(&k.0.0);
    }

    fn str(&mut self, s: &str, what: &'static str) -> Result<(), TreeRecordError> {
        self.u32(s.len(), what)?;
        self.bytes.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

fn flag(r: &mut Reader<'_>) -> Result<bool, TreeRecordError> {
    match r.u8().map_err(TreeRecordError::Short)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(TreeRecordError::Malformed { what: "flag" }),
    }
}

fn opt(r: &mut Reader<'_>) -> Result<Option<u32>, TreeRecordError> {
    let v = r.u32().map_err(TreeRecordError::Short)?;
    Ok((v != NONE).then_some(v))
}

fn key(r: &mut Reader<'_>) -> Result<ItemKey, TreeRecordError> {
    Ok(ItemKey(ContentId(*r.array::<32>().map_err(TreeRecordError::Short)?)))
}

fn count(r: &mut Reader<'_>) -> Result<usize, TreeRecordError> {
    Ok(idx(r.u32().map_err(TreeRecordError::Short)?))
}

/// Reject impossible counts before allocating. The in-memory row can be
/// larger than its wire form, so even a plausible count needs a layout check.
fn table<'a, T>(
    r: &mut Reader<'_>,
    min_bytes: usize,
    what: &'static str,
    alloc: Alloc<'a>,
) -> Result<(usize, GuardedVec<'a, T>), TreeRecordError> {
    let n = count(r)?;
    let bytes = n.checked_mul(min_bytes).ok_or(TreeRecordError::Malformed { what })?;
    if bytes > r.left() {
        return Err(TreeRecordError::Malformed { what });
    }
    let rows = with alloc = alloc { blaze_own::cap::Vec::<T>::try_with_capacity(n) }
        .map_err(|error| TreeRecordError::Allocation { what, error })?;
    Ok((n, GuardedVec::from_guard(crate::guarded::guard(rows, alloc))))
}

fn text<'r>(r: &mut Reader<'r>) -> Result<&'r str, TreeRecordError> {
    r.str_u32().map_err(TreeRecordError::Short)
}

impl<'r> TreeRecord<'r> {
    /// The record's bytes: one order (the walk's), so two writers of one tree write equal bytes.
    pub fn write<'b>(&self, alloc: Alloc<'b>) -> Result<GuardedVec<'b, u8>, TreeRecordError> {
        let mut out = Out { bytes: GuardedVec::new_in(alloc) };
        out.bytes.extend_from_slice(&MAGIC);
        out.u32(idx(VERSION), "version")?;
        out.flag(self.no_std);
        out.flag(self.no_core);
        out.flag(self.arbitrary_ints);
        out.bytes.extend_from_slice(&self.recursion_limit.to_le_bytes());
        out.u32(self.tools.len(), "tools")?;
        for t in self.tools.iter() {
            out.str(t, "tool")?;
        }
        out.u32(self.crate_root.len(), "crate root")?;
        let aligned = crate::names_record::padded_end(out.bytes.len())
            .filter(|&at| at.checked_add(self.crate_root.len()).map_or(false, |end| isize::try_from(end).is_ok()))
            .ok_or(TreeRecordError::TooLong { what: "aligned crate root" })?;
        out.bytes.resize(aligned, 0);
        out.bytes.extend_from_slice(self.crate_root);
        out.u32(self.modules.len(), "modules")?;
        for m in self.modules.iter() {
            out.key(m.key);
            out.opt(m.parent)?;
            out.opt(m.item)?;
            out.u32(idx(m.exports), "exports")?;
            out.u32(idx(m.macros), "macros")?;
            out.flag(m.no_implicit_prelude);
            out.flag(m.macro_use);
            out.flag(m.name.is_some());
            out.str(m.name.unwrap_or(""), "name")?;
            out.str(m.file, "file")?;
            out.str(m.dir, "dir")?;
            out.str(m.path_dir, "path dir")?;
            out.str(m.path, "path")?;
            out.flag(m.file_attrs.is_some());
            let (cfg_ok, nip, mu) = m.file_attrs.unwrap_or((false, false, false));
            out.flag(cfg_ok);
            out.flag(nip);
            out.flag(mu);
            out.u32(m.lines.len(), "mod lines")?;
            for &(k, macro_use) in m.lines.iter() {
                out.key(k);
                out.flag(macro_use);
            }
            out.u32(m.rows.len(), "walk rows")?;
            for row in m.rows.iter() {
                out.str(row.name, "row name")?;
                out.flag(row.inline);
                out.flag(row.no_implicit_prelude);
                out.flag(row.macro_use);
                out.flag(row.path.is_some());
                out.str(row.path.unwrap_or(""), "row path")?;
            }
        }
        out.u32(self.enums.len(), "enums")?;
        for e in self.enums.iter() {
            out.key(e.key);
            out.u32(idx(e.module), "enum module")?;
            out.u32(e.variants.len(), "variants")?;
            for v in e.variants.iter() {
                out.key(v.key);
                out.flag(v.record);
                out.str(v.name, "variant name")?;
            }
        }
        Ok(out.bytes)
    }

    /// The enum `key` a module's own text declares, if the record holds it.
    pub fn enum_of(&self, key: ItemKey) -> Option<&TreeEnum<'r>> {
        self.enums.binary_search_by_key(&key, |e| e.key).ok().and_then(|i| self.enums.get(i))
    }

    /// The record in `bytes`, its texts borrowed from them.
    pub fn read(bytes: &'r [u8], alloc: Alloc<'r>) -> Result<TreeRecord<'r>, TreeRecordError> {
        let mut r = Reader::starting_at(bytes, 0).map_err(TreeRecordError::Short)?;
        if *r.array::<4>().map_err(TreeRecordError::Short)? != MAGIC || r.u32().map_err(TreeRecordError::Short)? != VERSION {
            return Err(TreeRecordError::NotTree);
        }
        let (no_std, no_core, arbitrary_ints) = (flag(&mut r)?, flag(&mut r)?, flag(&mut r)?);
        let recursion_limit = u32::from_le_bytes(*r.array::<4>().map_err(TreeRecordError::Short)?);
        let (n, mut tools) = table::<&'r str>(&mut r, 4, "tools", alloc)?;
        for _ in 0..n {
            tools.push(text(&mut r)?);
        }
        let len = count(&mut r)?;
        let pad = crate::names_record::padded_end(r.at())
            .ok_or(TreeRecordError::Malformed { what: "crate root alignment" })? - r.at();
        if r.take(pad).map_err(TreeRecordError::Short)?.iter().any(|&b| b != 0) {
            return Err(TreeRecordError::Malformed { what: "crate root alignment pad" });
        }
        let crate_root = r.take(len).map_err(TreeRecordError::Short)?;
        // Key, four words, three flags, five text lengths, four flags and two counts.
        let (n, mut modules) = table::<TreeModule<'r>>(&mut r, 32 + 16 + 3 + 20 + 4 + 8, "modules", alloc)?;
        if n == 0 {
            return Err(TreeRecordError::Malformed { what: "missing root module" });
        }
        for at in 0..n {
            let module = key(&mut r)?;
            let parent = opt(&mut r)?;
            if parent.map_or(false, |p| idx(p) >= at) || (parent.is_none() != (at == 0)) {
                return Err(TreeRecordError::Malformed { what: "parent" });
            }
            let item = opt(&mut r)?;
            let exports = r.u32().map_err(TreeRecordError::Short)?;
            let macros = r.u32().map_err(TreeRecordError::Short)?;
            let no_implicit_prelude = flag(&mut r)?;
            let macro_use = flag(&mut r)?;
            let named = flag(&mut r)?;
            let name = text(&mut r)?;
            let (file, dir, path_dir, path) = (text(&mut r)?, text(&mut r)?, text(&mut r)?, text(&mut r)?);
            // Only a named child in its parent's file can carry an inline item
            // index. The root is always the file itself.
            if named != parent.is_some()
                || (item.is_some() && parent.and_then(|p| modules.get(idx(p))).map_or(true, |m| m.file != file))
            {
                return Err(TreeRecordError::Malformed { what: "module location" });
            }
            let has_file_attrs = flag(&mut r)?;
            let (cfg_ok, nip, mu) = (flag(&mut r)?, flag(&mut r)?, flag(&mut r)?);
            let (n, mut lines) = table::<(ItemKey, bool)>(&mut r, 33, "module lines", alloc)?;
            for _ in 0..n {
                lines.push((key(&mut r)?, flag(&mut r)?));
            }
            let (n, mut rows) = table::<WalkRow<'r>>(&mut r, 12, "walk rows", alloc)?;
            for _ in 0..n {
                let name = text(&mut r)?;
                let (inline, no_implicit_prelude, row_macro_use, has_path) = (flag(&mut r)?, flag(&mut r)?, flag(&mut r)?, flag(&mut r)?);
                let path = text(&mut r)?;
                rows.push(WalkRow { name, inline, no_implicit_prelude, macro_use: row_macro_use, path: has_path.then_some(path) });
            }
            modules.push(TreeModule {
                key: module,
                parent,
                name: named.then_some(name),
                file,
                item,
                dir,
                path_dir,
                no_implicit_prelude,
                macro_use,
                path,
                lines,
                rows,
                file_attrs: has_file_attrs.then_some((cfg_ok, nip, mu)),
                exports,
                macros,
            });
        }
        let (n, mut enums) = table::<TreeEnum<'r>>(&mut r, 40, "enums", alloc)?;
        for _ in 0..n {
            let enum_key = key(&mut r)?;
            if enums.last().map_or(false, |e: &TreeEnum<'r>| e.key >= enum_key) {
                return Err(TreeRecordError::Malformed { what: "enum order" });
            }
            let module = r.u32().map_err(TreeRecordError::Short)?;
            if idx(module) >= modules.len() {
                return Err(TreeRecordError::Malformed { what: "enum module" });
            }
            let (v, mut variants) = table::<Variant<&'r str>>(&mut r, 37, "variants", alloc)?;
            for _ in 0..v {
                let variant = key(&mut r)?;
                let record = flag(&mut r)?;
                let name = text(&mut r)?;
                variants.push(Variant { name, key: variant, record });
            }
            enums.push(TreeEnum { key: enum_key, module, variants });
        }
        r.finish().map_err(TreeRecordError::Short)?;
        Ok(TreeRecord { modules, enums, tools, no_std, no_core, arbitrary_ints, recursion_limit, crate_root })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tree_requires_a_root_before_any_lookup() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let empty = TreeRecord {
            modules: GuardedVec::new_in(alloc), enums: GuardedVec::new_in(alloc), tools: GuardedVec::new_in(alloc),
            no_std: false, no_core: false, arbitrary_ints: false, recursion_limit: 128, crate_root: &[],
        };
        let mut bytes = empty.write(alloc).expect("encode malformed input");
        assert_eq!(TreeRecord::read(&bytes, alloc), Err(TreeRecordError::Malformed { what: "missing root module" }));
        bytes[15..19].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(TreeRecord::read(&bytes, alloc), Err(TreeRecordError::Malformed { what: "tools" }));
    }

    #[test]
    fn previous_version_4_is_rejected() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bytes = GuardedVec::new_in(alloc);
        bytes.extend_from_slice(&MAGIC);
        bytes.extend_from_slice(&4u32.to_le_bytes());
        assert_eq!(TreeRecord::read(&bytes, alloc), Err(TreeRecordError::NotTree));
    }
}
