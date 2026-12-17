//! Names read by cell (names_cells.rs): two crates (k1 uses k0) solved before and after a
//! private fn is added to k0's module `a`, and every path of a family walked from every module
//! of both crates through [`Logged`].
//!
//! The oracle, per walk (rule 21, the cells cover the walk): when the answer before and after
//! differ, a cell the walk logged before holds another digest after; and each logged cell's
//! digest is the same from the table and from the record (the two homes agree). The floor
//! (rule 67): the edit moves ONE cell of k0's table, the new name's binding, and none of k1's;
//! a walk that did not name `added` consulted no moved cell. The control: the same oracle over
//! logs with the binding cells dropped (a `get` not logged) is caught.

use std::format;
use std::vec::Vec;

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_surface::{ItemKind, Namespace, PathKind};

use super::entry::{Texts, input};
use crate::cell_key::cell_key;
use crate::crate_scope::{Ready, resolve_by_records};
use crate::graph::Sysroot;
use crate::names::{Written, path};
use crate::items_record::{ItemsRecord, TextOf, encode as items_encode};
use crate::names_cells::{Log, Logged, NameCell, Section, beginning_digest, first_16, seen_by_record, seen_in, table};
use crate::names_record::{LoadNames, NamesRecord, RecordNames, Verified, encode};
use crate::resolve::aligned;
use crate::task::Serial;

const WAIT: core::time::Duration = core::time::Duration::from_secs(60);

const K0: &str = "#![no_core]
pub mod a {
    pub struct S;
    pub mod b {
        pub fn f() {}
        pub use super::S as T;
    }
}
pub mod c {
    pub use crate::a::b::*;
    pub use crate::a::*;
    pub enum E { V, W {} }
}
pub use c::E;
";

const K0_ADDED: &str = "#![no_core]
pub mod a {
    pub struct S;
    fn added() {}
    pub mod b {
        pub fn f() {}
        pub use super::S as T;
    }
}
pub mod c {
    pub use crate::a::b::*;
    pub use crate::a::*;
    pub enum E { V, W {} }
}
pub use c::E;
";

const K1: &str = "#![no_core]
pub mod m {
    pub use k0::c::E;
    pub use k0::a::*;
    pub fn g() {}
}
pub use m::g;
";

pub(super) static BEFORE: Texts = Texts(&[&[("/k0/lib.rs", K0)], &[("/k1/lib.rs", K1)]]);
static AFTER: Texts = Texts(&[&[("/k0/lib.rs", K0_ADDED)], &[("/k1/lib.rs", K1)]]);

struct Loaded(Vec<&'static [u8]>);

impl<'a> LoadNames<'a> for Loaded {
    fn load(&self, krate: usize) -> Option<&'a [u8]> {
        self.0.get(krate).copied()
    }
}

/// The same glob is ordinary inside the prelude module and part of the prelude
/// when reached from the user crate. Withhold each dependency in turn.
#[test]
fn trait_queries_report_the_layer_of_an_unheld_scope() {
    use crate::graph::CrateId;
    use crate::names::{PathError, Unheld, Why, traits_exported_for, traits_in_scope};

    static TEXTS: Texts = Texts(&[
        &[("/k0/lib.rs", "#![no_core]\npub mod a { pub trait T {} pub(crate) trait Local {} }")],
        &[("/core/lib.rs", "#![no_core]\npub mod prelude { pub mod rust_2021 { pub use k0::a::*; } }")],
        &[("/user/lib.rs", "#![no_std]\npub mod both { pub use k0::a::*; }\npub fn f() {}")],
    ]);
    let inputs = [
        input("k0", "/k0/lib.rs", &[]),
        input("core", "/core/lib.rs", &[("k0", 0)]),
        input("user", "/user/lib.rs", &[("k0", 0)]),
    ];
    let sys = Sysroot { core: Some(CrateId(1)), ..Sysroot::default() };
    let bump = super::SyncFrame::leaked();
    let g = bump.alloc();
    let (solved, _) = resolve_by_records(&inputs, sys, &TEXTS, &Serial, &Ready::serial(WAIT), bump)
        .unwrap_or_else(|e| panic!("solve: {e:?}"));
    let keys: Vec<CrateItemKey> = solved.iter().map(|s| s.names.key).collect();
    let bytes: Vec<&'static [u8]> = solved.iter().map(|s| {
        assert!(s.names.notes.is_empty(), "{:?}", s.names.notes);
        aligned(&encode(blaze_own::Arena::of(bump), s.names).unwrap_or_else(|e| panic!("encode: {e:?}")), bump)
    }).collect();
    let all = RecordNames::new(&keys, Loaded(bytes.clone()), g);
    let Some(k0) = all.try_record(0).unwrap_or_else(|e| panic!("open k0: {e:?}")) else { panic!("missing k0") };
    let a = k0.scope(k0.root_module()).expect("root").get(Namespace::Types, "a").expect("a").def.key;
    let t = k0.scope(a).expect("a").get(Namespace::Types, "T").expect("T").def.key;
    let Some(user) = all.try_record(2).unwrap_or_else(|e| panic!("open user: {e:?}")) else { panic!("missing user") };
    let module = user.root_module();
    let both = user.scope(module).expect("user root").get(Namespace::Types, "both").expect("both").def.key;
    let prelude = user.crate_root().head().prelude.expect("core::prelude::rust_2021");
    assert_eq!(&traits_in_scope::<&str, _>(&all, module, g).expect("prelude traits")[..], &[t]);
    assert_eq!(&traits_exported_for::<&str, _>(&all, prelude, module, g).expect("glob traits")[..], &[t]);
    assert_eq!(&traits_exported_for::<&str, _>(&all, a, module, g).expect("foreign glob")[..], &[t]);
    assert_eq!(traits_exported_for::<&str, _>(&all, a, k0.root_module(), g).expect("same crate").len(), 2);

    let missing = |origin: ItemKey, target: ItemKey, layer: Unheld| {
        Some(PathError { module: origin, at: 0, why: Why::NotRead { module: target, layer } })
    };
    let without_k0 = RecordNames::new(&keys[1..], Loaded(bytes[1..].to_vec()), g);
    let glob = missing(prelude, a, Unheld::Glob);
    assert_eq!(traits_in_scope::<&str, _>(&without_k0, prelude, g).err(), glob);
    assert_eq!(traits_exported_for::<&str, _>(&without_k0, prelude, module, g).err(), missing(module, a, Unheld::Glob));
    // Reached via both a local glob and the prelude: local glob takes precedence.
    assert_eq!(traits_in_scope::<&str, _>(&without_k0, both, g).err(), missing(both, a, Unheld::Glob));

    let user_only = RecordNames::new(&keys[2..], Loaded(bytes[2..].to_vec()), g);
    for (world, target) in [(&user_only, prelude), (&without_k0, a)] {
        assert_eq!(traits_in_scope::<&str, _>(world, module, g).err(), missing(module, target, Unheld::Prelude { builtin: None }));
        assert!(traits_exported_for::<&str, _>(world, module, both, g).expect("no re-export of the prelude").is_empty());
    }
    assert_eq!(traits_in_scope::<&str, _>(&user_only, prelude, g).err(), missing(prelude, prelude, Unheld::Step));
    assert_eq!(traits_exported_for::<&str, _>(&user_only, prelude, module, g).err(), missing(module, prelude, Unheld::Step));
}

/// One side of the edit: each crate's names record, opened, and its cell table; and the
/// table with the items record's cells and a `Whole(Items)` over its bytes.
pub(super) struct Side {
    pub(super) bytes: Vec<&'static [u8]>,
    pub(super) keys: Vec<CrateItemKey>,
    tables: Vec<Vec<u8>>,
    with_items: Vec<Vec<u8>>,
    items: Vec<&'static [u8]>,
}

impl Side {
    pub(super) fn solve(texts: &'static Texts) -> Side {
        let bump = super::SyncFrame::leaked();
        let g = bump.alloc();
        let inputs = [input("k0", "/k0/lib.rs", &[]), input("k1", "/k1/lib.rs", &[("k0", 0)])];
        let (solved, _) = resolve_by_records(&inputs, Sysroot::default(), texts, &Serial, &Ready::serial(WAIT), bump).unwrap_or_else(|e| panic!("solve: {e:?}"));
        let mut side = Side { bytes: Vec::new(), keys: Vec::new(), tables: Vec::new(), with_items: Vec::new(), items: Vec::new() };
        for (i, s) in solved.iter().enumerate() {
            assert!(s.names.notes.is_empty(), "crate {i}: notes {:?}", s.names.notes);
            let bytes = aligned(&encode(blaze_own::Arena::of(bump), s.names).unwrap_or_else(|e| panic!("encode: {e:?}")), bump);
            let record = side.record_of(bytes);
            side.tables.push(table(&record, None, &[], g).unwrap_or_else(|e| panic!("crate {i}'s cell table: {e:?}")).to_vec());
            let items_bytes = aligned(&items_encode(s.names, g).unwrap_or_else(|e| panic!("items encode: {e:?}")), bump);
            let text: &'static str = texts.0[i][0].1;
            let items = super::items_record::one_file(items_bytes, text, bump);
            side.items.push(items_bytes);
            let wholes = [(Section::Items, items_bytes)];
            let read = move |of: TextOf<'_>| -> Option<&'static str> { matches!(of, TextOf::File { index: 0, .. }).then_some(text) };
            let cells = table(&record, Some((&items, &read)), &wholes, g).unwrap_or_else(|e| panic!("crate {i}'s items cells: {e:?}"));
            if texts.0[i].len() == 1 {
                let direct = crate::names_cells::crate_table(s.names, bytes, items_bytes, &wholes, bump).expect("solved cells");
                assert_eq!(direct[..], cells[..], "crate {i}'s solved outline and FileItems yield different cells");
            }
            side.with_items.push(cells.to_vec());
            side.keys.push(s.names.key);
            side.bytes.push(bytes);
        }
        side
    }

    fn record_of(&self, bytes: &'static [u8]) -> NamesRecord<'static> {
        NamesRecord::open(Verified::check(bytes).unwrap_or_else(|e| panic!("a record does not check: {e:?}")))
    }

    pub(super) fn record(&self, krate: usize) -> NamesRecord<'static> {
        self.record_of(self.bytes[krate])
    }

    /// The crate a cell is of, by its keys' prefix.
    fn crate_of(&self, cell: NameCell) -> Option<usize> {
        self.keys.iter().position(|k| k.prefix() == cell.crate_prefix())
    }

    /// What the cell holds on this side, from the table.
    fn seen(&self, key: [u8; 16], cell: NameCell) -> Option<ContentId> {
        let krate = self.crate_of(cell)?;
        seen_in(&self.tables[krate], key).unwrap_or_else(|e| panic!("crate {krate}'s table: {e:?}"))
    }
}

/// The keys of the rows two tables do not share: a cell added, gone or holding another digest.
fn moved(before: &[u8], after: &[u8]) -> Vec<[u8; 16]> {
    let rows = |t: &[u8]| -> Vec<([u8; 16], [u8; 16])> {
        t.chunks_exact(crate::names_cells::TABLE_ROW)
            .map(|r| {
                let (mut k, mut d) = ([0; 16], [0; 16]);
                k.copy_from_slice(&r[..16]);
                d.copy_from_slice(&r[16..]);
                (k, d)
            })
            .collect()
    };
    let (b, a) = (rows(before), rows(after));
    let mut out: Vec<[u8; 16]> = b.iter().filter(|r| !a.contains(r)).chain(a.iter().filter(|r| !b.contains(r))).map(|r| r.0).collect();
    out.sort_unstable();
    out.dedup();
    out
}

pub(super) fn family() -> Vec<(PathKind, Vec<&'static str>)> {
    let leaves = ["a", "b", "c", "m", "S", "T", "f", "g", "E", "V", "W", "k0", "added", "missing"];
    let mut all = Vec::new();
    for n in leaves {
        all.push((PathKind::Plain, std::vec![n]));
        all.push((PathKind::Crate, std::vec![n]));
        all.push((PathKind::Abs, std::vec!["k0", n]));
        for a in ["a", "c", "m", "E", "super", "self"] {
            all.push((PathKind::Plain, std::vec![a, n]));
            all.push((PathKind::Crate, std::vec![a, n]));
            all.push((PathKind::Plain, std::vec!["k0", a, n]));
        }
    }
    all
}

/// Every walk of the family from every module of both crates, before and after: the walks
/// whose answer moved with no logged cell moved, those whose cells disagree between the table
/// and the record, and how many walks consulted a moved cell. `drop_bindings`: the control,
/// the logs' binding cells left out.
fn judge(before: &Side, after: &Side, drop_bindings: bool) -> (Vec<std::string::String>, Vec<std::string::String>, usize, usize) {
    let g = blaze_own::testing::heap().alloc();
    let world_before = RecordNames::new(&before.keys, Loaded(before.bytes.clone()), g);
    let world_after = RecordNames::new(&after.keys, Loaded(after.bytes.clone()), g);
    let (mut unsound, mut disagree, mut dirtied, mut walks) = (Vec::new(), Vec::new(), 0, 0);
    for krate in 0..before.keys.len() {
        let modules: Vec<ItemKey> = before.record(krate).modules().collect();
        for module in modules {
            for (kind, segments) in family() {
                for ns in [Namespace::Types, Namespace::Values] {
                    walks += 1;
                    let written = Written { kind, segments: &segments };
                    let log = Log::new(g);
                    let logged = Logged { world: &world_before, log: &log };
                    let was = path(&logged, module, ns, written, g);
                    let now = path(&world_after, module, ns, written, g);
                    let cells = log.cells(g);
                    let mut any_moved = false;
                    for (key, cell) in cells.iter() {
                        if drop_bindings && matches!(cell, NameCell::Binding { .. }) {
                            continue;
                        }
                        let seen = before.seen(*key, *cell);
                        let by_record = before.crate_of(*cell).and_then(|k| seen_by_record(&before.record(k), None, &[], *cell).unwrap_or_else(|e| panic!("{cell:?}: {e:?}")));
                        if seen != by_record {
                            disagree.push(format!("{cell:?}: table {seen:?}, record {by_record:?}"));
                        }
                        any_moved |= seen != after.seen(*key, *cell);
                    }
                    if was != now && !any_moved {
                        unsound.push(format!("crate {krate} module {module:?} `{kind:?} {}` {ns:?}: {was:?} then {now:?}", segments.join("::")));
                    }
                    dirtied += usize::from(any_moved);
                }
            }
        }
    }
    (unsound, disagree, dirtied, walks)
}

#[test]
fn a_private_fn_added_moves_its_own_binding_cell_alone() {
    let (before, after) = (Side::solve(&BEFORE), Side::solve(&AFTER));
    assert_eq!(before.keys, after.keys, "the crates' keys moved with a private fn");
    let a = {
        let g = blaze_own::testing::heap().alloc();
        let root = before.record(0).root_module();
        let found = path(&before.record(0), root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["a"] }, g);
        found.expect("resolve name").whole(1).unwrap_or_else(|| panic!("k0 has no module `a`: {found:?}")).key
    };
    let added = NameCell::Binding { module: a, name: cell_key(Namespace::Values, "added") }.key();
    let k0 = moved(&before.tables[0], &after.tables[0]);
    let k1 = moved(&before.tables[1], &after.tables[1]);
    std::println!("NAMES CELLS: a private fn added moved {} cell(s) of k0 (floor 1), {} of k1 (floor 0)", k0.len(), k1.len());
    let mut named: Vec<NameCell> = std::vec![NameCell::Root { krate: before.keys[0].prefix() }];
    named.extend(before.record(0).modules().map(|module| NameCell::Module { module }));
    named.extend(before.record(0).enums().map(|owner| NameCell::Variants { owner }));
    let which: Vec<std::string::String> = k0.iter().map(|k| named.iter().find(|c| c.key() == *k).map_or(format!("{k:?}"), |c| format!("{c:?}"))).collect();
    assert_eq!(k0, std::vec![added], "k0's moved cells are not the new binding's alone: {which:?}");
    assert!(k1.is_empty(), "k1's cells moved: {k1:?}");

    // The items cells: the new item's row and the coarse whole section; no other item's row
    // (an item's place is not its cell).
    let z = path(&after.record(0), a, Namespace::Values, Written { kind: PathKind::Plain, segments: &["added"] }, blaze_own::testing::heap().alloc());
    let z = z.expect("resolve name").whole(1).unwrap_or_else(|| panic!("`added` does not resolve in `a`: {z:?}")).key;
    // `mod a { .. }` as an item of the items record: its row's key, not its scope's.
    let a_item = {
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let items = super::items_record::one_file(after.items[0], K0_ADDED, erased.bump());
        (0..items.items()).filter_map(|i| items.item_at(i).expect("read item row")).find(|row| row.kind == ItemKind::Module && row.name == Some("a")).map(|row| row.key)
    };
    let a_item = a_item.unwrap_or_else(|| panic!("k0's items record has no row of `mod a`"));
    // The row of `mod a` holds its head only (`module_head`): the fn added inside it moves the
    // module's own cells, never the parent's cell of that row.
    // And the new key's own `Beginning` (its 16-byte prefix now begins a key: lane ND).
    let mut floor = std::vec![added, NameCell::Item { key: z }.key(), NameCell::Beginning { first: first_16(z) }.key(), NameCell::Whole { krate: before.keys[0].prefix(), section: Section::Items }.key()];
    floor.sort_unstable();
    let items_moved = moved(&before.with_items[0], &after.with_items[0]);
    std::println!("NAMES CELLS: with the items record, {} cell(s) of k0 moved (floor 4: the binding, the item row, its prefix's beginning, the whole section)", items_moved.len());
    assert!(!items_moved.contains(&NameCell::Item { key: a_item }.key()), "the row of `mod a` moved with an item added inside it");
    let mut candidates: Vec<(std::string::String, [u8; 16])> = std::vec![("Item(added)".into(), NameCell::Item { key: z }.key()), ("Beginning(added)".into(), NameCell::Beginning { first: first_16(z) }.key())];
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let items_after = super::items_record::one_file(after.items[0], K0_ADDED, erased.bump());
    for i in 0..items_after.items() {
        if let Ok(Some(row)) = items_after.item_at(i) {
            candidates.push((format!("Item({:?} {:?})", row.kind, row.name), NameCell::Item { key: row.key }.key()));
            candidates.push((format!("Members({:?} {:?})", row.kind, row.name), NameCell::Members { owner: row.key }.key()));
        }
    }
    for (i, m) in before.record(0).modules().enumerate() {
        candidates.push((format!("Item(module {i}{})", if m == a { " = a" } else { "" }), NameCell::Item { key: m }.key()));
        candidates.push((format!("Members(module {i})"), NameCell::Members { owner: m }.key()));
    }
    let which: Vec<std::string::String> = items_moved.iter().map(|k| candidates.iter().find(|c| c.1 == *k).map_or(format!("{k:?}"), |c| c.0.clone())).collect();
    assert_eq!(items_moved, floor, "k0's moved cells with its items are not the floor: {which:?}");
    assert_eq!(before.with_items[1], after.with_items[1], "k1's items cells moved");

    let (unsound, disagree, dirtied, walks) = judge(&before, &after, false);
    std::println!("NAMES CELLS: {dirtied} of {walks} walks consulted a moved cell");
    assert!(unsound.is_empty(), "walks whose answer moved with no logged cell moved:\n{}", unsound.join("\n"));
    assert!(disagree.is_empty(), "cells whose table and record digests differ:\n{}", disagree.join("\n"));
    assert!(dirtied > 0, "no walk consulted the new binding: the family does not ask `added`");
}

/// A module's head ends at its body or its `;`, past attributes and comments whose brackets,
/// strings and braces would end it early.
#[test]
fn a_module_head_stops_at_its_body() {
    use crate::names_cells::module_head;
    let cases: [(&str, &str); 7] = [
        ("pub mod a { fn f() {} }", "pub mod a "),
        ("mod a;", "mod a"),
        ("#[cfg(x)] pub(crate) mod a {}", "#[cfg(x)] pub(crate) mod a "),
        ("#[doc = \"a { ; b\"] mod a {}", "#[doc = \"a { ; b\"] mod a "),
        ("#[doc = r#\"x\"{\"#] mod a {}", "#[doc = r#\"x\"{\"#] mod a "),
        ("/// a { b\n/* { /* ; */ } */ mod a {}", "/// a { b\n/* { /* ; */ } */ mod a "),
        ("#[x(y = '{')] mod a {}", "#[x(y = '{')] mod a "),
    ];
    for (text, head) in cases {
        assert_eq!(module_head(text), head, "the head of {text:?}");
    }
}

#[test]
fn control_a_get_not_logged_is_caught() {
    let (before, after) = (Side::solve(&BEFORE), Side::solve(&AFTER));
    let (unsound, _, _, _) = judge(&before, &after, true);
    assert!(!unsound.is_empty(), "the oracle did not see the binding cells left out of the logs");
}

/// THE HOLE `key_beginning` HAD (rule 21), at the cell level: two real keys (BLAKE3) cannot be
/// made to share 16 bytes in a fixture, so the keys here are made by hand. A body asking
/// `key_beginning(p)` is answered "the one key beginning so" only while no second key begins
/// so; the found path read only `Item(a)`, a row keyed by `a` alone, which a second key `b`
/// added with the prefix does not touch (it adds a row of its own key). `Beginning(p)` holds
/// every key beginning so, in each list, so adding `b` to any list moves it.
#[test]
fn a_second_key_with_a_prefix_moves_its_beginning() {
    let key = |tail: u8| {
        let mut bytes = [7u8; 32];
        bytes[20] = tail;
        ItemKey(ContentId(bytes))
    };
    let (a, b) = (key(1), key(2));
    let p = first_16(a);
    assert_eq!(p, first_16(b), "the two hand-made keys share their first 16 bytes");
    // The old read: `Item(a)` names `a` alone, and `b` is another cell.
    assert_ne!(NameCell::Item { key: a }.key(), NameCell::Item { key: b }.key());
    let one = beginning_digest(p, [&[a], &[], &[]]);
    assert!(one.is_some(), "a prefix one key begins is a row");
    for (list, lists) in [("items", [&[a, b][..], &[][..], &[][..]]), ("modules", [&[a][..], &[b][..], &[][..]]), ("variants", [&[a][..], &[][..], &[b][..]])] {
        assert_ne!(one, beginning_digest(p, lists), "a second key with the prefix in the {list} did not move `Beginning`");
    }
    // A key in another list is another answer (an item row is searched before a module row).
    assert_ne!(beginning_digest(p, [&[a], &[], &[]]), beginning_digest(p, [&[], &[a], &[]]));
    // No key beginning so: absent, and a key with another prefix leaves the cell alone.
    let mut other = [7u8; 32];
    other[3] = 9;
    let other = ItemKey(ContentId(other));
    assert_eq!(beginning_digest(p, [&[], &[], &[]]), None);
    assert_eq!(beginning_digest(p, [&[], &[other], &[]]), None);
    let mut sorted = [a, other];
    sorted.sort_unstable();
    assert_eq!(one, beginning_digest(p, [&sorted, &[], &[]]), "a key of another prefix moved `Beginning`");
}

/// k0 with a trait and an impl, so the member owners section has rows.
const K0_MEMBERS: &str = "#![no_core]
pub mod a {
    pub struct S;
    pub mod b {
        pub fn f() {}
        pub use super::S as T;
    }
}
pub mod c {
    pub use crate::a::b::*;
    pub use crate::a::*;
    pub enum E { V, W {} }
}
pub use c::E;
pub trait Tr {
    fn m(&self);
    const C: u8;
}
impl Tr for a::S {
    fn m(&self) {}
    const C: u8 = 0;
}
";

static MEMBERS: Texts = Texts(&[&[("/k0/lib.rs", K0_MEMBERS)], &[("/k1/lib.rs", K1)]]);

/// Every `Item`, `Members`, `MemberOf`, `VariantOf` and `Beginning` the records can name, found
/// and absent, holds the same digest in the table as read from the record by its own search
/// (`seen_by_record`, the cell's second home).
#[test]
fn the_items_search_cells_agree_with_the_record() {
    let side = Side::solve(&MEMBERS);
    let bump = super::SyncFrame::leaked();
    let (mut members, mut variants, mut beginnings, mut absent) = (0usize, 0usize, 0usize, 0usize);
    for krate in 0..side.keys.len() {
        let text: &'static str = MEMBERS.0[krate][0].1;
        let items = super::items_record::one_file(side.items[krate], text, bump);
        let read = move |of: TextOf<'_>| -> Option<&'static str> { matches!(of, TextOf::File { index: 0, .. }).then_some(text) };
        let record = side.record(krate);
        let wholes = [(Section::Items, side.items[krate])];
        let mut cells: Vec<NameCell> = Vec::new();
        let mut fake = [0xeeu8; 32];
        fake[..8].copy_from_slice(&side.keys[krate].prefix());
        let fake = ItemKey(ContentId(fake));
        cells.extend([NameCell::Item { key: fake }, NameCell::Members { owner: fake }]);
        cells.extend([NameCell::MemberOf { member: fake }, NameCell::VariantOf { variant: fake }, NameCell::Beginning { first: first_16(fake) }]);
        for i in 0..items.items() {
            if let Ok(Some(row)) = items.item_at(i) {
                cells.extend([NameCell::Item { key: row.key }, NameCell::Members { owner: row.key }]);
                cells.extend([NameCell::MemberOf { member: row.key }, NameCell::VariantOf { variant: row.key }, NameCell::Beginning { first: first_16(row.key) }]);
            }
        }
        for i in 0..items.modules() {
            if let Ok(Some(row)) = items.module_at(i) {
                cells.extend([NameCell::Item { key: row.key }, NameCell::Beginning { first: first_16(row.key) }]);
            }
        }
        for i in 0..items.variant_rows() {
            if let Ok(Some((variant, ..))) = items.variant_at(i) {
                cells.extend([NameCell::VariantOf { variant }, NameCell::Beginning { first: first_16(variant) }, NameCell::MemberOf { member: variant }]);
            }
        }
        for i in 0..items.owned_members() {
            if let Ok(Some(member)) = items.owned_key_at(i) {
                cells.extend([NameCell::MemberOf { member }, NameCell::VariantOf { variant: member }]);
            }
        }
        for cell in cells {
            let in_table = seen_in(&side.with_items[krate], cell.key()).unwrap_or_else(|e| panic!("crate {krate}'s table: {e:?}"));
            let by_record = seen_by_record(&record, Some((&items, &read)), &wholes, cell).unwrap_or_else(|e| panic!("{cell:?}: {e:?}"));
            assert_eq!(in_table, by_record, "crate {krate} {cell:?}: the table and the record disagree");
            match (cell, in_table) {
                (_, None) => absent += 1,
                (NameCell::MemberOf { .. }, Some(_)) => members += 1,
                (NameCell::VariantOf { .. }, Some(_)) => variants += 1,
                (NameCell::Beginning { .. }, Some(_)) => beginnings += 1,
                _ => {}
            }
        }
    }
    std::println!("NAMES CELLS: search cells found: {members} member, {variants} variant, {beginnings} beginning; {absent} absent");
    assert!(members >= 4, "the impl's and the trait's members are not all `MemberOf` rows: {members}");
    assert!(variants >= 2, "`E`'s variants are not `VariantOf` rows: {variants}");
    assert!(beginnings > 0 && absent > 0, "no beginning found ({beginnings}) or none absent ({absent})");
}

/// Foreign items written every way std and libc write them: by a macro call's expansion
/// (`decl!`), through a nested macro inside a `mod` (`outer!` calls `decl_static!`), by hand
/// with `extern "system"`, and by hand with a bare `extern`.
const FOREIGN: &str = r#"#![no_core]
macro_rules! decl { () => { extern "C" { fn abs(x: i32) -> i32; } } }
decl!();
macro_rules! decl_static { () => { extern { static environ: u8; } } }
macro_rules! outer { () => { decl_static!(); } }
pub mod m {
    outer!();
}
extern "system" { fn sys(); }
extern { fn bare(); }
pub fn own() {}
"#;

/// [`FOREIGN`] with the hand-written `extern "system"` block's string edited, nothing else.
const FOREIGN_EDITED: &str = r#"#![no_core]
macro_rules! decl { () => { extern "C" { fn abs(x: i32) -> i32; } } }
decl!();
macro_rules! decl_static { () => { extern { static environ: u8; } } }
macro_rules! outer { () => { decl_static!(); } }
pub mod m {
    outer!();
}
extern "C-unwind" { fn sys(); }
extern { fn bare(); }
pub fn own() {}
"#;

static FOREIGN_BEFORE: Texts = Texts(&[&[("/k0/lib.rs", FOREIGN)]]);
static FOREIGN_AFTER: Texts = Texts(&[&[("/k0/lib.rs", FOREIGN_EDITED)]]);

/// One crate solved: its names record's bytes and its items record's bytes.
fn foreign_side(texts: &'static Texts) -> (&'static [u8], &'static [u8]) {
    let bump = super::SyncFrame::leaked();
    let g = bump.alloc();
    let inputs = [input("k0", "/k0/lib.rs", &[])];
    let (solved, _) = resolve_by_records(&inputs, Sysroot::default(), texts, &Serial, &Ready::serial(WAIT), bump).unwrap_or_else(|e| panic!("solve: {e:?}"));
    let s = &solved[0];
    assert!(s.names.notes.is_empty(), "notes {:?}", s.names.notes);
    let names = aligned(&encode(blaze_own::Arena::of(bump), s.names).unwrap_or_else(|e| panic!("encode: {e:?}")), bump);
    let items = aligned(&items_encode(s.names, g).unwrap_or_else(|e| panic!("items encode: {e:?}")), bump);
    (names, items)
}

/// Each named item row of the record: (name, key, its text's place is an expansion, `foreign`).
fn foreign_rows(items: &ItemsRecord<'static>) -> Vec<(&'static str, ItemKey, bool, Option<&'static str>)> {
    let mut rows = Vec::new();
    for i in 0..items.items() {
        let row = items.item_at(i).unwrap_or_else(|e| panic!("item row {i}: {e:?}")).unwrap_or_else(|| panic!("item row {i} is absent"));
        if let Some(name) = row.name {
            let in_expansion = matches!(row.text.map(|t| t.at), Some(crate::resolve::At::Expansion(_)));
            rows.push((name, row.key, in_expansion, row.foreign));
        }
    }
    rows
}

/// THE RULE (F1, 2026-11-17): what a foreign item's ABI is, is a fact of the item, written once
/// by the names task into its items row, whoever wrote the item. Over records `extern_abi` was
/// refused for a bodiless fn or static an expansion wrote ("the expansion's outline is not made
/// again over records"), which stopped std's hello world.
///
/// Shows: (a) `abs`, written by `decl!`'s expansion, holds "C" and its text is the expansion's;
/// (b) `environ`, written two macros deep inside `mod m`, holds "C" (a bare `extern`) and is
/// an expansion's too, a static; (c) `sys` holds "system" and `bare` "C"; `own` (a fn with a
/// body, in no block) holds none. (e) the control: editing `sys`'s block string moves `sys`'s
/// `Item` cell and leaves `own`'s alone, and the row then holds "C-unwind".
///
/// A writer that read the ABI only from a file's outline fails (a) and (b); one that wrote
/// "C" for every block fails (c); an `Item` digest that left the field out fails (e).
#[test]
fn a_foreign_items_block_abi_is_in_its_row() {
    let g = super::SyncFrame::leaked();
    let (names_before, items_before) = foreign_side(&FOREIGN_BEFORE);
    let (names_after, items_after) = foreign_side(&FOREIGN_AFTER);
    let before = super::items_record::one_file(items_before, FOREIGN, g);
    let after = super::items_record::one_file(items_after, FOREIGN_EDITED, g);
    let rows = foreign_rows(&before);
    let find = |rows: &[(&'static str, ItemKey, bool, Option<&'static str>)], name: &str| -> (ItemKey, bool, Option<&'static str>) {
        rows.iter().find(|r| r.0 == name).map(|r| (r.1, r.2, r.3)).unwrap_or_else(|| panic!("no item row named `{name}` among {rows:?}"))
    };
    let (_, abs_in_expansion, abs) = find(&rows, "abs");
    assert!(abs_in_expansion, "`abs` is not placed in `decl!`'s expansion");
    assert_eq!(abs, Some("C"), "`abs` (an expansion's `extern \"C\"`)");
    let (_, environ_in_expansion, environ) = find(&rows, "environ");
    assert!(environ_in_expansion, "`environ` is not placed in `decl_static!`'s expansion");
    assert_eq!(environ, Some("C"), "`environ` (a bare `extern` two macros deep in `mod m`)");
    let (sys_key, _, sys) = find(&rows, "sys");
    assert_eq!(sys, Some("system"), "`sys` (a hand-written `extern \"system\"`)");
    assert_eq!(find(&rows, "bare").2, Some("C"), "`bare` (a hand-written bare `extern`)");
    let (own_key, _, own) = find(&rows, "own");
    assert_eq!(own, None, "`own` is in no `extern` block");

    // (e) The edit of the block's string, at the cell level.
    let rows_after = foreign_rows(&after);
    let (sys_key_after, _, sys_after) = find(&rows_after, "sys");
    assert_eq!(sys_after, Some("C-unwind"), "`sys` after its block's string was edited");
    let (own_key_after, ..) = find(&rows_after, "own");
    let digest = |names: &'static [u8], items_bytes: &'static [u8], text: &'static str, key: ItemKey| -> Option<ContentId> {
        let items = super::items_record::one_file(items_bytes, text, g);
        let record = NamesRecord::open(Verified::check(names).unwrap_or_else(|e| panic!("a record does not check: {e:?}")));
        let read = move |of: TextOf<'_>| -> Option<&'static str> { matches!(of, TextOf::File { index: 0, .. }).then_some(text) };
        let wholes = [(Section::Items, items_bytes)];
        seen_by_record(&record, Some((&items, &read)), &wholes, NameCell::Item { key }).unwrap_or_else(|e| panic!("the `Item` cell of {key:?}: {e:?}"))
    };
    let sys_was = digest(names_before, items_before, FOREIGN, sys_key);
    let sys_now = digest(names_after, items_after, FOREIGN_EDITED, sys_key_after);
    assert!(sys_was.is_some() && sys_now.is_some(), "`sys` has no `Item` cell");
    assert_ne!(sys_was, sys_now, "editing `sys`'s block ABI did not move its `Item` cell");
    assert_eq!(digest(names_before, items_before, FOREIGN, own_key), digest(names_after, items_after, FOREIGN_EDITED, own_key_after), "an edit of another item's block moved `own`'s `Item` cell");
    std::println!("FOREIGN ROWS: abs {abs:?} (expansion), environ {environ:?} (nested expansion), sys {sys:?} then {sys_after:?}, own {own:?}; sys key same across the edit: {}", sys_key == sys_key_after);
}

/// Editing the ABI string of an `extern` block that encloses a macro invocation (`extern "C" {
/// inner!(c_fn); }` -> `extern "system" { inner!(c_fn); }`) updates `ItemRow::foreign` and moves
/// the expanded item's `Item` cell while leaving unrelated items untouched.
#[test]
fn macro_inside_extern_block_keeps_foreign_abi_and_moves_cell_on_abi_edit() {
    const BEFORE: &str = "\
#![no_core]
macro_rules! inner {
    ($name:ident) => { #[link_name = \"sym_v1\"] fn $name(); };
}
macro_rules! outer {
    ($name:ident) => { inner!($name); };
}
extern \"C\" {
    inner!(c_fn);
}
extern \"C-unwind\" {
    outer!(unwind_fn);
}
pub fn own() {}
";
    const AFTER: &str = "\
#![no_core]
macro_rules! inner {
    ($name:ident) => { #[link_name = \"sym_v1\"] fn $name(); };
}
macro_rules! outer {
    ($name:ident) => { inner!($name); };
}
extern \"system\" {
    inner!(c_fn);
}
extern \"C-unwind\" {
    outer!(unwind_fn);
}
pub fn own() {}
";
    static T_BEFORE: Texts = Texts(&[&[("/k0/lib.rs", BEFORE)]]);
    static T_AFTER: Texts = Texts(&[&[("/k0/lib.rs", AFTER)]]);

    let g = super::SyncFrame::leaked();
    let (names_before, items_before) = foreign_side(&T_BEFORE);
    let (names_after, items_after) = foreign_side(&T_AFTER);
    let before = super::items_record::one_file(items_before, BEFORE, g);
    let after = super::items_record::one_file(items_after, AFTER, g);
    let rows_before = foreign_rows(&before);
    let rows_after = foreign_rows(&after);
    let find = |rows: &[(&'static str, ItemKey, bool, Option<&'static str>)], name: &str| {
        rows.iter().find(|r| r.0 == name).map(|r| (r.1, r.2, r.3)).unwrap_or_else(|| panic!("no item row `{name}` in {rows:?}"))
    };

    let (c_key_before, c_in_exp, c_abi_before) = find(&rows_before, "c_fn");
    assert!(c_in_exp, "`c_fn` must live in `inner!`'s expansion");
    assert_eq!(c_abi_before, Some("C"), "`c_fn` inherits enclosing `extern \"C\"`");

    let (_, unwind_in_exp, unwind_abi) = find(&rows_before, "unwind_fn");
    assert!(unwind_in_exp, "`unwind_fn` must live in nested `outer! -> inner!`'s expansion");
    assert_eq!(unwind_abi, Some("C-unwind"), "`unwind_fn` inherits enclosing `extern \"C-unwind\"` across nested macros");

    let (own_key_before, _, own_abi) = find(&rows_before, "own");
    assert_eq!(own_abi, None, "`own` is not inside an `extern` block");

    let (c_key_after, _, c_abi_after) = find(&rows_after, "c_fn");
    assert_eq!(c_abi_after, Some("system"), "editing enclosing `extern` block ABI updates `c_fn`'s row");
    let (own_key_after, ..) = find(&rows_after, "own");

    let digest = |names: &'static [u8], items_bytes: &'static [u8], text: &'static str, key: ItemKey| -> Option<ContentId> {
        let items = super::items_record::one_file(items_bytes, text, g);
        let record = NamesRecord::open(Verified::check(names).unwrap_or_else(|e| panic!("a record does not check: {e:?}")));
        let read = move |of: TextOf<'_>| -> Option<&'static str> { matches!(of, TextOf::File { index: 0, .. }).then_some(text) };
        let wholes = [(Section::Items, items_bytes)];
        seen_by_record(&record, Some((&items, &read)), &wholes, NameCell::Item { key }).unwrap_or_else(|e| panic!("the `Item` cell of {key:?}: {e:?}"))
    };
    let c_was = digest(names_before, items_before, BEFORE, c_key_before);
    let c_now = digest(names_after, items_after, AFTER, c_key_after);
    assert!(c_was.is_some() && c_now.is_some(), "`c_fn` must have an `Item` cell");
    assert_ne!(c_was, c_now, "editing the enclosing `extern` block's ABI must move `c_fn`'s `Item` cell");
    assert_eq!(digest(names_before, items_before, BEFORE, own_key_before), digest(names_after, items_after, AFTER, own_key_after));
}

#[test]
fn impl_rows_and_files_cells_stand_on_private_fn_and_move_on_own_change() {
    const BASE: &str = "#![no_core]\npub struct S;\nimpl S { pub fn a() {} }\n";
    const WITH_PRIV_FN: &str = "#![no_core]\npub struct S;\nimpl S { pub fn a() {} }\nfn __priv() {}\n";
    const WITH_IMPL: &str = "#![no_core]\npub struct S;\nimpl S { pub fn a() {} }\nimpl S { pub fn b() {} }\n";
    const WITH_FILE: &str = "#![no_core]\npub struct S;\nimpl S { pub fn a() {} }\nmod extra;\n";
    const DEP: &str = "#![no_core]\npub fn dep() {}\n";

    static T_BASE: Texts = Texts(&[&[("/k0/lib.rs", BASE)], &[("/k1/lib.rs", DEP)]]);
    static T_PRIV: Texts = Texts(&[&[("/k0/lib.rs", WITH_PRIV_FN)], &[("/k1/lib.rs", DEP)]]);
    static T_IMPL: Texts = Texts(&[&[("/k0/lib.rs", WITH_IMPL)], &[("/k1/lib.rs", DEP)]]);
    static T_FILE: Texts = Texts(&[&[("/k0/lib.rs", WITH_FILE), ("/k0/extra.rs", "")], &[("/k1/lib.rs", DEP)]]);

    let base = Side::solve(&T_BASE);
    let priv_fn = Side::solve(&T_PRIV);
    let with_impl = Side::solve(&T_IMPL);
    let with_file = Side::solve(&T_FILE);

    let krate = base.keys[0].prefix();
    let impl_cell = NameCell::ImplRows { krate };
    let files_cell = NameCell::Files { krate };

    let lookup = |side: &Side, cell: NameCell| -> Option<ContentId> {
        let table_val = seen_in(&side.with_items[0], cell.key()).expect("seen_in");
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let items = super::items_record::one_file(side.items[0], "", erased.bump());
        let record = side.record(0);
        let read = |_: TextOf<'_>| -> Option<&str> { None };
        let wholes = [(Section::Items, side.items[0])];
        let rec_val = seen_by_record(&record, Some((&items, &read)), &wholes, cell).expect("seen_by_record");
        assert_eq!(table_val, rec_val, "table and seen_by_record disagree on {cell:?}");
        table_val
    };

    let base_impl = lookup(&base, impl_cell);
    let base_files = lookup(&base, files_cell);
    assert!(base_impl.is_some(), "crate with an impl has an ImplRows cell");
    assert!(base_files.is_some(), "crate with a file has a Files cell");

    assert_eq!(lookup(&priv_fn, impl_cell), base_impl, "adding a private fn must not move ImplRows");
    assert_eq!(lookup(&priv_fn, files_cell), base_files, "adding a private fn must not move Files");

    assert_ne!(lookup(&with_impl, impl_cell), base_impl, "adding an impl must move ImplRows");
    assert_eq!(lookup(&with_impl, files_cell), base_files, "adding an impl must not move Files");

    assert_eq!(lookup(&with_file, impl_cell), base_impl, "adding an empty module file must not move ImplRows");
    assert_ne!(lookup(&with_file, files_cell), base_files, "adding a module file must move Files");
}

#[test]
fn extensions_and_cfg_atoms_cells_stand_on_private_fn_and_move_on_own_change() {
    const BASE: &str = "#![no_core]\npub fn a() {}\n";
    const WITH_PRIV_FN: &str = "#![no_core]\npub fn a() {}\nfn __priv() {}\n";
    const WITH_UNIQ: &str = "#![no_core]\n#![blaze::uniq]\npub fn a() {}\n";
    const WITH_UNIQ_RECORDS: &str = "#![no_core]\n#![blaze::uniq]\n#![blaze::records]\npub fn a() {}\n";

    let lookup = |src: &'static str, cell_of: &dyn Fn([u8; 8]) -> NameCell| -> Option<ContentId> {
        let solved = super::items_record::solve_one(src, None);
        let bump = super::SyncFrame::leaked();
        let g = bump.alloc();
        let names_bytes = aligned(&encode(blaze_own::Arena::of(bump), solved).expect("encode names"), bump);
        let items_bytes = aligned(&items_encode(solved, g).expect("encode items"), bump);
        let wholes = [(Section::Items, items_bytes)];
        let tbl = crate::names_cells::crate_table(solved, names_bytes, items_bytes, &wholes, bump).expect("crate_table");
        let cell = cell_of(solved.key.prefix());
        let table_val = seen_in(&tbl, cell.key()).expect("seen_in");
        let record = NamesRecord::open(Verified::check(names_bytes).expect("verify names"));
        let mut items = crate::items_record::ItemsRecord::open(items_bytes, g).expect("open items");
        items.use_solved_texts(solved, bump);
        let read = |of: TextOf<'_>| -> Option<&str> {
            match of {
                TextOf::File { index: 0, .. } => Some(src),
                _ => None,
            }
        };
        let rec_val = seen_by_record(&record, Some((&items, &read)), &wholes, cell).expect("seen_by_record");
        assert_eq!(table_val, rec_val, "crate_table and seen_by_record disagree on {cell:?}");
        table_val
    };

    assert_eq!(lookup(BASE, &|krate| NameCell::Extensions { krate }), None, "plain crate has absent Extensions cell");
    assert_eq!(lookup(WITH_PRIV_FN, &|krate| NameCell::Extensions { krate }), None, "adding private fn keeps Extensions absent");
    let base_cfg = lookup(BASE, &|krate| NameCell::CfgAtoms { krate });
    assert_eq!(lookup(WITH_PRIV_FN, &|krate| NameCell::CfgAtoms { krate }), base_cfg, "adding private fn must not move CfgAtoms");

    let uniq_ext = lookup(WITH_UNIQ, &|krate| NameCell::Extensions { krate });
    assert!(uniq_ext.is_some(), "#![blaze::uniq] defines Extensions cell");
    let both_ext = lookup(WITH_UNIQ_RECORDS, &|krate| NameCell::Extensions { krate });
    assert!(both_ext.is_some() && both_ext != uniq_ext, "adding #![blaze::records] moves Extensions cell");
}

#[test]
fn exports_cell_is_absent_without_exports_and_moves_only_on_exported_fns() {
    const BASE: &str = "#![no_core]\npub fn a() {}\nunsafe extern \"C\" { fn ext(); }\n";
    const WITH_PRIV: &str = "#![no_core]\npub fn a() {}\nfn priv_helper() {}\nunsafe extern \"C\" { fn ext(); }\n";
    const WITH_NO_MANGLE: &str = "#![no_core]\n#[unsafe(no_mangle)] pub unsafe extern \"C\" fn f() {}\n";
    const WITH_NO_MANGLE_AND_PRIV: &str = "#![no_core]\n#[unsafe(no_mangle)] pub unsafe extern \"C\" fn f() {}\nfn unrelated() {}\n";
    const WITH_EXPORT_NAME: &str = "#![no_core]\n#[unsafe(export_name = \"f\")] pub unsafe extern \"C\" fn impl_f() {}\n";

    let lookup = |src: &'static str| -> Option<ContentId> {
        let solved = super::items_record::solve_one(src, None);
        let bump = super::SyncFrame::leaked();
        let g = bump.alloc();
        let names_bytes = aligned(&encode(blaze_own::Arena::of(bump), solved).expect("encode names"), bump);
        let items_bytes = aligned(&items_encode(solved, g).expect("encode items"), bump);
        let wholes = [(Section::Items, items_bytes)];
        let tbl = crate::names_cells::crate_table(solved, names_bytes, items_bytes, &wholes, bump).expect("crate_table");
        let cell = NameCell::Exports { krate: solved.key.prefix() };
        let table_val = seen_in(&tbl, cell.key()).expect("seen_in");
        let record = NamesRecord::open(Verified::check(names_bytes).expect("verify names"));
        let mut items = crate::items_record::ItemsRecord::open(items_bytes, g).expect("open items");
        items.use_solved_texts(solved, bump);
        let read = |of: TextOf<'_>| -> Option<&str> {
            match of {
                TextOf::File { index: 0, .. } => Some(src),
                _ => None,
            }
        };
        let rec_val = seen_by_record(&record, Some((&items, &read)), &wholes, cell).expect("seen_by_record");
        assert_eq!(table_val, rec_val, "crate_table and seen_by_record disagree on Exports");
        table_val
    };

    assert_eq!(lookup(BASE), None, "crate with only extern decl has absent Exports cell");
    assert_eq!(lookup(WITH_PRIV), None, "adding private fn keeps Exports cell absent");
    let d1 = lookup(WITH_NO_MANGLE);
    assert!(d1.is_some(), "#[unsafe(no_mangle)] fn defines Exports cell");
    assert_eq!(lookup(WITH_NO_MANGLE_AND_PRIV), d1, "adding unrelated private fn must not move Exports cell");
    let d2 = lookup(WITH_EXPORT_NAME);
    assert!(d2.is_some() && d2 != d1, "changing exported fn to #[export_name] must move Exports cell");
}

#[test]
fn wasm_import_module_flag_is_recorded_and_moves_item_cell() {
    const PLAIN: &str = "#![no_core]\nunsafe extern \"C\" { fn unlink(p: *const u8) -> i32; }\n";
    const WASM_IMP: &str = "#![no_core]\n#[link(wasm_import_module = \"blaze_seed\")]\nunsafe extern \"C\" { fn unlink(p: *const u8) -> i32; }\n";
    static T_PLAIN: Texts = Texts(&[&[("/k0/lib.rs", PLAIN)]]);
    static T_WASM: Texts = Texts(&[&[("/k0/lib.rs", WASM_IMP)]]);

    let g = super::SyncFrame::leaked();
    let (names_plain, items_plain) = foreign_side(&T_PLAIN);
    let (names_wasm, items_wasm) = foreign_side(&T_WASM);
    let rec_plain = super::items_record::one_file(items_plain, PLAIN, g);
    let rec_wasm = super::items_record::one_file(items_wasm, WASM_IMP, g);
    let find_unlink = |rec: &ItemsRecord<'static>| {
        (0..rec.items())
            .filter_map(|i| rec.item_at(i).expect("read item row"))
            .find(|r| r.name == Some("unlink"))
            .expect("unlink row")
    };
    let row_plain = find_unlink(&rec_plain);
    let row_wasm = find_unlink(&rec_wasm);
    assert!(!row_plain.wasm_import, "plain extern must have wasm_import = false");
    assert!(row_wasm.wasm_import, "#[link(wasm_import_module = ...)] extern must have wasm_import = true");

    let digest = |names: &'static [u8], items_bytes: &'static [u8], text: &'static str, key: ItemKey| -> Option<ContentId> {
        let items = super::items_record::one_file(items_bytes, text, g);
        let record = NamesRecord::open(Verified::check(names).expect("names"));
        let read = move |of: TextOf<'_>| -> Option<&'static str> { matches!(of, TextOf::File { index: 0, .. }).then_some(text) };
        let wholes = [(Section::Items, items_bytes)];
        seen_by_record(&record, Some((&items, &read)), &wholes, NameCell::Item { key }).expect("item cell")
    };
    assert_ne!(
        digest(names_plain, items_plain, PLAIN, row_plain.key),
        digest(names_wasm, items_wasm, WASM_IMP, row_wasm.key),
        "toggling #[link(wasm_import_module = ...)] must move the item's Item cell"
    );
}

/// Rearch Lane R3: moving `pub mod pointer;` -> `pub use k_data::pointer;` in a root dependency
/// crate (`bstd`) keeps the exact same public API (`bstd::pointer::Ptr`) and removes `pointer.rs`:
/// - Explicit readers (`use bstd::mem::Alloc;` / `bstd::mem::Alloc`) depend ONLY on `bstd`'s
///   per-symbol `NameCell::Binding { bstd_root, "mem" }` and `Binding { bstd_mem, "Alloc" }`,
///   NEVER on `NameCell::Module { bstd_root }` or `NameCell::Files { bstd }`, so ZERO of their
///   cells move!
/// - `CrateScope::dep_export_reads()` and `dep_module_reads()` record explicit imports as
///   per-symbol `DepExportRead::Symbol` / non-structural `ModBloom` reads rather than structural
///   module/glob reads.
/// - Rule 21 soundness: referencing `bstd::pointer::Ptr`, shadowing a name in a glob-imported
///   module (`use bstd::*;`), or adding a glob edge / trait to `bstd` DOES invalidate the reader;
///   planted-bug control verifies dropping `NameCell::Module` from glob walks misses glob additions.
#[test]
fn moving_pub_mod_to_pub_use_in_dep_cuts_off_unrelated_explicit_readers_and_invalidates_referenced_and_glob_readers() {
    const K_DATA: &str = "#![no_core]
pub mod pointer {
    pub struct Ptr;
}
pub struct FromExtraGlob;
";
    const BSTD_BEFORE: &str = "#![no_core]
pub mod mem {
    pub struct Alloc;
}
pub mod pointer;
";
    const BSTD_POINTER_RS: &str = "pub struct Ptr;\n";
    const BSTD_AFTER: &str = "#![no_core]
pub mod mem {
    pub struct Alloc;
}
pub use k_data::pointer;
";
    const BSTD_WITH_GLOB: &str = "#![no_core]
pub mod mem {
    pub struct Alloc;
}
pub use k_data::pointer;
pub use k_data::*;
";
    const BSTD_WITH_SHADOW: &str = "#![no_core]
pub mod mem {
    pub struct Alloc;
}
pub use k_data::pointer;
pub struct Shadowed;
";
    const BSTD_WITH_TRAIT: &str = "#![no_core]
pub mod mem {
    pub struct Alloc;
}
pub use k_data::pointer;
pub trait AddedTrait {}
";
    const EXPLICIT_CONSUMER: &str = "#![no_core]
pub use bstd::mem::Alloc;
";
    const GLOB_CONSUMER: &str = "#![no_core]
pub mod g {
    pub use bstd::*;
}
";

    static BEFORE_TEXTS: Texts = Texts(&[
        &[("/k_data/lib.rs", K_DATA)],
        &[("/bstd/lib.rs", BSTD_BEFORE), ("/bstd/pointer.rs", BSTD_POINTER_RS)],
        &[("/explicit/lib.rs", EXPLICIT_CONSUMER)],
        &[("/glob/lib.rs", GLOB_CONSUMER)],
    ]);
    static AFTER_TEXTS: Texts = Texts(&[
        &[("/k_data/lib.rs", K_DATA)],
        &[("/bstd/lib.rs", BSTD_AFTER)],
        &[("/explicit/lib.rs", EXPLICIT_CONSUMER)],
        &[("/glob/lib.rs", GLOB_CONSUMER)],
    ]);
    static WITH_GLOB_TEXTS: Texts = Texts(&[
        &[("/k_data/lib.rs", K_DATA)],
        &[("/bstd/lib.rs", BSTD_WITH_GLOB)],
        &[("/explicit/lib.rs", EXPLICIT_CONSUMER)],
        &[("/glob/lib.rs", GLOB_CONSUMER)],
    ]);
    static WITH_SHADOW_TEXTS: Texts = Texts(&[
        &[("/k_data/lib.rs", K_DATA)],
        &[("/bstd/lib.rs", BSTD_WITH_SHADOW)],
        &[("/explicit/lib.rs", EXPLICIT_CONSUMER)],
        &[("/glob/lib.rs", GLOB_CONSUMER)],
    ]);
    static WITH_TRAIT_TEXTS: Texts = Texts(&[
        &[("/k_data/lib.rs", K_DATA)],
        &[("/bstd/lib.rs", BSTD_WITH_TRAIT)],
        &[("/explicit/lib.rs", EXPLICIT_CONSUMER)],
        &[("/glob/lib.rs", GLOB_CONSUMER)],
    ]);

    struct World4 {
        bytes: Vec<&'static [u8]>,
        keys: Vec<CrateItemKey>,
        tables: Vec<Vec<u8>>,
        explicit_dep_modules: Vec<crate::asked::DepModuleRead>,
        explicit_dep_exports: Vec<crate::asked::DepExportRead>,
    }

    impl World4 {
        fn solve(texts: &'static Texts) -> Self {
            let bump = super::SyncFrame::leaked();
            let g = bump.alloc();
            let inputs = [
                input("k_data", "/k_data/lib.rs", &[]),
                input("bstd", "/bstd/lib.rs", &[("k_data", 0)]),
                input("explicit", "/explicit/lib.rs", &[("bstd", 1)]),
                input("glob", "/glob/lib.rs", &[("bstd", 1)]),
            ];
            let (solved, _) = resolve_by_records(&inputs, Sysroot::default(), texts, &Serial, &Ready::serial(WAIT), bump)
                .unwrap_or_else(|e| panic!("solve: {e:?}"));
            let mut bytes = Vec::new();
            let mut keys = Vec::new();
            let mut tables = Vec::new();
            for (i, s) in solved.iter().enumerate() {
                assert!(s.names.notes.is_empty(), "crate {i}: notes {:?}", s.names.notes);
                let rec_bytes = aligned(&encode(blaze_own::Arena::of(bump), s.names).unwrap_or_else(|e| panic!("encode: {e:?}")), bump);
                let record = NamesRecord::open(Verified::check(rec_bytes).unwrap_or_else(|e| panic!("check: {e:?}")));
                tables.push(table(&record, None, &[], g).unwrap_or_else(|e| panic!("table: {e:?}")).to_vec());
                keys.push(s.names.key);
                bytes.push(rec_bytes);
            }
            let explicit_dep_modules = solved[2].dep_module_reads(g).to_vec();
            let explicit_dep_exports = solved[2].dep_export_reads(g).to_vec();
            World4 { bytes, keys, tables, explicit_dep_modules, explicit_dep_exports }
        }

        fn record(&self, idx: usize) -> NamesRecord<'static> {
            NamesRecord::open(Verified::check(self.bytes[idx]).unwrap_or_else(|e| panic!("record {idx}: {e:?}")))
        }

        fn seen(&self, cell: NameCell) -> Option<ContentId> {
            let idx = self.keys.iter().position(|k| k.prefix() == cell.crate_prefix())?;
            seen_in(&self.tables[idx], cell.key()).unwrap_or_else(|e| panic!("seen_in: {e:?}"))
        }
    }

    let before = World4::solve(&BEFORE_TEXTS);
    let after = World4::solve(&AFTER_TEXTS);
    let with_glob = World4::solve(&WITH_GLOB_TEXTS);
    let with_shadow = World4::solve(&WITH_SHADOW_TEXTS);
    let with_trait = World4::solve(&WITH_TRAIT_TEXTS);

    let g = blaze_own::testing::heap().alloc();
    let bstd_root = before.record(1).root_module();
    let bstd_prefix = before.keys[1].prefix();
    let explicit_root = before.record(2).root_module();
    let glob_mod = {
        let glob_root = before.record(3).root_module();
        path(&before.record(3), glob_root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["g"] }, g)
            .expect("glob mod `g`")
            .whole(1)
            .expect("whole `g`")
            .key
    };
    let bstd_mem = path(&before.record(1), bstd_root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["mem"] }, g)
        .expect("bstd::mem")
        .whole(1)
        .expect("whole mem")
        .key;

    // 1. Explicit `bstd::mem::Alloc` walk logs ONLY per-symbol `Binding` cells on `bstd`
    //    (NEVER `NameCell::Module { bstd_root }`) and ZERO logged cells move across
    //    `pub mod pointer;` -> `pub use k_data::pointer;`.
    let world_before = RecordNames::new(&before.keys, Loaded(before.bytes.clone()), g);
    let log_mem = Log::new(g);
    let logged_before = Logged { world: &world_before, log: &log_mem };
    let mem_res = path(
        &logged_before,
        explicit_root,
        Namespace::Types,
        Written { kind: PathKind::Plain, segments: &["bstd", "mem", "Alloc"] },
        g,
    );
    assert!(mem_res.is_ok(), "bstd::mem::Alloc must resolve: {mem_res:?}");
    let mem_cells = log_mem.cells(g);
    assert!(
        mem_cells.iter().any(|(_, c)| *c == NameCell::Binding { module: bstd_root, name: cell_key(Namespace::Types, "mem") }),
        "explicit walk must log per-symbol Binding(bstd_root, mem)"
    );
    assert!(
        mem_cells.iter().any(|(_, c)| *c == NameCell::Binding { module: bstd_mem, name: cell_key(Namespace::Types, "Alloc") }),
        "explicit walk must log per-symbol Binding(bstd_mem, Alloc)"
    );
    assert!(
        !mem_cells.iter().any(|(_, c)| *c == NameCell::Module { module: bstd_root }),
        "explicit hit in bstd_root must NOT log coarse NameCell::Module(bstd_root)"
    );
    assert!(
        !mem_cells.iter().any(|(_, c)| *c == NameCell::Module { module: bstd_mem }),
        "explicit hit in bstd_mem must NOT log coarse NameCell::Module(bstd_mem)"
    );
    for (_, cell) in mem_cells.iter() {
        assert_eq!(
            before.seen(*cell),
            after.seen(*cell),
            "unrelated `pub mod pointer;` -> `pub use k_data::pointer;` must move NO cell read by `bstd::mem::Alloc` (moved: {cell:?})"
        );
    }

    // 2. `CrateScope::dep_export_reads()` and `dep_module_reads()` for explicit `use bstd::mem::Alloc;`
    //    emit per-symbol reads on `bstd_root` (NOT structural `Module` reads!).
    assert!(
        before.explicit_dep_exports.contains(&crate::asked::DepExportRead::Symbol {
            crate_prefix: bstd_prefix,
            module: bstd_root,
            name: cell_key(Namespace::Types, "mem"),
        }),
        "explicit consumer must record per-symbol DepExportRead::Symbol(bstd_root, mem)"
    );
    assert!(
        !before.explicit_dep_exports.contains(&crate::asked::DepExportRead::Module {
            crate_prefix: bstd_prefix,
            module: bstd_root,
        }),
        "explicit consumer must NOT record structural DepExportRead::Module(bstd_root)"
    );
    let bstd_root_mod_read = before
        .explicit_dep_modules
        .iter()
        .find(|r| r.crate_prefix == bstd_prefix && r.module == Some(bstd_root))
        .expect("DepModuleRead for bstd_root");
    assert!(!bstd_root_mod_read.structural, "explicit import must not mark bstd_root structural");
    assert_eq!(
        bstd_root_mod_read.bloom,
        crate::names_cells::name_bloom_bits(Namespace::Types, "mem"),
        "explicit import Bloom must cover ONLY `mem`"
    );

    // 3. Rule 21 soundness: referencing `bstd::pointer::Ptr` DOES invalidate on the move.
    let log_ptr = Log::new(g);
    let logged_ptr = Logged { world: &world_before, log: &log_ptr };
    let ptr_res = path(
        &logged_ptr,
        explicit_root,
        Namespace::Types,
        Written { kind: PathKind::Plain, segments: &["bstd", "pointer", "Ptr"] },
        g,
    );
    assert!(ptr_res.is_ok(), "bstd::pointer::Ptr must resolve: {ptr_res:?}");
    let ptr_cells = log_ptr.cells(g);
    assert!(
        ptr_cells.iter().any(|(_, c)| before.seen(*c) != after.seen(*c)),
        "moving `pub mod pointer;` -> `pub use k_data::pointer;` MUST invalidate a reader of `bstd::pointer::Ptr`"
    );

    // 4. Rule 21 soundness (glob shadowing): looking up `Shadowed` in `glob_user` (`use bstd::*;`)
    //    fails before and succeeds once `bstd` adds `pub struct Shadowed;` — at least one logged
    //    cell (`Binding(bstd_root, Shadowed)`) MUST move.
    let world_after = RecordNames::new(&after.keys, Loaded(after.bytes.clone()), g);
    let world_shadow = RecordNames::new(&with_shadow.keys, Loaded(with_shadow.bytes.clone()), g);
    let log_shadow = Log::new(g);
    let logged_after = Logged { world: &world_after, log: &log_shadow };
    let before_shadow = path(&logged_after, glob_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["Shadowed"] }, g);
    let after_shadow = path(&world_shadow, glob_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["Shadowed"] }, g);
    assert!(before_shadow.is_err() && after_shadow.is_ok(), "adding Shadowed to globbed bstd must change resolution");
    let shadow_cells = log_shadow.cells(g);
    assert!(
        shadow_cells.iter().any(|(_, c)| after.seen(*c) != with_shadow.seen(*c)),
        "adding a shadowing item to globbed bstd MUST move a logged cell"
    );

    // 5. Rule 21 soundness (glob edge addition) + planted-bug control (Rule 23):
    //    looking up `FromExtraGlob` in `glob_user` misses before `pub use k_data::*;` and hits
    //    after. `LoggedScope::globs()` MUST log `NameCell::Module { bstd_root }`, which moves;
    //    dropping `NameCell::Module` (planted bug) misses the invalidation completely!
    let world_glob = RecordNames::new(&with_glob.keys, Loaded(with_glob.bytes.clone()), g);
    let log_glob = Log::new(g);
    let logged_glob = Logged { world: &world_after, log: &log_glob };
    let before_glob = path(&logged_glob, glob_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["FromExtraGlob"] }, g);
    let after_glob = path(&world_glob, glob_mod, Namespace::Types, Written { kind: PathKind::Plain, segments: &["FromExtraGlob"] }, g);
    assert!(before_glob.is_err() && after_glob.is_ok(), "adding `pub use k_data::*;` to bstd must change resolution");
    let glob_cells = log_glob.cells(g);
    assert!(
        glob_cells.iter().any(|(_, c)| *c == NameCell::Module { module: bstd_root }),
        "miss falling through to globs MUST log NameCell::Module(bstd_root)"
    );
    assert!(
        glob_cells.iter().any(|(_, c)| after.seen(*c) != with_glob.seen(*c)),
        "adding a glob edge to bstd MUST move a logged cell"
    );
    let planted_misses_glob = !glob_cells
        .iter()
        .filter(|(_, c)| !matches!(c, NameCell::Module { .. }))
        .any(|(_, c)| after.seen(*c) != with_glob.seen(*c));
    assert!(
        planted_misses_glob,
        "PLANTED CONTROL: dropping NameCell::Module from LoggedScope::globs() must miss `pub use k_data::*;`"
    );

    // 6. Rule 21 soundness (trait addition in globbed module): `traits_in_scope(glob_mod)` calls
    //    `each_trait` / `globs` on `bstd_root`, logging `NameCell::Module { bstd_root }`, which
    //    moves when `pub trait AddedTrait {}` is added to `bstd`.
    let log_traits = Log::new(g);
    let logged_traits = Logged { world: &world_after, log: &log_traits };
    let _ = crate::names::traits_in_scope::<&str, _>(&logged_traits, glob_mod, g).expect("traits_in_scope");
    let trait_cells = log_traits.cells(g);
    assert!(
        trait_cells.iter().any(|(_, c)| *c == NameCell::Module { module: bstd_root }),
        "traits_in_scope over `use bstd::*;` MUST log NameCell::Module(bstd_root)"
    );
    assert!(
        trait_cells.iter().any(|(_, c)| after.seen(*c) != with_trait.seen(*c)),
        "adding `pub trait AddedTrait` to globbed bstd MUST move a logged cell"
    );
}
