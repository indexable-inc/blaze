//! The record round-trips and refuses what is not its own; the shelf names what is wrong.

use blaze_fetch::pack::{Builder, Kind, Limits};
use blaze_fetch::{Mode, PackView};
use blaze_own::{AString, AVec, Alloc, BTreeMap, CollectIn};

use crate::record::{self, CrateIn, RecordRefused, Role, TargetIn, UnitIn, UnitKind};
use crate::shelf::{self, Shelf, What, Why};
use crate::{Hex, ToolchainId, ToolchainView, parse_hex};

/// The tests' root allocator (`blaze_own::testing`).
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn pack(files: &[(&str, &str)]) -> AVec<'static, u8> {
    let limits = Limits { most_files: 16, most_bytes: 1 << 20, most_path: 256 };
    let mut builder = Builder::new(Kind::Tree, [7; 32], limits, 0, heap()).expect("a builder");
    for (path, text) in files {
        builder.file(path, Mode::File, text.as_bytes()).expect("a file");
    }
    builder.finish().expect("a pack")
}

/// core, then bstd beneath it, in one target; returns the manifest and the packs.
fn sample() -> (AVec<'static, u8>, AVec<'static, AVec<'static, u8>>) {
    let library = pack(&[("core/src/lib.rs", "pub mod result;"), ("core/src/result.rs", "pub enum Result {}")]);
    let workspace = pack(&[("crates/blaze-std/src/lib.rs", "pub mod cx;")]);
    let digest = |p: &[u8]| shelf::pack_digest(p).expect("a pack's footer");
    let crates = [
        CrateIn {
            name: "core",
            version: "0.0.0",
            edition: "2024",
            lib: "core",
            root: "src/lib.rs",
            dir: "core",
            role: Role::Core,
            pack_kind: 3,
            pack_len: u64::try_from(library.len()).expect("pack length fits u64"),
            pack: digest(&library),
        },
        CrateIn {
            name: "blaze-std",
            version: "0.1.0",
            edition: "2024",
            lib: "bstd",
            root: "src/lib.rs",
            dir: "crates/blaze-std",
            role: Role::Bstd,
            pack_kind: 3,
            pack_len: u64::try_from(workspace.len()).expect("pack length fits u64"),
            pack: digest(&workspace),
        },
    ];
    let units = [
        UnitIn { krate: 0, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[], sysroot: crate::ImplicitSysroot::None },
        UnitIn { krate: 1, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &["default", "std"], deps: &[("core", 0)], sysroot: crate::ImplicitSysroot::Core },
    ];
    let cfg = [("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];
    let targets = [TargetIn { triple: "aarch64-apple-darwin", units: &units, cfg: &cfg }];
    let bytes = record::write(&crates, &targets, heap()).expect("a record");
    (bytes, blaze_own::vec_in![heap(); library, workspace])
}

#[test]
fn a_record_reads_back_as_written() {
    let (bytes, _) = sample();
    let id = ToolchainView::id_of_bytes(&bytes);
    let view = ToolchainView::open(&bytes, id).expect("its own id");
    let names = view.crates().map(|c| (c.name, c.lib, c.dir, c.role)).collect_in(heap());
    assert_eq!(names, [("core", "core", "core", Role::Core), ("blaze-std", "bstd", "crates/blaze-std", Role::Bstd)]);
    assert_eq!(view.with_role(Role::Bstd).map(|c| c.index), Some(1));
    let units = view.units("aarch64-apple-darwin").expect("the target").collect_in(heap());
    assert_eq!(units.len(), 2);
    assert_eq!(units[1].features().collect_in(heap()), ["default", "std"]);
    assert_eq!(units[1].deps().collect_in(heap()), [("core", 0)]);
    assert!(view.units("x86_64-unknown-linux-gnu").is_none());
    let cfg = view.cfg("aarch64-apple-darwin").expect("the target").collect_in(heap());
    assert_eq!(cfg, [("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)]);
    assert!(view.cfg("x86_64-unknown-linux-gnu").is_none());
    // Atoms out of order are refused when written (control: the sorted ones above were taken).
    let unsorted = [("unix", None), ("panic", Some("unwind"))];
    let targets = [TargetIn { triple: "t", units: &[], cfg: &unsorted }];
    assert!(matches!(record::write(&[], &targets, heap()), Err(RecordRefused::Form { .. })));
    // Two writers of one input write equal bytes (rule 25).
    assert_eq!(sample().0, bytes);
}

#[test]
fn a_record_refuses_another_id_and_any_changed_byte() {
    let (bytes, _) = sample();
    let id = ToolchainView::id_of_bytes(&bytes);
    assert!(matches!(ToolchainView::open(&bytes, ToolchainId([1; 32])), Err(RecordRefused::NotTheId { .. })));
    // Control: the untouched bytes open; then each byte flipped is refused.
    assert!(ToolchainView::open(&bytes, id).is_ok());
    for at in 0..bytes.len() {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        assert!(ToolchainView::open(&changed, id).is_err(), "byte {at} flipped was taken");
    }
}

#[test]
fn hex_parses_what_it_prints() {
    let bytes: [u8; 32] = core::array::from_fn(|i| (i * 37).to_le_bytes()[0]);
    let hex = Hex::of(&bytes);
    assert_eq!(parse_hex(hex.as_str().as_bytes()), Some(bytes));
    let line = blaze_own::format_in!(heap(), "{hex}\n");
    assert_eq!(parse_hex(line.as_bytes()), Some(bytes));
    let mut upper: [u8; 64] = hex.as_str().as_bytes().try_into().expect("64 digits");
    upper.make_ascii_uppercase();
    assert_eq!(parse_hex(&upper), None);
    assert_eq!(parse_hex(&hex.as_str().as_bytes()[..63]), None);
}

/// A shelf in memory.
struct Memory(BTreeMap<AString<'static>, AVec<'static, u8>, Alloc<'static>>);

impl Shelf for Memory {
    type Error = &'static str;
    type Bytes = AVec<'static, u8>;
    fn at(&self) -> shelf::ShelfAt {
        shelf::ShelfAt::Home
    }
    fn size(&mut self, name: &str) -> Result<Option<u64>, &'static str> {
        assert!(parse_hex(name.as_bytes()).is_some(), "a shelf is asked only for hex names: {name}");
        Ok(self.0.get(name).map(|b| u64::try_from(b.len()).expect("shelf length fits u64")))
    }
    fn read(&mut self, name: &str, size: u64) -> Result<AVec<'static, u8>, &'static str> {
        let bytes = self.0.get(name).ok_or("gone")?;
        let size = usize::from_le_bytes(core::array::from_fn(|i| size.to_le_bytes()[i]));
        Ok(AVec::from_slice_in(&bytes[..bytes.len().min(size)], heap()))
    }
}

/// `name` as a key of the shelf in memory.
fn key(name: &str) -> AString<'static> {
    AString::from_str_in(name, heap())
}

fn filled() -> (Memory, ToolchainId) {
    let (bytes, packs) = sample();
    let id = ToolchainView::id_of_bytes(&bytes);
    let mut files = BTreeMap::new_in(heap());
    files.insert(key(id.hex().as_str()), bytes);
    for p in packs {
        files.insert(key(Hex::of(&shelf::pack_digest(&p).expect("a pack")).as_str()), p);
    }
    (Memory(files), id)
}

#[test]
fn a_shelf_opens_what_it_holds_and_names_what_it_lacks() {
    let (mut shelf, id) = filled();
    let manifest = shelf::open_manifest(&mut shelf, id).expect("the manifest");
    let view = ToolchainView::open(&manifest, id).expect("checked");
    let core = view.with_role(Role::Core).expect("core");
    let pack = shelf::open_pack(&mut shelf, id, &core).expect("core's pack");
    let files = PackView::open_verified(&pack).expect("a pack");
    let root = files.read("core/src/lib.rs", heap()).expect("read").expect("core's root");
    assert_eq!(root.bytes.as_slice(), b"pub mod result;");

    // Absent: names the toolchain, the crate, the digest and the folder.
    let bstd = view.with_role(Role::Bstd).expect("bstd");
    shelf.0.remove(Hex::of(&bstd.pack).as_str());
    let error = shelf::open_pack(&mut shelf, id, &bstd).expect_err("gone");
    assert_eq!(error.why, Why::Absent);
    assert_eq!(error.what, What::pack(&bstd));
    assert_eq!(error.shelf, shelf::ShelfAt::Home);
    let said = blaze_own::format_in!(heap(), "{error}");
    let want_shelf = blaze_own::format_in!(heap(), "~/{}", blaze_paths::home::TOOLCHAIN);
    assert!(said.contains(Hex::of(&bstd.pack).as_str()) && said.contains("`blaze-std`") && said.contains(want_shelf.as_str()), "{said}");

    // Another toolchain is not opened in its place (rule 3).
    let other = ToolchainId([9; 32]);
    assert_eq!(shelf::open_manifest(&mut shelf, other).expect_err("not there").why, Why::Absent);
}

#[test]
fn a_shelf_refuses_a_changed_pack_before_and_after_reading() {
    let (mut shelf, id) = filled();
    let manifest = shelf::open_manifest(&mut shelf, id).expect("the manifest");
    let view = ToolchainView::open(&manifest, id).expect("checked");
    let core = view.with_role(Role::Core).expect("core");
    let name = Hex::of(&core.pack);
    // One byte longer: refused by its size, before a byte is read.
    shelf.0.get_mut(name.as_str()).expect("there").push(0);
    assert!(matches!(shelf::open_pack(&mut shelf, id, &core).expect_err("longer").why, Why::Size { .. }));
    // Same size, one byte of a file changed: refused by its digest.
    let bytes = shelf.0.get_mut(name.as_str()).expect("there");
    bytes.pop();
    bytes[100] ^= 1;
    assert!(matches!(shelf::open_pack(&mut shelf, id, &core).expect_err("changed").why, Why::Pack(_)));
    // A manifest that is another's bytes under this id's name.
    let other = shelf.0.get(name.as_str()).expect("there").clone();
    shelf.0.insert(key(id.hex().as_str()), other);
    assert!(matches!(shelf::open_manifest(&mut shelf, id).expect_err("not a manifest").why, Why::Record(_)));
}

#[test]
fn target_cfg_and_desc_preserve_recorded_atoms() {
    let alloc = heap();

    let host_cfg = [("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];
    let targets = [TargetIn { triple: "aarch64-apple-darwin", units: &[], cfg: &host_cfg }];
    let bytes = record::write(&[], &targets, alloc).expect("record");
    let view = ToolchainView::open(bytes.as_slice(), ToolchainView::id_of_bytes(bytes.as_slice())).expect("view");

    let host_atoms = crate::target_cfg(&view, "aarch64-apple-darwin").expect("host cfg").collect_in(alloc);
    assert_eq!(host_atoms.as_slice(), &host_cfg);

    let host_desc = crate::target_desc(&view, "aarch64-apple-darwin", alloc).expect("host TargetDesc");
    assert_eq!(host_desc.triple.as_str(), "aarch64-apple-darwin");
    assert!(host_desc.cfg.iter().any(|a| a.name.as_str() == "target_os" && a.value.as_deref() == Some("macos")));
    assert!(crate::target_cfg(&view, "x86_64-unknown-linux-gnu").is_none());
}
