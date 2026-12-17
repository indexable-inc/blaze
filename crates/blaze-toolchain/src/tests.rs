//! The record round-trips and refuses what is not its own; the shelf names what is wrong.

use blaze_pack::pack::{Builder, Kind, Limits};
use blaze_pack::{Mode, PackView};
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, TextHead};

use crate::record::{self, CrateIn, RecordRefused, Role, TargetIn, UnitIn, UnitKind};
use crate::shelf::{self, Shelf, What, Why};
use crate::{Hex, ToolchainId, ToolchainView, parse_hex};

/// The tests' root allocator (`blaze_own::testing`).
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Shelf reads own their bytes, including when a verification error discards them.
pub(super) struct Bytes(LinearGuard<Vec<u8>, fn(Vec<u8>)>);

impl Bytes {
    pub(super) fn copy(bytes: &[u8]) -> Self {
        with alloc = heap() { Self::own(Vec::from_slice(bytes)) }
    }

    pub(super) fn own(#[blaze::consumes] bytes: Vec<u8>) -> Self {
        fn release(#[blaze::consumes] v: Vec<u8>) {
            v.drop_with(heap());
        }
        Self(LinearGuard::new(bytes, release))
    }
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl AsMut<[u8]> for Bytes {
    fn as_mut(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}

impl core::fmt::Debug for Bytes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("Bytes").field(&self.as_ref().len()).finish()
    }
}

fn pack(files: &[(&str, &str)]) -> Bytes {
    let limits = Limits { most_files: 16, most_bytes: 1 << 20, most_path: 256 };
    let mut builder = match Builder::new(Kind::Tree, [7; 32], limits, 0, heap()) {
        Ok(value) => value,
        Err(err) => panic!("a builder: {err:?}"),
    };
    for (path, text) in files {
        if let Err(err) = builder.file(path, Mode::File, text.as_bytes()) {
            panic!("a file: {err:?}");
        }
    }
    match builder.finish() {
        Ok(pack) => Bytes::copy(&pack),
        Err(err) => panic!("a pack: {err:?}"),
    }
}

/// core, then bstd beneath it, in one target; returns the manifest and the packs.
fn sample() -> (Bytes, [Bytes; 2]) {
    let library = pack(&[("core/src/lib.rs", "pub mod result;"), ("core/src/result.rs", "pub enum Result {}")]);
    let workspace = pack(&[("crates/blaze-std/src/lib.rs", "pub mod cx;")]);
    let digest = |p: &[u8]| match shelf::pack_digest(p) {
        Some(digest) => digest,
        None => panic!("a pack's footer"),
    };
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
            pack_len: match u64::try_from(library.as_ref().len()) {
                Ok(len) => len,
                Err(err) => panic!("pack length fits u64: {err:?}"),
            },
            pack: digest(library.as_ref()),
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
            pack_len: match u64::try_from(workspace.as_ref().len()) {
                Ok(len) => len,
                Err(err) => panic!("pack length fits u64: {err:?}"),
            },
            pack: digest(workspace.as_ref()),
        },
    ];
    let units = [
        UnitIn { krate: 0, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[], sysroot: crate::ImplicitSysroot::None },
        UnitIn { krate: 1, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &["default", "std"], deps: &[("core", 0)], sysroot: crate::ImplicitSysroot::Core },
    ];
    let cfg = [("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];
    let targets = [TargetIn { triple: "aarch64-apple-darwin", units: &units, cfg: &cfg }];
    let bytes = match record::write(&crates, &targets, heap()) {
        Ok(value) => value,
        Err(err) => panic!("a record: {err:?}"),
    };
    (Bytes::own(bytes), [library, workspace])
}

#[test]
fn a_record_reads_back_as_written() {
    let (bytes, _) = sample();
    let id = ToolchainView::id_of_bytes(bytes.as_ref());
    let view = match ToolchainView::open(bytes.as_ref(), id) {
        Ok(value) => value,
        Err(err) => panic!("its own id: {err:?}"),
    };
    let names = view.crates().map(|c| (c.name, c.lib, c.dir, c.role));
    assert!(names.eq([("core", "core", "core", Role::Core), ("blaze-std", "bstd", "crates/blaze-std", Role::Bstd)]));
    assert_eq!(view.with_role(Role::Bstd).map(|c| c.index), Some(1));
    let Some(mut units) = view.units("aarch64-apple-darwin") else { panic!("the target") };
    let Some(bstd) = units.nth(1) else { panic!("second unit") };
    assert!(units.next().is_none());
    assert!(bstd.features().eq(["default", "std"]));
    assert!(bstd.deps().eq([("core", 0)]));
    assert!(view.units("x86_64-unknown-linux-gnu").is_none());
    let Some(cfg) = view.cfg("aarch64-apple-darwin") else { panic!("the target") };
    assert!(cfg.eq([("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)]));
    assert!(view.cfg("x86_64-unknown-linux-gnu").is_none());
    // Atoms out of order are refused when written (control: the sorted ones above were taken).
    let unsorted = [("unix", None), ("panic", Some("unwind"))];
    let targets = [TargetIn { triple: "t", units: &[], cfg: &unsorted }];
    assert!(matches!(record::write(&[], &targets, heap()).map(Bytes::own), Err(RecordRefused::Form { .. })));
    // Two writers of one input write equal bytes (rule 25).
    assert_eq!(sample().0.as_ref(), bytes.as_ref());
}

#[test]
fn a_record_refuses_another_id_and_any_changed_byte() {
    let (bytes, _) = sample();
    let bytes = bytes.as_ref();
    let id = ToolchainView::id_of_bytes(bytes);
    assert!(matches!(ToolchainView::open(bytes, ToolchainId([1; 32])), Err(RecordRefused::NotTheId { .. })));
    // Control: the untouched bytes open; then each byte flipped is refused.
    assert!(ToolchainView::open(bytes, id).is_ok());
    let mut changed = Bytes::copy(bytes);
    let changed = changed.as_mut();
    for at in 0..bytes.len() {
        changed[at] ^= 1;
        assert!(ToolchainView::open(changed, id).is_err(), "byte {at} flipped was taken");
        changed[at] ^= 1;
    }
}

#[test]
fn hex_parses_what_it_prints() {
    let bytes: [u8; 32] = core::array::from_fn(|i| (i * 37).to_le_bytes()[0]);
    let hex = Hex::of(&bytes);
    assert_eq!(parse_hex(hex.as_str().as_bytes()), Some(bytes));
    let line = TextHead::<65>::shown(&format_args!("{hex}\n"));
    assert!(!line.is_cut());
    assert_eq!(parse_hex(line.kept().as_bytes()), Some(bytes));
    let mut upper: [u8; 64] = match hex.as_str().as_bytes().try_into() {
        Ok(value) => value,
        Err(err) => panic!("64 digits: {err:?}"),
    };
    upper.make_ascii_uppercase();
    assert_eq!(parse_hex(&upper), None);
    assert_eq!(parse_hex(&hex.as_str().as_bytes()[..63]), None);
}

/// A shelf in memory.
type Files = BTreeMap<[u8; 32], Bytes>;
struct Memory(LinearGuard<Files, fn(Files)>);

impl Shelf for Memory {
    type Error = &'static str;
    type Bytes = Bytes;
    fn at(&self) -> shelf::ShelfAt {
        shelf::ShelfAt::Home
    }
    fn size(&mut self, name: &str) -> Result<Option<u64>, &'static str> {
        let Some(key) = parse_hex(name.as_bytes()) else { panic!("a shelf is asked only for hex names") };
        Ok(self.0.get(&key).map(|b| match u64::try_from(b.as_ref().len()) {
            Ok(len) => len,
            Err(err) => panic!("shelf length fits u64: {err:?}"),
        }))
    }
    fn read(&mut self, name: &str, size: u64) -> Result<Bytes, &'static str> {
        let Some(key) = parse_hex(name.as_bytes()) else { panic!("a shelf is asked only for hex names") };
        let bytes = self.0.get(&key).ok_or("gone")?.as_ref();
        let size = usize::try_from(size).map_err(|_| "shelf read size exceeds usize")?;
        Ok(Bytes::copy(&bytes[..bytes.len().min(size)]))
    }
}

fn filled() -> (Memory, ToolchainId) {
    fn release(#[blaze::consumes] files: Files) {
        files.drop_with(heap());
    }
    let (bytes, packs) = sample();
    let id = ToolchainView::id_of_bytes(bytes.as_ref());
    let mut files: LinearGuard<Files, fn(Files)> = LinearGuard::new(Files::new(), release);
    with alloc = heap() {
        files.insert(id.0, bytes);
        for p in packs {
            let Some(digest) = shelf::pack_digest(p.as_ref()) else { panic!("a pack") };
            files.insert(digest, p);
        }
    }
    (Memory(files), id)
}

#[test]
fn a_shelf_opens_what_it_holds_and_names_what_it_lacks() {
    let (mut shelf, id) = filled();
    let manifest = match shelf::open_manifest(&mut shelf, id) {
        Ok(value) => value,
        Err(err) => panic!("the manifest: {err:?}"),
    };
    let view = match ToolchainView::open(manifest.as_ref(), id) {
        Ok(value) => value,
        Err(err) => panic!("checked: {err:?}"),
    };
    let Some(core) = view.with_role(Role::Core) else { panic!("core") };
    let pack = match shelf::open_pack(&mut shelf, id, &core) {
        Ok(value) => value,
        Err(err) => panic!("core's pack: {err:?}"),
    };
    let other_kind = crate::CrateRow { pack_kind: 1, ..core };
    let Err(error) = shelf::open_pack(&mut shelf, id, &other_kind) else {
        panic!("tree advertised as a crate");
    };
    assert_eq!(error.why, Why::Pack(blaze_pack::PackRefused::NotTheSource));
    let files = match PackView::open_verified(pack.as_ref()) {
        Ok(value) => value,
        Err(err) => panic!("a pack: {err:?}"),
    };
    let root = match files.read("core/src/lib.rs", heap()) {
        Ok(Some(root)) => root,
        Ok(None) => panic!("core's root"),
        Err(err) => panic!("read: {err:?}"),
    };
    assert_eq!(root.bytes.as_slice(), b"pub mod result;");

    // Absent: names the toolchain, the crate, the digest and the folder.
    let Some(bstd) = view.with_role(Role::Bstd) else { panic!("bstd") };
    with alloc = heap() { shelf.0.remove(&bstd.pack) };
    let Err(error) = shelf::open_pack(&mut shelf, id, &bstd) else { panic!("gone") };
    assert_eq!(error.why, Why::Absent);
    assert_eq!(error.what, What::pack(&bstd));
    assert_eq!(error.shelf, shelf::ShelfAt::Home);
    let mut said = blaze_own::FixedString::<512>::new();
    if let Err(err) = core::fmt::write(&mut said, format_args!("{error}")) {
        panic!("complete shelf diagnostic: {err:?}");
    }
    let want_shelf = TextHead::<64>::shown(&format_args!("~/{}", blaze_paths::home::TOOLCHAIN));
    assert!(!want_shelf.is_cut());
    assert!(said.contains(Hex::of(&bstd.pack).as_str()) && said.contains("`blaze-std`") && said.contains(want_shelf.kept()), "{said}");

    // Another toolchain is not opened in its place (rule 3).
    let other = ToolchainId([9; 32]);
    let Err(error) = shelf::open_manifest(&mut shelf, other) else { panic!("not there") };
    assert_eq!(error.why, Why::Absent);
}

#[test]
fn a_shelf_refuses_a_changed_pack_before_and_after_reading() {
    let (mut shelf, id) = filled();
    let manifest = match shelf::open_manifest(&mut shelf, id) {
        Ok(value) => value,
        Err(err) => panic!("the manifest: {err:?}"),
    };
    let view = match ToolchainView::open(manifest.as_ref(), id) {
        Ok(value) => value,
        Err(err) => panic!("checked: {err:?}"),
    };
    let Some(core) = view.with_role(Role::Core) else { panic!("core") };
    // One byte longer: refused by its size, before a byte is read.
    let Some(bytes) = shelf.0.get_mut(&core.pack) else { panic!("there") };
    with alloc = heap() { bytes.0.push(0) };
    let Err(error) = shelf::open_pack(&mut shelf, id, &core) else { panic!("longer") };
    assert!(matches!(error.why, Why::Size { .. }));
    // Same size, one byte of a file changed: refused by its digest.
    let Some(bytes) = shelf.0.get_mut(&core.pack) else { panic!("there") };
    bytes.0.pop();
    bytes.as_mut()[100] ^= 1;
    let Err(error) = shelf::open_pack(&mut shelf, id, &core) else { panic!("changed") };
    assert!(matches!(error.why, Why::Pack(_)));
    // A manifest that is another's bytes under this id's name.
    let Some(bytes) = shelf.0.get(&core.pack) else { panic!("there") };
    let other = Bytes::copy(bytes.as_ref());
    with alloc = heap() { shelf.0.insert(id.0, other) };
    let Err(error) = shelf::open_manifest(&mut shelf, id) else { panic!("not a manifest") };
    assert!(matches!(error.why, Why::Record(_)));
}

#[test]
fn target_cfg_and_desc_preserve_recorded_atoms() {
    let alloc = heap();

    let host_cfg = [("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];
    let targets = [TargetIn { triple: "aarch64-apple-darwin", units: &[], cfg: &host_cfg }];
    let bytes = match record::write(&[], &targets, alloc) {
        Ok(bytes) => Bytes::own(bytes),
        Err(err) => panic!("record: {err:?}"),
    };
    let bytes = bytes.as_ref();
    let view = match ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)) {
        Ok(value) => value,
        Err(err) => panic!("view: {err:?}"),
    };

    let Some(host_atoms) = crate::target_cfg(&view, "aarch64-apple-darwin") else { panic!("host cfg") };
    assert!(host_atoms.eq(host_cfg));

    let Some(host_desc) = crate::target_desc(&view, "aarch64-apple-darwin", alloc) else { panic!("host TargetDesc") };
    assert_eq!(host_desc.triple.as_str(), "aarch64-apple-darwin");
    assert!(host_desc.cfg.iter().any(|a| a.name.as_str() == "target_os" && a.value.as_deref() == Some("macos")));
    assert!(crate::target_cfg(&view, "x86_64-unknown-linux-gnu").is_none());
}
