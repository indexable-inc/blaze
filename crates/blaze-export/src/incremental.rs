//! Path-based incremental exports. A local file stamp binds the executable and sidecar.
//! A stale or incomplete pair is replaced by the regular writer with padded function slots.

#![allow(unsafe_code)]
#![blaze::host_glue]

extern crate std;

use core::ffi::{c_int, c_void};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;
use std::vec::Vec;

use blaze_code::record::{Space, Symbol, Target};
use blaze_ids::Hasher;
use blaze_own::{AVec, Alloc};
use blaze_tier::record::{RecordView, Reloc, RelocKind};

use crate::export::{export_padded, records_delta_inputs_digest, space_tag};
use crate::layout::{
    DeltaPlan, PatchOutcome, PatchedSlot, RelocationSites, emit_function, fill_traps,
    function_slot_capacity, hash_fn_code, hash_record_unwind, in_poll, named, reloc_kind_tag,
    x64_is_pc32_branch,
};
use crate::{ExportError, Platform, RecordFunction, RecordsProgramIn, SectionStatic, elf, macho};

const MAGIC: &[u8; 8] = b"BLZILINK";
const VERSION: u32 = 2;
const SIDECAR_DOMAIN: &str = "blaze incremental sidecar 1";
const SIDECAR_LIMIT: u64 = 256 << 20;
const SLOT_BYTES: usize = 32 + 5 * 8 + 2 * 32;
const ADDRESS_BYTES: usize = 1 + 32 + 8;
const STUB_TAG: u8 = 6;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IncrementalSlot {
    pub symbol: Symbol,
    pub file_offset: u64,
    pub vaddr: u64,
    pub capacity: u64,
    pub len: u64,
    pub code_hash: [u8; 32],
    pub relocs_hash: [u8; 32],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncrementalLinkReason {
    Patched,
    Unchanged,
    MissingBaseline,
    InvalidBaseline,
    StructureChanged,
    SlotOverflow { symbol: Symbol, need: u64, capacity: u64 },
    RelocationRequiresLayout,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IncrementalLinkStats {
    pub patched_in_place: usize,
    pub relayed_out: usize,
    pub untouched_fns: usize,
    pub total_fns: usize,
    pub elapsed_ns: u64,
    pub rehashed_pages: usize,
    pub phases: IncrementalLinkPhases,
    pub reason: IncrementalLinkReason,
}

/// Wall-clock phase costs in nanoseconds. Full export includes its normal UUID and signing.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct IncrementalLinkPhases {
    pub structural_hash_ns: u64,
    pub input_hash_ns: u64,
    pub baseline_read_ns: u64,
    pub image_validation_ns: u64,
    pub plan_diff_ns: u64,
    pub relocation_ns: u64,
    pub clone_map_ns: u64,
    pub patch_ns: u64,
    pub uuid_ns: u64,
    pub signing_ns: u64,
    pub sync_ns: u64,
    pub sidecar_encode_ns: u64,
    pub sidecar_write_ns: u64,
    pub full_export_ns: u64,
}

fn elapsed(clock: &impl Fn() -> Instant, started: Instant) -> u64 {
    u64::try_from(clock().saturating_duration_since(started).as_nanos()).unwrap_or(u64::MAX)
}

#[derive(Debug)]
pub enum IncrementalLinkError {
    Io(io::Error),
    Export(ExportError),
    InvalidSidecar,
}

impl core::fmt::Display for IncrementalLinkError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Io(e) => write!(f, "incremental link I/O: {e}"),
            Self::Export(e) => write!(f, "{e}"),
            Self::InvalidSidecar => f.write_str("invalid incremental link slot table"),
        }
    }
}

impl core::error::Error for IncrementalLinkError {}

impl From<io::Error> for IncrementalLinkError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl From<ExportError> for IncrementalLinkError {
    fn from(error: ExportError) -> Self {
        Self::Export(error)
    }
}

struct Row {
    slot: IncrementalSlot,
    relro: u64,
}

/// Local reuse evidence, never a portable content identity. ctime also detects edits whose
/// mtime was restored. Capture after rename: publication itself can change inode timestamps.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct FileStamp {
    dev: u64,
    ino: u64,
    len: u64,
    mtime: i64,
    mtime_nsec: i64,
    ctime: i64,
    ctime_nsec: i64,
}

impl FileStamp {
    fn of(metadata: &fs::Metadata) -> Self {
        Self {
            dev: metadata.dev(), ino: metadata.ino(), len: metadata.len(),
            mtime: metadata.mtime(), mtime_nsec: metadata.mtime_nsec(),
            ctime: metadata.ctime(), ctime_nsec: metadata.ctime_nsec(),
        }
    }

    fn matches(&self, output: &Path, file: &File) -> io::Result<bool> {
        let opened = file.metadata()?;
        let published = match fs::metadata(output) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(error),
        };
        Ok(opened.is_file() && opened.permissions().mode() & 0o111 != 0
            && *self == Self::of(&opened) && *self == Self::of(&published))
    }
}

struct Baseline {
    platform: Platform,
    structure: [u8; 32],
    image: FileStamp,
    text_at: u64,
    text_len: u64,
    has_veneers: bool,
    rows: Vec<Row>,
    addresses: BTreeMap<(u8, Symbol), u64>,
}

fn platform_tag(platform: Platform) -> u8 {
    match platform {
        Platform::MacosArm64 => 1,
        Platform::LinuxArm64 => 2,
        Platform::LinuxX86_64 => 3,
    }
}

fn text_base(platform: Platform) -> u64 {
    match platform {
        Platform::MacosArm64 => macho::BASE,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => 0,
    }
}

fn digest(domain: &'static str, bytes: &[u8]) -> [u8; 32] {
    let mut h = Hasher::new(domain);
    h.update(bytes);
    h.finish().0
}

fn u64_bytes(bytes: &mut AVec<'_, u8>, value: u64) {
    bytes.extend_from_slice(&value.to_le_bytes());
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, tail) = self.0.split_at_checked(N)?;
        self.0 = tail;
        head.try_into().ok()
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take()?))
    }
}

impl Baseline {
    fn encode<'a>(&self, alloc: Alloc<'a>) -> AVec<'a, u8> {
        let mut bytes = AVec::new_in(alloc);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&VERSION.to_le_bytes());
        bytes.extend_from_slice(&[platform_tag(self.platform), u8::from(self.has_veneers)]);
        bytes.extend_from_slice(&self.structure);
        for value in [self.image.dev, self.image.ino, self.image.len] {
            u64_bytes(&mut bytes, value);
        }
        for value in [self.image.mtime, self.image.mtime_nsec, self.image.ctime, self.image.ctime_nsec] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        u64_bytes(&mut bytes, self.text_at);
        u64_bytes(&mut bytes, self.text_len);
        u64_bytes(&mut bytes, self.rows.len() as u64);
        u64_bytes(&mut bytes, self.addresses.len() as u64);
        for row in &self.rows {
            let s = &row.slot;
            bytes.extend_from_slice(&s.symbol.0);
            for value in [s.file_offset, s.vaddr, s.capacity, s.len, row.relro] {
                u64_bytes(&mut bytes, value);
            }
            bytes.extend_from_slice(&s.code_hash);
            bytes.extend_from_slice(&s.relocs_hash);
        }
        for (&(tag, symbol), &at) in &self.addresses {
            bytes.push(tag);
            bytes.extend_from_slice(&symbol.0);
            u64_bytes(&mut bytes, at);
        }
        let checksum = digest(SIDECAR_DOMAIN, &bytes);
        bytes.extend_from_slice(&checksum);
        bytes
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let (payload, checksum) = bytes.split_at_checked(bytes.len().checked_sub(32)?)?;
        if digest(SIDECAR_DOMAIN, payload) != checksum {
            return None;
        }
        let mut r = Reader(payload);
        if &r.take::<8>()? != MAGIC || u32::from_le_bytes(r.take()?) != VERSION {
            return None;
        }
        let [target, flags] = r.take()?;
        let platform = match target {
            1 => Platform::MacosArm64,
            2 => Platform::LinuxArm64,
            3 => Platform::LinuxX86_64,
            _ => return None,
        };
        let has_veneers = match flags {
            0 => false,
            1 => true,
            _ => return None,
        };
        let structure = r.take()?;
        let image = FileStamp {
            dev: r.u64()?, ino: r.u64()?, len: r.u64()?,
            mtime: i64::from_le_bytes(r.take()?), mtime_nsec: i64::from_le_bytes(r.take()?),
            ctime: i64::from_le_bytes(r.take()?), ctime_nsec: i64::from_le_bytes(r.take()?),
        };
        if !(0..1_000_000_000).contains(&image.mtime_nsec)
            || !(0..1_000_000_000).contains(&image.ctime_nsec)
        {
            return None;
        }
        let text_at = r.u64()?;
        let text_len = r.u64()?;
        let text_end = text_at.checked_add(text_len)?;
        if text_end > image.len || (platform.is_linux() && text_at != elf::TEXT_AT) {
            return None;
        }
        let rows_len = usize::try_from(r.u64()?).ok()?;
        let addresses_len = usize::try_from(r.u64()?).ok()?;
        if rows_len.checked_mul(SLOT_BYTES)?.checked_add(addresses_len.checked_mul(ADDRESS_BYTES)?)? != r.0.len() {
            return None;
        }
        let mut rows = Vec::with_capacity(rows_len);
        let mut last_end = text_at;
        let mut symbols = BTreeSet::new();
        for _ in 0..rows_len {
            let symbol = Symbol(r.take()?);
            let file_offset = r.u64()?;
            let vaddr = r.u64()?;
            let capacity = r.u64()?;
            let len = r.u64()?;
            let relro = r.u64()?;
            let code_hash = r.take()?;
            let relocs_hash = r.take()?;
            if file_offset < last_end || !file_offset.is_multiple_of(16)
                || vaddr != text_base(platform).checked_add(file_offset)?
                || capacity < 64 || !capacity.is_power_of_two() || len > capacity
                || (!platform.is_x86_64() && !len.is_multiple_of(4))
                || !symbols.insert(symbol)
            {
                return None;
            }
            last_end = file_offset.checked_add(capacity)?;
            if last_end > text_end {
                return None;
            }
            rows.push(Row { slot: IncrementalSlot { symbol, file_offset, vaddr, capacity, len, code_hash, relocs_hash }, relro });
        }
        let mut addresses = BTreeMap::new();
        for _ in 0..addresses_len {
            let [tag] = r.take()?;
            let symbol = Symbol(r.take()?);
            let at = r.u64()?;
            if tag > STUB_TAG || addresses.insert((tag, symbol), at).is_some() {
                return None;
            }
        }
        Some(Self { platform, structure, image, text_at, text_len, has_veneers, rows, addresses })
    }
}

fn sibling(output: &Path, suffix: &str) -> PathBuf {
    let mut path = output.as_os_str().to_os_string();
    path.push(suffix);
    path.into()
}

fn read_baseline(output: &Path) -> Result<Baseline, IncrementalLinkError> {
    let mut bytes = Vec::new();
    File::open(sibling(output, ".blaze-ilink"))?.take(SIDECAR_LIMIT + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > SIDECAR_LIMIT {
        return Err(IncrementalLinkError::InvalidSidecar);
    }
    Baseline::decode(&bytes).ok_or(IncrementalLinkError::InvalidSidecar)
}

/// Read the slot table for an output path, including any synthesized start records.
pub fn read_slots<'a>(
    output: &Path,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, IncrementalSlot>, IncrementalLinkError> {
    let rows = read_baseline(output)?.rows;
    let mut slots = AVec::with_capacity_in(rows.len(), alloc);
    slots.extend(rows.into_iter().map(|row| row.slot));
    Ok(slots)
}

fn hash_target(h: &mut Hasher, record: &RecordView<'_>, index: u32) {
    if let Some(t) = named(record, index) {
        h.update(&[space_tag(t.space)]);
        h.update(&t.symbol.0);
    } else {
        h.update(&[255]);
        h.update(&index.to_le_bytes());
    }
}

fn hash_reloc(h: &mut Hasher, r: &RecordView<'_>, reloc: Reloc) {
    h.update(&reloc.at.to_le_bytes());
    h.update(&[u8::from(reloc.in_relro)]);
    h.update(&reloc_kind_tag(reloc.kind).to_le_bytes());
    h.update(&reloc.addend.to_le_bytes());
    hash_target(h, r, reloc.target);
}

fn relocation_digest(r: RecordView<'_>) -> [u8; 32] {
    let mut h = Hasher::new("blaze incremental relocations 1");
    h.update(&(r.relocs() as u64).to_le_bytes());
    for i in 0..r.relocs() {
        hash_reloc(&mut h, &r, r.reloc(i));
    }
    h.update(&(r.polls() as u64).to_le_bytes());
    for i in 0..r.polls() {
        h.update(&r.poll(i).at.to_le_bytes());
    }
    h.finish().0
}

fn structural_digest(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    functions: &[&RecordFunction<'_>],
    alloc: Alloc<'_>,
) -> [u8; 32] {
    let mut h = Hasher::new("blaze incremental structure 1");
    h.update(&[platform_tag(platform)]);
    h.update(&records_delta_inputs_digest(program, alloc));
    if let Some(symbol) = program.bootstrap_init {
        h.update(&[1]);
        h.update(&symbol.0);
    } else {
        h.update(&[0]);
    }
    h.update(&(sections.len() as u64).to_le_bytes());
    for row in sections {
        h.update(&row.symbol.0);
        h.update(&(row.section.len() as u64).to_le_bytes());
        h.update(row.section.as_bytes());
    }
    let mut imports = BTreeSet::new();
    h.update(&(functions.len() as u64).to_le_bytes());
    for f in functions {
        let r = f.record;
        h.update(&f.symbol.0);
        h.update(&hash_record_unwind(r));
        if r.unwind_frame().is_some() {
            h.update(&(r.code().len() as u64).to_le_bytes());
        }
        h.update(&(r.position_slots() as u64).to_le_bytes());
        h.update(&(r.relro().len() as u64).to_le_bytes());
        h.update(r.relro());
        h.update(&(r.words() as u64).to_le_bytes());
        let mut add_import = |index, needs_stub| {
            if let Some(t) = named(&r, index)
                && t.space.is_outside()
            {
                imports.insert((t.symbol, space_tag(t.space), r.name(t.symbol), needs_stub));
            }
        };
        for i in 0..r.words() {
            let word = r.word(i);
            h.update(&word.at.to_le_bytes());
            h.update(&word.addend.to_le_bytes());
            hash_target(&mut h, &r, word.target);
            add_import(word.target, false);
        }
        let relro_relocs = (0..r.relocs()).map(|i| r.reloc(i)).filter(|r| r.in_relro);
        h.update(&(relro_relocs.clone().count() as u64).to_le_bytes());
        for reloc in relro_relocs {
            hash_reloc(&mut h, &r, reloc);
        }
        for i in 0..r.relocs() {
            let reloc = r.reloc(i);
            if reloc.in_relro || !in_poll(&r, reloc.at) {
                add_import(reloc.target, false);
                let needs_stub = !reloc.in_relro && match reloc.kind {
                    RelocKind::Branch26 => !platform.is_x86_64(),
                    RelocKind::Pc32 => platform.is_x86_64() && x64_is_pc32_branch(r.code(), reloc.at),
                    _ => false,
                };
                if needs_stub {
                    add_import(reloc.target, true);
                }
            }
        }
    }
    for (symbol, space, name, stub) in imports {
        h.update(&symbol.0);
        h.update(&[space, u8::from(stub), u8::from(name.is_some())]);
        if let Some(name) = name {
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
        }
    }
    h.finish().0
}

// SAFETY: these declarations match the POSIX ABI on the supported 64-bit Unix hosts.
unsafe extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: c_int, flags: c_int, fd: c_int, off: i64) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> c_int;
    fn flock(fd: c_int, operation: c_int) -> c_int;
}

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const MAP_SHARED: c_int = 1;
const LOCK_EX: c_int = 2;

struct MappedImage<'a> {
    address: *mut c_void,
    len: usize,
    writable: bool,
    _file: &'a File,
}

impl<'a> MappedImage<'a> {
    fn open(file: &'a File, len: usize, writable: bool) -> io::Result<Self> {
        let prot = PROT_READ | if writable { PROT_WRITE } else { 0 };
        // SAFETY: fd is live, offset is page aligned, and len is the validated file length.
        // The output lock prevents cooperating writers from truncating or editing this file.
        let address = unsafe { mmap(core::ptr::null_mut(), len, prot, MAP_SHARED, file.as_raw_fd(), 0) };
        if address as usize == usize::MAX {
            return Err(io::Error::last_os_error());
        }
        Ok(Self { address, len, writable, _file: file })
    }

    fn bytes_mut(&mut self) -> &mut [u8] {
        assert!(self.writable);
        // SAFETY: the live writable mapping covers len bytes and &mut self excludes slices
        // into this mapping. The output lock serializes writers.
        unsafe { core::slice::from_raw_parts_mut(self.address.cast(), self.len) }
    }

}

impl Drop for MappedImage<'_> {
    fn drop(&mut self) {
        // SAFETY: this object owns the mapping and releases it exactly once.
        unsafe { munmap(self.address, self.len) };
    }
}

fn lock_output(output: &Path) -> io::Result<File> {
    let file = OpenOptions::new().write(true).create(true).truncate(false)
        .open(sibling(output, ".blaze-ilink.lock"))?;
    // SAFETY: the open fd remains live until the returned File is dropped.
    while unsafe { flock(file.as_raw_fd(), LOCK_EX) } != 0 {
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
    Ok(file)
}

struct Staging(PathBuf);

impl Staging {
    fn new(output: &Path, process_id: u32) -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = sibling(output, &std::format!(".blaze-ilink-{process_id}-{id}"));
            match fs::DirBuilder::new().mode(0o700).create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
    }

    fn image(&self) -> PathBuf {
        self.0.join("image")
    }

    fn publish_sidecar(
        &self,
        output: &Path,
        baseline: &Baseline,
        durable: bool,
        phases: &mut IncrementalLinkPhases,
        clock: &impl Fn() -> Instant,
        alloc: Alloc<'_>,
    ) -> Result<(), IncrementalLinkError> {
        let path = self.0.join("slots");
        let started = clock();
        let bytes = baseline.encode(alloc);
        phases.sidecar_encode_ns += elapsed(clock, started);
        if bytes.len() as u64 > SIDECAR_LIMIT {
            return Err(IncrementalLinkError::InvalidSidecar);
        }
        let started = clock();
        let mut file = File::create(&path)?;
        file.write_all(&bytes)?;
        if durable {
            file.sync_all()?;
        }
        fs::rename(path, sibling(output, ".blaze-ilink"))?;
        if durable {
            let parent = output.parent().filter(|path| !path.as_os_str().is_empty()).unwrap_or(Path::new("."));
            File::open(parent)?.sync_all()?;
        }
        phases.sidecar_write_ns += elapsed(clock, started);
        Ok(())
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(target_os = "macos")]
fn clone_executable(source: &Path, destination: &Path) -> io::Result<()> {
    use core::ffi::c_char;
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;

    // SAFETY: this declaration matches the macOS clonefile ABI.
    unsafe extern "C" {
        fn clonefile(src: *const c_char, dst: *const c_char, flags: u32) -> c_int;
    }
    let source = CString::new(source.as_os_str().as_bytes())?;
    let destination = CString::new(destination.as_os_str().as_bytes())?;
    // SAFETY: both paths are live NUL-terminated strings. The destination is absent inside
    // the private staging directory. A fresh inode keeps XNU's cached signature of v1 intact.
    if unsafe { clonefile(source.as_ptr(), destination.as_ptr(), 0) } == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

struct Patch<'a> {
    row: usize,
    function: &'a RecordFunction<'a>,
    code_hash: [u8; 32],
    relocs_hash: [u8; 32],
}

fn plan_changes<'a, 'mem>(
    baseline: &Baseline,
    functions: &[&'a RecordFunction<'a>],
    phases: &mut IncrementalLinkPhases,
    clock: &impl Fn() -> Instant,
    alloc: Alloc<'mem>,
) -> Result<AVec<'mem, Patch<'a>>, IncrementalLinkReason> {
    let by_symbol: BTreeMap<_, _> = baseline.rows.iter().enumerate().map(|(i, r)| (r.slot.symbol, i)).collect();
    let mut changes = AVec::new_in(alloc);
    for &function in functions {
        let Some(&row) = by_symbol.get(&function.symbol) else {
            return Err(IncrementalLinkReason::InvalidBaseline);
        };
        let r = function.record;
        let slot = &baseline.rows[row].slot;
        let need = r.code().len() as u64;
        if need > slot.capacity {
            return Err(IncrementalLinkReason::SlotOverflow { symbol: function.symbol, need, capacity: slot.capacity });
        }
        let started = clock();
        let code_hash = hash_fn_code(r.code());
        let relocs_hash = relocation_digest(r);
        phases.input_hash_ns += elapsed(clock, started);
        if code_hash != slot.code_hash || relocs_hash != slot.relocs_hash {
            changes.push(Patch { row, function, code_hash, relocs_hash });
        }
    }
    Ok(changes)
}

struct Replacement<'a> {
    row: usize,
    bytes: AVec<'a, u8>,
}

fn relocate_changes<'a>(
    baseline: &Baseline,
    changes: &[Patch<'_>],
    alloc: Alloc<'a>,
) -> Result<AVec<'a, Replacement<'a>>, ExportError> {
    let targets: BTreeMap<_, _> = baseline.rows.iter().map(|r| (r.slot.symbol, r.slot.file_offset)).collect();
    let address = |tag, symbol| baseline.addresses.get(&(tag, symbol)).copied();
    let sites = RelocationSites {
        target: &|t: Target| match t.space {
            Space::Func => targets.get(&t.symbol).copied(),
            _ => address(space_tag(t.space), t.symbol),
        },
        got: &|symbol| address(space_tag(Space::Outside), symbol),
        stub: &|symbol| address(STUB_TAG, symbol),
        tls: &|symbol| address(space_tag(Space::Tls), symbol),
        veneers: &[],
        is_x86_64: baseline.platform.is_x86_64(),
    };
    let mut replacements = AVec::with_capacity_in(changes.len(), alloc);
    for change in changes {
        let row = &baseline.rows[change.row];
        let record = change.function.record;
        let capacity = row.slot.capacity as usize;
        let mut bytes = AVec::with_capacity_in(capacity, alloc);
        bytes.resize(capacity, 0);
        let (code, padding) = bytes.split_at_mut(record.code().len());
        emit_function(row.slot.symbol, record, row.slot.file_offset, row.relro, code, &sites)?;
        fill_traps(padding, sites.is_x86_64);
        replacements.push(Replacement { row: change.row, bytes });
    }
    Ok(replacements)
}

fn apply_changes(
    image: &mut [u8],
    baseline: &Baseline,
    replacements: &[Replacement<'_>],
    seed: &[u8; 32],
    alloc: Alloc<'_>,
    phases: &mut IncrementalLinkPhases,
    rehashed_pages: &mut usize,
    clock: &impl Fn() -> Instant,
) -> Result<bool, ExportError> {
    if baseline.platform.is_linux() {
        let started = clock();
        for replacement in replacements {
            let start = baseline.rows[replacement.row].slot.file_offset as usize;
            image[start..start + replacement.bytes.len()].copy_from_slice(&replacement.bytes);
        }
        phases.patch_ns += elapsed(clock, started);
        let started = clock();
        // ELF deliberately retains its content-derived build ID, which scans the payload.
        elf::refresh_incremental_build_id(image, seed, alloc);
        phases.uuid_ns += elapsed(clock, started);
        return Ok(true);
    }
    with alloc = alloc {
        let mut patches = blaze_own::cap::Vec::new();
        let mut bytes = blaze_own::cap::Vec::new();
        for replacement in replacements {
            let slot = &baseline.rows[replacement.row].slot;
            let offset = bytes.len() as u64;
            let len = replacement.bytes.len() as u64;
            if offset.saturating_add(len) > u64::from(u32::MAX) {
                patches.free();
                bytes.free();
                return Ok(false);
            }
            patches.push(PatchedSlot::new(slot.symbol, slot.file_offset, slot.len, slot.capacity, offset as u32, len as u32));
            bytes.extend_from_slice(&replacement.bytes);
        }
        let plan = DeltaPlan::from_parts(baseline.text_at, baseline.text_len, patches, bytes);
        let mut started = clock();
        // A path patch retains the baseline LC_UUID. The general public patch API still
        // supports content-derived UUIDs when explicitly given a seed.
        let outcome = macho::try_patch_macho_observed(image, &plan, None, &mut |event| {
            match event {
                macho::PatchEvent::Validated => phases.image_validation_ns += elapsed(clock, started),
                macho::PatchEvent::SlotsPatched => phases.patch_ns += elapsed(clock, started),
                macho::PatchEvent::UuidUpdated => phases.uuid_ns += elapsed(clock, started),
                macho::PatchEvent::Signed => phases.signing_ns += elapsed(clock, started),
                macho::PatchEvent::Written { .. } => return,
            }
            started = clock();
        }, alloc);
        plan.free();
        match outcome? {
            PatchOutcome::Patched { rehashed_pages: count, .. } => {
                *rehashed_pages = count;
                Ok(true)
            }
            PatchOutcome::NeedFullLink { .. } => Ok(false),
        }
    }
}

fn patch_existing(
    output: &Path,
    mut baseline: Baseline,
    functions: &[&RecordFunction<'_>],
    seed: &[u8; 32],
    alloc: Alloc<'_>,
    phases: &mut IncrementalLinkPhases,
    rehashed_pages: &mut usize,
    clock: &impl Fn() -> Instant,
    process_id: u32,
) -> Result<Result<usize, IncrementalLinkReason>, IncrementalLinkError> {
    let started = clock();
    let file = match OpenOptions::new().read(true).write(true).open(output) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Err(IncrementalLinkReason::MissingBaseline)),
        Err(e) => return Err(e.into()),
    };
    let metadata = file.metadata()?;
    let len = match usize::try_from(metadata.len()) {
        Ok(len) if len > 0 && len <= isize::MAX as usize => len,
        _ => return Ok(Err(IncrementalLinkReason::InvalidBaseline)),
    };
    if !baseline.image.matches(output, &file)? {
        return Ok(Err(IncrementalLinkReason::InvalidBaseline));
    }
    let clone = cfg!(target_os = "macos") && baseline.platform == Platform::MacosArm64;
    phases.image_validation_ns += elapsed(clock, started);
    let started = clock();
    let changes = match plan_changes(&baseline, functions, phases, clock, alloc) {
        Ok(changes) => changes,
        Err(reason) => return Ok(Err(reason)),
    };
    phases.plan_diff_ns += elapsed(clock, started).saturating_sub(phases.input_hash_ns);
    if changes.is_empty() {
        return Ok(Ok(0));
    }
    if baseline.has_veneers {
        return Ok(Err(IncrementalLinkReason::RelocationRequiresLayout));
    }
    let started = clock();
    let replacements = match relocate_changes(&baseline, &changes, alloc) {
        Ok(replacements) => replacements,
        Err(_) => return Ok(Err(IncrementalLinkReason::RelocationRequiresLayout)),
    };
    phases.relocation_ns += elapsed(clock, started);
    let staged = Staging::new(output, process_id)?;
    for change in &changes {
        let slot = &mut baseline.rows[change.row].slot;
        slot.len = change.function.record.code().len() as u64;
        slot.code_hash = change.code_hash;
        slot.relocs_hash = change.relocs_hash;
    }
    #[cfg(target_os = "macos")]
    if clone {
        let started = clock();
        let path = staged.image();
        // Verify both the opened source and published path around path-based clonefile.
        // The output lock holds for this entire operation; external writers must honor it.
        if !baseline.image.matches(output, &file)? {
            return Ok(Err(IncrementalLinkReason::InvalidBaseline));
        }
        clone_executable(output, &path)?;
        if !baseline.image.matches(output, &file)? {
            return Ok(Err(IncrementalLinkReason::InvalidBaseline));
        }
        let new_file = OpenOptions::new().read(true).write(true).open(&path)?;
        let new_metadata = new_file.metadata()?;
        if new_metadata.len() != baseline.image.len
            || (new_metadata.dev() == metadata.dev() && new_metadata.ino() == metadata.ino())
        {
            return Ok(Err(IncrementalLinkReason::InvalidBaseline));
        }
        let mut new_image = MappedImage::open(&new_file, len, true)?;
        phases.clone_map_ns += elapsed(clock, started);
        if !apply_changes(new_image.bytes_mut(), &baseline, &replacements, seed, alloc, phases, rehashed_pages, clock)? {
            return Ok(Err(IncrementalLinkReason::InvalidBaseline));
        }
        let started = clock();
        // MAP_SHARED writes are visible through the page cache when the clone is published.
        drop(new_image);
        phases.sync_ns += elapsed(clock, started);
        if !baseline.image.matches(output, &file)? {
            return Ok(Err(IncrementalLinkReason::InvalidBaseline));
        }
        fs::rename(path, output)?;
        baseline.image = FileStamp::of(&new_file.metadata()?);
        staged.publish_sidecar(output, &baseline, false, phases, clock, alloc)?;
        return Ok(Ok(changes.len()));
    }
    let started = clock();
    let mut mapped = MappedImage::open(&file, len, true)?;
    phases.clone_map_ns += elapsed(clock, started);
    if !apply_changes(mapped.bytes_mut(), &baseline, &replacements, seed, alloc, phases, rehashed_pages, clock)? {
        return Ok(Err(IncrementalLinkReason::InvalidBaseline));
    }
    let started = clock();
    // macOS may finalize mmap write timestamps when the last writable mapping goes away,
    // including for an ELF export hosted on macOS. Seal writes before taking the stamp.
    drop(mapped);
    phases.sync_ns += elapsed(clock, started);
    baseline.image = FileStamp::of(&file.metadata()?);
    staged.publish_sidecar(output, &baseline, false, phases, clock, alloc)?;
    Ok(Ok(changes.len()))
}

fn full_link(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    structure: [u8; 32],
    output: &Path,
    alloc: Alloc<'_>,
    phases: &mut IncrementalLinkPhases,
    clock: &impl Fn() -> Instant,
    process_id: u32,
) -> Result<(), IncrementalLinkError> {
    let mut baseline = Baseline {
        platform, structure, image: FileStamp::default(), text_at: 0, text_len: 0,
        has_veneers: false, rows: Vec::new(), addresses: BTreeMap::new(),
    };
    let mut bytes = AVec::new_in(alloc);
    let started = clock();
    export_padded(program, sections, platform, &mut bytes, &mut |laid, plan, members| {
        baseline.text_at = laid.text_at;
        baseline.text_len = plan.total_text_len() as u64;
        baseline.has_veneers = laid.veneers != 0;
        plan.incremental_slots(members, |member, file_offset, relro| {
            let len = member.record.code().len() as u64;
            let slot = IncrementalSlot {
                symbol: member.symbol,
                file_offset,
                vaddr: text_base(platform) + file_offset,
                capacity: function_slot_capacity(len),
                len,
                code_hash: hash_fn_code(member.record.code()),
                relocs_hash: relocation_digest(member.record),
            };
            baseline.rows.push(Row { slot, relro });
        });
        let addresses = core::cell::RefCell::new(&mut baseline.addresses);
        plan.incremental_addresses(laid, |target, at| {
            addresses.borrow_mut().insert((space_tag(target.space), target.symbol), at);
        }, |symbol, at| {
            addresses.borrow_mut().insert((STUB_TAG, symbol), at);
        });
    }, alloc)?;
    phases.full_export_ns += elapsed(clock, started);
    let started = clock();
    let staged = Staging::new(output, process_id)?;
    let path = staged.image();
    let mut file = OpenOptions::new().write(true).create_new(true).mode(0o755).open(&path)?;
    file.write_all(&bytes)?;
    file.set_permissions(fs::Permissions::from_mode(0o755))?;
    file.sync_all()?;
    fs::rename(path, output)?;
    baseline.image = FileStamp::of(&file.metadata()?);
    phases.sync_ns += elapsed(clock, started);
    staged.publish_sidecar(output, &baseline, true, phases, clock, alloc)
}

/// Export an executable and its slot table, or update the changed function slots in its image.
/// Writers to the same output path are serialized by an adjacent advisory lock.
/// Keep the executable, sidecar, and lock under the exporter's control while linking.
/// On macOS, the writer patches a copy-on-write clone before publishing it so the
/// kernel validates the updated Mach-O signature on a fresh inode.
/// Local reuse requires the same device, inode, length, mtime and ctime (nanoseconds).
/// Mach-O patches preserve the baseline UUID and hash only dirty signing pages; ELF
/// retains a content-derived build ID and therefore still scans the complete payload.
/// If the sidecar and executable disagree, the returned stats report why a full
/// re-layout was needed.
pub fn export_to_path_incremental(
    program: &RecordsProgramIn<'_>,
    sections: &[SectionStatic<'_>],
    platform: Platform,
    output: &Path,
    alloc: Alloc<'_>,
    clock: &impl Fn() -> Instant,
    process_id: u32,
) -> Result<IncrementalLinkStats, IncrementalLinkError> {
    let started = clock();
    let mut phases = IncrementalLinkPhases::default();
    let mut rehashed_pages = 0;
    let _lock = lock_output(output)?;
    let mut functions: Vec<_> = program.functions.iter().collect();
    functions.sort_unstable_by_key(|f| f.symbol);
    for pair in functions.windows(2) {
        if pair[0].symbol == pair[1].symbol {
            return Err(ExportError::TwoRecords { symbol: pair[0].symbol }.into());
        }
    }
    let phase = clock();
    let structure = structural_digest(program, sections, platform, &functions, alloc);
    phases.structural_hash_ns = elapsed(clock, phase);
    let seed = program.profile.map_or([0; 32], |profile| profile.digest);
    let phase = clock();
    let baseline = read_baseline(output);
    phases.baseline_read_ns = elapsed(clock, phase);
    let result = match baseline {
        Ok(baseline) if baseline.structure == structure && baseline.platform == platform => {
            patch_existing(output, baseline, &functions, &seed, alloc, &mut phases, &mut rehashed_pages, clock, process_id)?
        }
        Ok(_) => Err(IncrementalLinkReason::StructureChanged),
        Err(IncrementalLinkError::InvalidSidecar) => Err(IncrementalLinkReason::InvalidBaseline),
        Err(IncrementalLinkError::Io(e)) if e.kind() == io::ErrorKind::NotFound => Err(IncrementalLinkReason::MissingBaseline),
        Err(e) => return Err(e),
    };
    let (patched_in_place, relayed_out, reason) = match result {
        Ok(0) => (0, 0, IncrementalLinkReason::Unchanged),
        Ok(count) => (count, 0, IncrementalLinkReason::Patched),
        Err(reason) => {
            full_link(program, sections, platform, structure, output, alloc, &mut phases, clock, process_id)?;
            (0, 1, reason)
        }
    };
    Ok(IncrementalLinkStats {
        patched_in_place,
        relayed_out,
        untouched_fns: if relayed_out == 0 { functions.len() - patched_in_place } else { 0 },
        total_fns: functions.len(),
        elapsed_ns: elapsed(clock, started),
        rehashed_pages,
        phases,
        reason,
    })
}
