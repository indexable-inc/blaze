//! The program's native image on the engine's path (run.md, "Run and test read the engine's
//! answer", D147, piece R2): [`image_for`], the record a start hands the parent, keyed by its
//! inputs and found by that key on a repeat. No stage and no task: the old `Links` and `Native`
//! drive kinds (native_image.rs) made the same record inside the old request; here it is made
//! from the engine's own records the first time a start lacks it.
//!
//! WHAT THE IMAGE IS MADE FROM, every one a record the engine's check already put:
//! - each crate of the program's link closure (native_image.rs [`native_image::closure`]: the
//!   program's crate first, each crate before every crate it depends on), read from the unit
//!   graph's crate list (`Standing::graph`);
//! - each such crate's LINK TABLE: the `links` section of its `CrateScope` record, the record the
//!   Names stage put (`Standing::names`, `NamesStage::input_of`), filed by its job from the names
//!   it resolved (blaze-ladder native_links.rs `scope_table`);
//! - each such crate's build script's RUN, its `Script` record (marked into the same names
//!   stage by the Scripts stage), opened as outputs (native_image.rs [`native_image::script_outputs`]).
//!
//! THE KEY ([`image_key`]) covers the platform, the producer's id (D105), and for each
//! native-contributing closure crate in link order its
//! package, its `Links` name, the digest of its table's bytes (`table_digest`) and, when it has a
//! script, that run's name and out; on macOS the SDK's identity (blaze-apple-sdk `Sdk::identity`,
//! its version and build, never its folder), its content tree and every resolved SDK stub.
//!
//! THE LIBRARIES' INSTALL NAMES (macOS), before lookup: each library the link line asks for
//! (native_links.rs `program_libraries`) is named by its SDK stub, `<SDK>/usr/lib/lib<N>.tbd`
//! or `<SDK>/System/Library/Frameworks/<N>.framework/<N>.tbd`, read through the file system the
//! command was handed ([`NativeAsk::fs`], rule 75) and parsed by blaze-native tbd.rs. A stub
//! that is missing or does not read is a typed refusal naming the library, the crate that asks
//! for it and the path asked ([`NativeError::Stub`]); nothing is guessed from the name (rule 3).
//! The install names read are in the image's own key (natives.rs `native_key`).
//! The record is a plain drive record (blaze-drive record.rs `write_plain_head`): name the
//! program's `Native` name, source the key's digest, out the image's own key
//! (natives.rs `native_key`), reads each crate's (`Links`, table digest) and (`Script`, out),
//! payload the BNL2 image, the same record the old `Native` task wrote.
//!
//! FLOOR (rule 67): a hit is one read of the unit graph's record, one of each closure crate's
//! names record and of its script's record, all in place from the store's mapping (nothing
//! copied), one hash over the tables, the resolved stub reads on Darwin, and one get.
//! The `CrateScope` record's out moves on every names edit and is not the table's.
//!
//! A missing input is a typed error naming the crate ([`NativeError`]); a record at the key that
//! is not this program's image is refused by its key, never made again over (rule 3).

use core::fmt;

use blaze_drive::record::Stored;
use blaze_drive::{Input, Key, Kind, Name};
use blaze_id::CrateItemKey;
use blaze_ids::ContentId;
use blaze_ids::producer::{Native, ProducerId};
use blaze_ladder::native_links::{self, Asked, LibraryKind, Linked, Platform, ProgramCrate, Source, Table, TableError, TbdError};
use blaze_ladder::Covariant;
use blaze_own::cap::Vec as CapVec;
use blaze_own::Vec;
use blaze_world::crate_list::CrateGraph;
use bstd::cx::Cx;
use bstd::mem::Frame;

use crate::CliError;
use crate::engine_check::Standing;
use crate::engine_seeds::CrateAt;
use crate::graph_payload::PayloadError;
use crate::native_image::{self, ScriptOpen};
use crate::store::Store;

/// The rule a refusal here names.
const RULE: &str = "engine_native.rs";

/// The domain of [`image_key`]. 4: content-addressed by native link inputs only (excludes
/// `program` and pure-Rust crates with an empty link table and no build script, so binaries/tests
/// sharing a native closure share one store record and one dylib file). 3 hashed `program` and
/// every closure crate; 2 held the SDK version alone; 1 had no SDK identity.
const KEY_FORM: &str = "blaze-cli engine native image key 4";

/// Canonical 24-byte encoding of an empty valid state-0 link table (`native_links::write_table`
/// with 0 decls, 0 foreign names, 0 exports, 0 inits). A crate with no build script and this exact
/// table contributes nothing to the native link closure.
const EMPTY_LINK_TABLE: [u8; 24] = [
    native_links::TABLE_MAGIC[0],
    native_links::TABLE_MAGIC[1],
    native_links::TABLE_MAGIC[2],
    native_links::TABLE_MAGIC[3],
    native_links::TABLE_FORM.to_le_bytes()[0],
    native_links::TABLE_FORM.to_le_bytes()[1],
    0, 0, // state = 0 (table), reserved = 0
    0, 0, 0, 0, // decls = 0
    0, 0, 0, 0, // foreign = 0
    0, 0, 0, 0, // exports = 0
    0, 0, 0, 0, // inits = 0
];

/// Whether `c` contributes to the native image: a build script, or a link table other than the
/// canonical empty state-0 table (decls, foreign roots, Rust exports, a refusal, or malformed
/// bytes that `open_table` must still refuse).
#[inline]
fn contributes_native(c: &CrateIn<'_>) -> bool {
    c.script.is_some() || c.table != EMPTY_LINK_TABLE
}

/// The reserve of the image's scratch frame: the tables opened, the link line, the plan, the
/// layout and the image's bytes (a native script's archive is mapped, never copied here).
/// Virtual until touched; dropped when [`image_for`] returns.
const NATIVE_FRAME: usize = 4 << 30;

/// Maximum uncompressed `BNL2` native image size accepted when decoding a `BZR1` envelope
/// (256 MiB, bounded well inside [`NATIVE_FRAME`] and `u32::MAX`, rule 18).
const NATIVE_IMAGE_MAX_BYTES: usize = 256 << 20;

/// Decodes a stored `BNL2` native image payload: zero-copy borrow when raw/small, or `BZR1`
/// Level::Fast zstd decompressed into `scratch` when compressed.
fn decode_image_payload<'a, 's, 'w>(
    key: Key,
    payload: &'a [u8],
    scratch: &'s Frame,
) -> Result<crate::store::record_codec::Decoded<'a, &'s Frame>, NativeError<'w>> {
    crate::store::record_codec::decode_if_envelope_in(payload, NATIVE_IMAGE_MAX_BYTES, scratch)
        .map_err(|_| NativeError::Damaged { key, why: "its BZR1 native image envelope did not decode" })
}

/// Validates a stored `BNL2` native image payload header without decompressing its `BZR1` body,
/// returning its declared uncompressed byte length (used when a caller only needs `image.key`).
fn check_image_payload_header<'w>(key: Key, payload: &[u8]) -> Result<usize, NativeError<'w>> {
    if crate::store::record_codec::is_envelope(payload) {
        let Some(head) = payload.get(..crate::store::record_codec::HEADER_LEN) else {
            return Err(NativeError::Damaged { key, why: "its BZR1 native image envelope header is truncated" });
        };
        if head[4] != crate::store::record_codec::VERSION
            || (head[5] != 0 && head[5] != 1)
            || head[6] != 0
            || head[7] != 0
        {
            return Err(NativeError::Damaged { key, why: "its BZR1 native image envelope header is malformed" });
        }
        let raw_len = usize::try_from(u32::from_le_bytes([head[8], head[9], head[10], head[11]])).unwrap_or(usize::MAX);
        if raw_len == 0 || raw_len > NATIVE_IMAGE_MAX_BYTES {
            return Err(NativeError::Damaged { key, why: "its BZR1 native image declares an invalid uncompressed length" });
        }
        Ok(raw_len)
    } else {
        Ok(payload.len())
    }
}

/// What the image needs beyond the check's records, handed down from the command's edge (R1 puts
/// it in `Standing::native`).
pub(crate) struct NativeAsk<'r> {
    /// All deferred C requests and images in this command use one Darwin SDK snapshot.
    pub(crate) sdk_tree: std::sync::OnceLock<std::io::Result<ContentId>>,
    /// The native linker producer's id (D105): `producers.get::<Native>()`.
    pub(crate) producer: ProducerId<Native>,
    /// `HOME`, read at the edge (needed by `blaze-proc-macro` clang shelf setup and run records).
    pub(crate) home: Option<&'r str>,
    /// Canonical home root (`BLAZE_HOME` overriding `HOME/.blaze`): where a native script's
    /// stored archives and C caches live (`scripts::file_area`, `CTasks`).
    pub(crate) home_root: Option<crate::store::HomeRoot<'r>>,
    /// The command's frame, where a refusal's words are kept for the caller to print.
    pub(crate) words: &'r Frame,
    /// The file system the command was handed: the SDK's library stubs are read through it.
    pub(crate) fs: bstd::fs::Fs,
    /// Online vs offline policy for on-demand pinned clang shelf fetch (`--offline`, rule 75).
    pub(crate) shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode,
    /// TLS certificate overrides read at the command edge (`SSL_CERT_FILE`, `SSL_CERT_DIR`).
    pub(crate) tls: blaze_proc_macro::clang_shelf::TlsCertPlaces<'r>,
}

/// Why a library's SDK stub gave no install name.
#[derive(Debug)]
pub(crate) enum StubWhy<'w> {
    /// No file at the path asked: the SDK has no such library (a header-only framework such as
    /// `Kernel` has no stub).
    Missing,
    /// The folder or the file could not be opened or read (the file system's words).
    Unread { words: &'w str },
    /// The file is no text stub blaze-native tbd.rs reads, or names no macOS arm64 library.
    Form(TbdError),
}

impl fmt::Display for StubWhy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StubWhy::Missing => write!(f, "is not there: the SDK has no such library"),
            StubWhy::Unread { words } => write!(f, "could not be read: {words}"),
            StubWhy::Form(why) => write!(f, "is refused: {why}"),
        }
    }
}

/// Why the program has no native image; each names the crate, record or key it is about (rule
/// 19) and this file as the rule.
#[derive(Debug)]
pub(crate) enum NativeError<'w> {
    /// The command's store refused a read or a put, or a record it holds does not open.
    Store(CliError),
    /// This build's target has no image form (blaze-native `Platform`).
    Platform { triple: &'static str },
    /// The scratch frame could not be reserved ([`NATIVE_FRAME`]).
    Frame,
    /// The closure handed in holds no crate, so it names no program.
    NoProgram,
    /// The unit graph's record is not a `UnitGraph` payload.
    Graph { name: Name, why: PayloadError },
    /// The unit graph made no world, so no crate has a row (its record's finding says why).
    NoWorld { name: Name },
    /// The closure's first crate, the program's, is not a row of the unit graph's crate list.
    NotListed { krate: CrateItemKey },
    /// The program's crate is not a linked crate of the checkout (a library of the macro side,
    /// a proc-macro crate, or a crate whose root is not under the checkout's `/0/`).
    NotAProgram { package: &'w str },
    /// A crate the program links that the closure handed in does not hold.
    NotHanded { package: &'w str },
    /// A crate the program links whose names failed: it has no `CrateScope` record.
    NoNames { package: &'w str },
    /// A crate whose `CrateScope` record holds no link table (`why`).
    NoTable { package: &'w str, why: &'static str },
    /// A crate's link table is not one of this form.
    TableForm { package: &'w str, why: TableError },
    /// A crate's table is its refusal (front2 links.rs): the program cannot link it.
    TableRefused { package: &'w str, words: &'w str },
    /// A crate list row names a build-script run of no kind (crate_list.rs `script`).
    ScriptKind { package: &'w str },
    /// A crate's build script has no run record (it failed, or was never run).
    NoScript { package: &'w str, script: Name },
    /// A crate's `Script` record is not a build script's outputs.
    Script { package: &'w str, script: Name, why: ScriptOpen },
    /// The link refused the program's crates (blaze-ladder natives.rs `NativeError`, its words).
    Link { what: &'static str, words: &'w str },
    /// macOS: the command has no SDK (its refusal's words), and every library's install name is
    /// its SDK stub's.
    Sdk { words: &'w str },
    /// macOS: `package` links `library` (`-l<N>` or `-framework <N>`), whose stub at `path` (the
    /// SDK's folder, then the stub's path under it) gave no install name.
    Stub { package: &'w str, library: &'w str, path: &'w str, why: StubWhy<'w> },
    /// A record at the image's key that is not this program's image.
    Damaged { key: Key, why: &'static str },
    /// `package`'s build script deferred C requests (its compiles were answered and kept), and
    /// they gave no built record: `words` say why (native_runner_c.rs `CTaskWhy`: a compile's
    /// first lines, an assumption that failed, a refusal).
    CTasks { package: &'w str, words: &'w str },
    /// The image could not be made ready for the program's start ([`send_of`]): its record
    /// did not read back, its descriptor or its Mach-O headers did not read, a word names no
    /// crate's export, or its file could not be put under the records folder.
    Send { words: &'w str },
}

/// Whether a suite's native library can be loaded lazily on first foreign symbol reference,
/// or must be loaded eagerly before the entry runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NativeLoadMode {
    /// Must be loaded before entry: defines/overrides a symbol in
    /// `test_cache::classify_outside_symbol`'s pure allowlist (e.g. a custom `malloc`), so even
    /// pure Rust code calling that symbol must bind through the native library.
    Eager,
    /// Safe to load lazily on demand: exports no pure-allowlist symbol, so a pure Rust test that
    /// never references an impure/foreign `Space::Outside` target never `dlopen`s the library
    /// and never runs its C initializers. When a test does reference an impure/foreign target,
    /// `Down::Native` is sent lazily before placement and any C initializers run on the waking
    /// main thread before entering that function.
    Lazy,
}

/// What a program's start is handed of its native image (blaze-launch wire/run.rs
/// `Down::Native`'s rule): sent exactly when the image holds native code of its crates.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NativeSend<'w> {
    /// The library's file in `<HOME>/` [`crate::run_parent::RECORDS`]: named by the image's
    /// key (which covers every input of its bytes, rule 21), so a found image is filed once and
    /// never hashed again; `BLAZE_LAUNCH_NATIVE` and `Down::Native.library` both name it.
    pub(crate) library: blaze_launch::wire::RecordId,
    /// `library`'s 64 hex digits, for the start's environment.
    pub(crate) hex: &'w str,
    /// In word order (the descriptor's names table), each word's Rust function by its fn
    /// instance symbol (blaze-ladder symbols.rs `fn_symbol` of the export's item, no type
    /// arguments: an exported fn is not generic). One symbol, one slot: a Rust caller of the
    /// same fn and C's word share its thunk, so the function has one address.
    pub(crate) words: &'w [blaze_launch::wire::run::Symbol],
    /// Each word's export by its library item, in word order: what the run's roots root
    /// (blaze-ladder run/special.rs `run_roots`'s `exports`), as no Rust record need call it.
    pub(crate) items: &'w [blaze_id::ItemKey],
    /// Whether this image can be loaded lazily for pure `blaze test` runs (`Lazy`) or must be
    /// loaded eagerly before entry (`Eager`).
    pub(crate) load_mode: NativeLoadMode,
}

/// The program's image as `blaze run` hands it on: its key (the start list is rooted beside
/// it) and what its start is sent, `None` for an image with no native code.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ProgramImage<'w> {
    pub(crate) key: Key,
    pub(crate) send: Option<NativeSend<'w>>,
}

/// The program's laid-out native image, Rust C exports, and Rust `.init_array`/`__mod_init_func`
/// initializer statics for `blaze export` (`build/mod.rs`, `blaze_export::RecordsProgramIn`).
pub(crate) struct ExportNative<'a> {
    /// `None` when the program links no native C objects, initializers, Rust words, or extra libs.
    pub(crate) image: Option<blaze_native::image::Image<'a>>,
    /// Sorted by `name`, for `blaze_export::RecordsProgramIn::exports`.
    pub(crate) exports: Covariant<'a, CapVec<blaze_export::CExport<'a>>>,
    /// The library items of the Rust functions the native image's C words call, for `run_roots`.
    pub(crate) items: Covariant<'a, CapVec<blaze_id::ItemKey>>,
    /// Rust `#[link_section = ".init_array..."]` (Linux) or `"__DATA,__mod_init_func"` (macOS)
    /// initializer statics across all crates in the program closure: `(library item key, priority)`.
    pub(crate) inits: Covariant<'a, CapVec<(blaze_id::ItemKey, Option<u32>)>>,
}

/// Keep the first initializer of each adjacent run for the same library item.
fn sort_inits(inits: &mut CapVec<(blaze_id::ItemKey, Option<u32>)>) {
    inits.sort_unstable_by(|a, b| {
        a.1.unwrap_or(u32::MAX)
            .cmp(&b.1.unwrap_or(u32::MAX))
            .then_with(|| a.0.cmp(&b.0))
    });
    crate::engine_listing_record::dedup_sorted_by_key(inits, |init| init.0);
}

/// The install name every image links and the launcher has already loaded.
const LIB_SYSTEM: &[u8] = b"/usr/lib/libSystem.B.dylib";
/// The base C and math library sonames every Linux image links and the launcher has already loaded.
const LIBC_LINUX: &[u8] = b"libc.so.6";
const LIBM_LINUX: &[u8] = b"libm.so.6";

/// Why an ELF shared object's headers could not be inspected by [`elf_holds_native`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ElfNativeRead {
    NotElf,
    Bounds(&'static str),
    BadPhEntSize,
    StrtabOutsideLoads,
}

impl fmt::Display for ElfNativeRead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ElfNativeRead::NotElf => f.write_str("the record is not a 64-bit little-endian ELF file"),
            ElfNativeRead::Bounds(what) => write!(f, "{what} runs past the ELF file's end"),
            ElfNativeRead::BadPhEntSize => f.write_str("unexpected e_phentsize in ELF header"),
            ElfNativeRead::StrtabOutsideLoads => f.write_str("DT_STRTAB lies outside every PT_LOAD"),
        }
    }
}

/// Whether the arm64 ELF shared object `file` holds native code of the program's crates: a byte
/// of `.text`, or a `DT_NEEDED` library besides `libc.so.6` / `libm.so.6` (which the launcher
/// already has).
fn elf_holds_native(file: &[u8]) -> Result<bool, ElfNativeRead> {
    let u16_at = |at: usize| file.get(at..at + 2).and_then(|b| b.try_into().ok()).map(u16::from_le_bytes).ok_or(ElfNativeRead::Bounds("an ELF header field"));
    let u32_at = |at: usize| file.get(at..at + 4).and_then(|b| b.try_into().ok()).map(u32::from_le_bytes).ok_or(ElfNativeRead::Bounds("an ELF field"));
    let u64_at = |at: usize| file.get(at..at + 8).and_then(|b| b.try_into().ok()).map(u64::from_le_bytes).ok_or(ElfNativeRead::Bounds("an ELF field"));
    if file.get(0..6) != Some(&[0x7F, b'E', b'L', b'F', 2, 1][..]) {
        return Err(ElfNativeRead::NotElf);
    }
    // Check `.text` section size via section headers (native_so.rs always emits them).
    let shoff = usize::try_from(u64_at(40)?).map_err(|_| ElfNativeRead::Bounds("e_shoff"))?;
    let shentsize = usize::from(u16_at(58)?);
    let shnum = usize::from(u16_at(60)?);
    let shstrndx = usize::from(u16_at(62)?);
    if shoff > 0 && shnum > 0 && shentsize == 64 && shstrndx < shnum {
        if file.get(shoff..).map_or(true, |tail| shnum > tail.len() / 64) {
            return Err(ElfNativeRead::Bounds("section headers"));
        }
        let shstr_hdr = shoff + shstrndx * 64;
        let shstr_off = usize::try_from(u64_at(shstr_hdr + 24)?).map_err(|_| ElfNativeRead::Bounds(".shstrtab offset"))?;
        let shstr_len = usize::try_from(u64_at(shstr_hdr + 32)?).map_err(|_| ElfNativeRead::Bounds(".shstrtab size"))?;
        let shstr = file.get(shstr_off..shstr_off.saturating_add(shstr_len)).ok_or(ElfNativeRead::Bounds(".shstrtab"))?;
        for k in 0..shnum {
            let s = shoff + k * 64;
            let name_off = usize::try_from(u32_at(s)?).map_err(|_| ElfNativeRead::Bounds("sh_name"))?;
            if let Some(rest) = shstr.get(name_off..) {
                let name = rest.split(|b| *b == 0).next().unwrap_or(rest);
                if name == b".text" && u64_at(s + 32)? > 0 {
                    return Ok(true);
                }
            }
        }
    }
    // Check `DT_NEEDED` entries via `PT_DYNAMIC` and `PT_LOAD`.
    let phoff = usize::try_from(u64_at(32)?).map_err(|_| ElfNativeRead::Bounds("e_phoff"))?;
    let phentsize = usize::from(u16_at(54)?);
    let phnum = usize::from(u16_at(56)?);
    if phentsize != 56 {
        return Err(ElfNativeRead::BadPhEntSize);
    }
    if file.get(phoff..).map_or(true, |tail| phnum > tail.len() / 56) {
        return Err(ElfNativeRead::Bounds("program headers"));
    }
    let mut dynamic: Option<(usize, usize)> = None;
    for k in 0..phnum {
        let p = phoff + k * 56;
        if u32_at(p)? == 2 {
            let off = usize::try_from(u64_at(p + 8)?).map_err(|_| ElfNativeRead::Bounds("PT_DYNAMIC offset"))?;
            let len = usize::try_from(u64_at(p + 32)?).map_err(|_| ElfNativeRead::Bounds("PT_DYNAMIC size"))?;
            dynamic = Some((off, len));
            break;
        }
    }
    let Some((dyn_off, dyn_len)) = dynamic else { return Ok(false) };
    // descriptor::read bounds the program headers, not the PT_DYNAMIC bytes
    // they describe. Bound both passes before adding entry offsets.
    if file.get(dyn_off..).map_or(true, |tail| dyn_len > tail.len()) {
        return Err(ElfNativeRead::Bounds("PT_DYNAMIC"));
    }
    let (mut strtab_va, mut strsz) = (None, None);
    let mut off = 0usize;
    while off + 16 <= dyn_len {
        let tag = u64_at(dyn_off + off)?;
        let val = u64_at(dyn_off + off + 8)?;
        match tag {
            0 => break,
            5 => strtab_va = Some(val),
            10 => strsz = Some(val),
            _ => {}
        }
        off += 16;
    }
    let (Some(strtab_va), Some(strsz)) = (strtab_va, strsz) else { return Ok(false) };
    let mut strtab_off = None;
    for k in 0..phnum {
        let p = phoff + k * 56;
        if u32_at(p)? == 1 {
            let p_off = u64_at(p + 8)?;
            let p_vaddr = u64_at(p + 16)?;
            let p_filesz = u64_at(p + 32)?;
            if strtab_va >= p_vaddr && strsz <= p_filesz && strtab_va - p_vaddr <= p_filesz - strsz {
                let offset = p_off.checked_add(strtab_va - p_vaddr).ok_or(ElfNativeRead::Bounds("DT_STRTAB offset"))?;
                strtab_off = Some(usize::try_from(offset).map_err(|_| ElfNativeRead::Bounds("DT_STRTAB offset"))?);
                break;
            }
        }
    }
    let Some(strtab_off) = strtab_off else { return Err(ElfNativeRead::StrtabOutsideLoads) };
    let strsz_usize = usize::try_from(strsz).map_err(|_| ElfNativeRead::Bounds("DT_STRSZ"))?;
    let strtab = file.get(strtab_off..strtab_off.saturating_add(strsz_usize)).ok_or(ElfNativeRead::Bounds("DT_STRTAB"))?;
    let mut off = 0usize;
    while off + 16 <= dyn_len {
        let tag = u64_at(dyn_off + off)?;
        let val = u64_at(dyn_off + off + 8)?;
        if tag == 0 {
            break;
        }
        if tag == 1 {
            let name_off = usize::try_from(val).map_err(|_| ElfNativeRead::Bounds("DT_NEEDED offset"))?;
            let rest = strtab.get(name_off..).ok_or(ElfNativeRead::Bounds("DT_NEEDED"))?;
            let end = rest.iter().position(|&byte| byte == 0).ok_or(ElfNativeRead::Bounds("DT_NEEDED terminator"))?;
            let name = &rest[..end];
            if name != LIBC_LINUX && name != LIBM_LINUX {
                return Ok(true);
            }
        }
        off += 16;
    }
    Ok(false)
}

/// Whether the arm64 Mach-O image `file` holds native code of the program's crates: a byte of
/// `__TEXT,__text`, or a library besides libSystem (which the launcher has). The words and the
/// initializers live in that text, so an image with neither holds nothing a start would load.
fn macho_holds_native(file: &[u8]) -> Result<bool, &'static str> {
    let u32_at = |bytes: &[u8], at: usize| {
        bytes.get(at..).and_then(|rest| rest.get(..4)).and_then(|b| b.try_into().ok())
            .map(u32::from_le_bytes).ok_or("a load command field past its end")
    };
    if u32_at(file, 0)? != 0xfeed_facf {
        return Err("the record is not a 64-bit Mach-O file");
    }
    let ncmds = u32_at(file, 16)?;
    let len = usize::try_from(u32_at(file, 20)?).map_err(|_| "load command length exceeds usize")?;
    let mut commands = file.get(32..).and_then(|rest| rest.get(..len)).ok_or("truncated Mach-O load commands")?;
    for _ in 0..ncmds {
        let cmd = u32_at(commands, 0)?;
        let size = usize::try_from(u32_at(commands, 4)?).map_err(|_| "a load command size exceeds usize")?;
        if size < 8 {
            return Err("a load command shorter than its header");
        }
        let command = commands.get(..size).ok_or("a load command past the file's end")?;
        match cmd {
            // LC_SEGMENT_64: its sections, 80 bytes each from +72 (<mach-o/loader.h>).
            0x19 => {
                let count = usize::try_from(u32_at(command, 64)?).map_err(|_| "a section count exceeds usize")?;
                let len = count.checked_mul(80).ok_or("section table length overflow")?;
                let sections = command.get(72..).and_then(|rest| rest.get(..len)).ok_or("sections past the load command")?;
                for section in sections.chunks_exact(80) {
                    if section.starts_with(b"__text\0") && section[16..].starts_with(b"__TEXT\0") {
                        let size = <[u8; 8]>::try_from(&section[40..48]).map_err(|_| "a truncated section size")?;
                        if u64::from_le_bytes(size) > 0 {
                            return Ok(true);
                        }
                    }
                }
            }
            // LC_LOAD_DYLIB, LC_LOAD_WEAK_DYLIB: the name from name.offset.
            0xc | 0x8000_0018 => {
                let offset = usize::try_from(u32_at(command, 8)?).map_err(|_| "a library name offset exceeds usize")?;
                let end = command.get(offset..).ok_or("a library name past its command")?;
                let nul = end.iter().position(|&byte| byte == 0).ok_or("unterminated Mach-O library name")?;
                let name = &end[..nul];
                if name != LIB_SYSTEM {
                    return Ok(true);
                }
            }
            _ => {}
        }
        commands = commands.get(size..).ok_or("a load command past the file's end")?;
    }
    Ok(false)
}

/// Whether a Mach-O dylib exports any defined external symbol that shadows a symbol in
/// `test_cache::classify_outside_symbol`'s pure allowlist (e.g., a custom C `malloc` or `memcpy`).
/// Fails closed (`true`, forcing eager loading) on truncated headers or absent `LC_SYMTAB`.
fn macho_exports_pure_symbol(file: &[u8]) -> bool {
    let u32_at = |at: usize| {
        file.get(at..at.saturating_add(4))
            .and_then(|b| b.try_into().ok())
            .map(u32::from_le_bytes)
    };
    if u32_at(0) != Some(0xfeed_facf) {
        return true;
    }
    let Some(ncmds) = u32_at(16).and_then(|v| usize::try_from(v).ok()) else {
        return true;
    };
    let mut at = 32usize;
    let mut saw_symtab = false;
    for _ in 0..ncmds {
        let Some(cmd) = u32_at(at) else { return true };
        let Some(size) = u32_at(at + 4).and_then(|v| usize::try_from(v).ok()) else { return true };
        if size < 8 || file.get(at..).map_or(true, |rest| rest.len() < size) {
            return true;
        }
        // LC_SYMTAB (0x2): symoff (+8), nsyms (+12), stroff (+16), strsize (+20).
        if cmd == 0x2 {
            if size < 24 { return true; }
            saw_symtab = true;
            let Some(symoff) = u32_at(at + 8).and_then(|v| usize::try_from(v).ok()) else { return true };
            let Some(nsyms) = u32_at(at + 12).and_then(|v| usize::try_from(v).ok()) else { return true };
            let Some(stroff) = u32_at(at + 16).and_then(|v| usize::try_from(v).ok()) else { return true };
            let Some(strsize) = u32_at(at + 20).and_then(|v| usize::try_from(v).ok()) else { return true };
            let Some(str_end) = stroff.checked_add(strsize) else { return true };
            let Some(strtab) = file.get(stroff..str_end) else { return true };
            if file.get(symoff..).map_or(true, |rest| nsyms > rest.len() / 16) { return true; }
            for k in 0..nsyms {
                let Some(row) = k.checked_mul(16).and_then(|off| symoff.checked_add(off)) else {
                    return true;
                };
                let Some(n_strx) = u32_at(row).and_then(|v| usize::try_from(v).ok()) else { return true };
                let Some(&n_type) = file.get(row + 4) else { return true };
                // Non-STAB (`n_type & 0xe0 == 0`), defined in a section (`N_SECT = 0x0e`), external (`N_EXT = 0x01`).
                if (n_type & 0xef) == 0x0f {
                    let Some(rest) = strtab.get(n_strx..) else { return true };
                    let Some(nul) = rest.iter().position(|&byte| byte == 0) else { return true };
                    let raw = &rest[..nul];
                    let unmangled = raw.strip_prefix(b"_").unwrap_or(raw);
                    let Ok(name) = core::str::from_utf8(unmangled) else { return true };
                    if crate::test_cache::classify_outside_symbol(name).is_ok() {
                        return true;
                    }
                }
            }
        }
        let Some(next) = at.checked_add(size) else { return true };
        at = next;
    }
    !saw_symtab
}

/// Whether an arm64 ELF shared object exports any defined global/weak symbol in `.dynsym` that
/// shadows a pure allowlist symbol. Fails closed (`true`, forcing eager loading) on truncated
/// headers or absent `.dynsym`/`.dynstr`.
fn elf_exports_pure_symbol(file: &[u8]) -> bool {
    let u16_at = |at: usize| {
        file.get(at..at.saturating_add(2))
            .and_then(|b| b.try_into().ok())
            .map(u16::from_le_bytes)
    };
    let u32_at = |at: usize| {
        file.get(at..at.saturating_add(4))
            .and_then(|b| b.try_into().ok())
            .map(u32::from_le_bytes)
    };
    let u64_at = |at: usize| {
        file.get(at..at.saturating_add(8))
            .and_then(|b| b.try_into().ok())
            .map(u64::from_le_bytes)
    };
    if file.get(0..6) != Some(&[0x7F, b'E', b'L', b'F', 2, 1][..]) {
        return true;
    }
    let Some(shoff) = u64_at(40).and_then(|v| usize::try_from(v).ok()) else { return true };
    let Some(shentsize) = u16_at(58).map(usize::from) else { return true };
    let Some(shnum) = u16_at(60).map(usize::from) else { return true };
    if shoff == 0 || shnum == 0 || shentsize != 64 || file.get(shoff..).map_or(true, |rest| shnum > rest.len() / 64) {
        return true;
    }
    for k in 0..shnum {
        let Some(s) = k.checked_mul(64).and_then(|off| shoff.checked_add(off)) else { return true };
        let Some(sh_type) = u32_at(s + 4) else { return true };
        // SHT_DYNSYM == 11
        if sh_type != 11 {
            continue;
        }
        let Some(dynsym_off) = u64_at(s + 24).and_then(|v| usize::try_from(v).ok()) else { return true };
        let Some(dynsym_size) = u64_at(s + 32).and_then(|v| usize::try_from(v).ok()) else { return true };
        let Some(link) = u32_at(s + 40).and_then(|v| usize::try_from(v).ok()) else { return true };
        let Some(entsize) = u64_at(s + 56).and_then(|v| usize::try_from(v).ok()) else { return true };
        if link >= shnum || entsize < 24 || file.get(dynsym_off..).map_or(true, |rest| dynsym_size > rest.len()) {
            return true;
        }
        let Some(str_sh) = link.checked_mul(64).and_then(|off| shoff.checked_add(off)) else { return true };
        let Some(str_off) = u64_at(str_sh + 24).and_then(|v| usize::try_from(v).ok()) else { return true };
        let Some(str_size) = u64_at(str_sh + 32).and_then(|v| usize::try_from(v).ok()) else { return true };
        let Some(str_end) = str_off.checked_add(str_size) else { return true };
        let Some(dynstr) = file.get(str_off..str_end) else { return true };
        let nsyms = dynsym_size / entsize;
        for i in 0..nsyms {
            let Some(row) = i.checked_mul(entsize).and_then(|off| dynsym_off.checked_add(off)) else {
                return true;
            };
            let Some(st_name) = u32_at(row).and_then(|v| usize::try_from(v).ok()) else { return true };
            let Some(&st_info) = file.get(row + 4) else { return true };
            let Some(st_shndx) = u16_at(row + 6) else { return true };
            // Defined (`st_shndx != SHN_UNDEF`) and global/weak (`bind != STB_LOCAL`).
            if st_shndx != 0 && (st_info >> 4) != 0 {
                let Some(rest) = dynstr.get(st_name..) else { return true };
                let Some(nul) = rest.iter().position(|&byte| byte == 0) else { return true };
                let Ok(name) = core::str::from_utf8(&rest[..nul]) else { return true };
                if crate::test_cache::classify_outside_symbol(name).is_ok() {
                    return true;
                }
            }
        }
        return false;
    }
    true
}

/// What the start of the program whose image is `payload` is sent ([`NativeSend`]), `None`
/// when the image holds no native code: on macOS by its Mach-O headers
/// ([`macho_holds_native`]); on Linux by its descriptor and ELF headers ([`elf_holds_native`]).
/// The file is put at `<HOME>/` [`crate::run_parent::RECORDS`]`/<the key's hex>` when it is not
/// there.
fn send_of<'w>(cx: &Cx, key: Key, payload: &[u8], crates: &[CrateIn<'_>], platform: Platform, ask: &NativeAsk<'w>, scratch: &Frame) -> Result<Option<NativeSend<'w>>, NativeError<'w>> {
    let refused = |words: &str| NativeError::Send { words: held(words, ask) };
    let (descriptor, names) = blaze_native::descriptor::read(payload, platform).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("its descriptor: {why:?}")).as_str()))?;
    let described = descriptor.words > 0 || descriptor.inits > 0 || descriptor.pointers > 0;
    let holds = match platform {
        Platform::MacosArm64 => described || macho_holds_native(payload).map_err(refused)?,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => described || elf_holds_native(payload).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str()))?,
    };
    if !holds {
        return Ok(None);
    }
    let shadows_pure = match platform {
        Platform::MacosArm64 => macho_exports_pure_symbol(payload),
        Platform::LinuxArm64 | Platform::LinuxX86_64 => elf_exports_pure_symbol(payload),
    };
    let load_mode = if descriptor.inits > 0 || shadows_pure {
        NativeLoadMode::Eager
    } else {
        NativeLoadMode::Lazy
    };
    let mut words: Vec<blaze_launch::wire::run::Symbol, &'w Frame> = Vec::with_capacity_in(names.len(), ask.words);
    let mut items: Vec<blaze_id::ItemKey, &'w Frame> = Vec::with_capacity_in(names.len(), ask.words);
    if !names.is_empty() {
        // Each word's Rust function: the export of that name among the crates' tables.
        let erased = blaze_own::Erased::new(scratch);
        let alloc = erased.handle();
        // Index only requested spellings, preserving the first matching export in link order.
        let mut exports = with alloc = alloc {
            let mut requested = crate::guarded::guard(blaze_hash::cap::Map::with_capacity(names.len()), alloc);
            for i in 0..names.len() {
                let Some(name) = names.get(i) else { return Err(refused("a word's name is past its table")) };
                requested.0.insert(name, None::<blaze_id::ItemKey>);
            }
            requested
        };
        for c in crates.iter() {
            let links = match native_links::open_table(c.table, alloc) {
                Ok(Table::Links(links)) => links,
                Ok(Table::Refused(words)) => return Err(NativeError::TableRefused { package: held(c.package, ask), words: held(words, ask) }),
                Err(why) => return Err(NativeError::TableForm { package: held(c.package, ask), why }),
            };
            for export in links.exports.iter() {
                let mangled = blaze_native::resolve::mangle(platform, export.name, alloc).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("the export `{}`: {why:?}", export.name)).as_str()))?;
                if let Some(slot) = exports.0.get_mut(mangled.as_slice()) {
                    slot.get_or_insert(export.item);
                }
            }
        }
        for i in 0..names.len() {
            let Some(name) = names.get(i) else { return Err(refused("a word's name is past its table")) };
            let found = exports.0.get(name).copied().flatten();
            let Some(item) = found else {
                return Err(refused(blaze_own::text::format(scratch, core::format_args!("word {i} `{}` is no crate's export", core::str::from_utf8(name).unwrap_or("(not UTF-8)"))).as_str()));
            };
            let checker = blaze_ladder::front2::keys::checker_of(item);
            let symbol = blaze_ladder::symbols::fn_symbol(checker, blaze_typeck::List::EMPTY, blaze_typeck::PTys::EMPTY, alloc)
                .map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("word {i}'s symbol: {why:?}")).as_str()))?;
            words.push(blaze_launch::wire::run::Symbol(symbol.0));
            items.push(item);
        }
    }
    // The file the child opens, under the command's canonical home root (`$BLAZE_HOME/run/records`
    // or `$HOME/.blaze/run/records`, matching `own_process.rs` and `test_drive.rs`).
    let Some(home_root) = ask.home_root else {
        return Err(refused("BLAZE_HOME and HOME are not set, so the records folder has no place"));
    };
    let dir = home_root
        .open_subpath(cx, &ask.fs, crate::run_parent::RECORDS, scratch)
        .map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("the records folder: {why}")).as_str()))?;
    let hex = blaze_own::text::format(scratch, core::format_args!("{}", Hex(&key.0.0)));
    let name = bstd::path::Path::new(hex.as_str()).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str()))?;
    if dir.stat(cx, &name).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str()))?.is_none() {
        dir.publish(cx, &name, bstd::fs::Content::bytes(payload), bstd::fs::Durable::No).map_err(|why| refused(blaze_own::text::format(scratch, core::format_args!("the library's file: {why}")).as_str()))?;
    }
    Ok(Some(NativeSend { library: blaze_launch::wire::RecordId(key.0.0), hex: held(hex.as_str(), ask), words: words.into_bump_slice(), items: items.into_bump_slice(), load_mode }))
}

/// 32 bytes as 64 lowercase hex digits.
struct Hex<'b>(&'b [u8; 32]);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}

impl fmt::Display for NativeError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NativeError::Store(error) => write!(f, "the program's native image: {error} ({RULE})"),
            NativeError::Platform { triple } => write!(f, "no native image is made for the target `{triple}`: only arm64 macOS, arm64 Linux, and x86_64 Linux (blaze-native `Platform`, {RULE})"),
            NativeError::Frame => write!(f, "the native image's frame of {NATIVE_FRAME} bytes could not be reserved ({RULE} `NATIVE_FRAME`)"),
            NativeError::NoProgram => write!(f, "the native image was asked for no crate: the closure handed in is empty ({RULE} `image_for`)"),
            NativeError::Graph { name, why } => write!(f, "the unit graph {name}, read for the program's crates: {why} ({RULE})"),
            NativeError::NoWorld { name } => write!(f, "the unit graph {name} made no world, so the program has no crates (the graph's record says why; {RULE})"),
            NativeError::NotListed { krate } => write!(f, "the program's crate {krate:?} is not a row of the unit graph's crate list ({RULE})"),
            NativeError::NotAProgram { package } => write!(f, "`{package}` is not a program of the checkout: no linked crate rooted under it ({RULE})"),
            NativeError::NotHanded { package } => write!(f, "the program links `{package}`, which the closure handed in does not hold ({RULE} `image_for`)"),
            NativeError::NoNames { package } => write!(f, "the program links `{package}`, whose names failed: it has no `CrateScope` record, so no link table ({RULE})"),
            NativeError::NoTable { package, why } => write!(f, "the `CrateScope` record of `{package}` holds no link table: {why} ({RULE})"),
            NativeError::TableForm { package, why } => write!(f, "the link table of `{package}` does not open: {why:?} (blaze-ladder native_links.rs `open_table`, {RULE})"),
            NativeError::TableRefused { package, words } => write!(f, "the link table of `{package}` was refused: {words} ({RULE})"),
            NativeError::ScriptKind { package } => write!(f, "the crate list row of `{package}` names a build-script run of no kind (crate_list.rs `script`, {RULE})"),
            NativeError::NoScript { package, script } => write!(f, "the build script of `{package}` has no run record ({script}): it failed or was not run ({RULE})"),
            NativeError::Script { package, script, why } => write!(f, "the build script run {script} of `{package}` is not a script's outputs: {why:?} (native_image.rs `script_outputs`, {RULE})"),
            NativeError::Link { what, words } => write!(f, "{what}: {words} ({RULE})"),
            NativeError::Sdk { words } => write!(f, "the program's native image names each library by the macOS SDK's stub, and {words} ({RULE})"),
            NativeError::Stub { package, library, path, why } => {
                write!(f, "`{package}` links {library}, whose SDK stub {path} {why}; its install name is read from that stub, never made from the name (blaze-native libraries.rs, rule 3; {RULE})")
            }
            NativeError::Damaged { key, why } => write!(f, "the record at the native image's key {key:?} is {why} ({RULE})"),
            NativeError::CTasks { package, words } => write!(f, "the build script of `{package}` deferred its C compiles to the program's image: {words} (native_runner_c.rs, {RULE})"),
            NativeError::Send { words } => write!(f, "the program's native image could not be handed to its start: {words} ({RULE} `send_of`, blaze-launch wire/run.rs `Down::Native`)"),
        }
    }
}

/// What [`image_in_with_payload`] did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Image {
    /// Where the record is: the key a start hands the parent (`Down::Native`).
    pub(crate) key: Key,
    /// Made now and put (`false`: found by its key).
    pub(crate) made: bool,
    /// The image's bytes (the record's payload).
    pub(crate) bytes: usize,
}

/// One crate of the program as the image takes it, in link order.
#[derive(Clone, Copy)]
pub(crate) struct CrateIn<'a> {
    /// `name@version`, as messages and the image name it.
    pub(crate) package: &'a str,
    /// Its `Links` name (`Name::links_of` its `CrateScope`): what the record's reads name.
    pub(crate) links: Name,
    /// Its link table's bytes (native_links.rs form), in place.
    pub(crate) table: &'a [u8],
    pub(crate) script: Option<ScriptIn<'a>>,
}

/// A crate's build-script run as the image takes it.
#[derive(Clone, Copy)]
pub(crate) struct ScriptIn<'a> {
    pub(crate) name: Name,
    /// The run record's out: the outputs' id the link line names.
    pub(crate) out: ContentId,
    /// The record's payload (scripts.rs `payload_parts` form), in place.
    pub(crate) payload: &'a [u8],
}

/// Only these targets can key the image before reading the link line and SDK stubs.
#[derive(Clone, Copy)]
pub(crate) enum StubFreePlatform {
    LinuxArm64,
    LinuxX86_64,
}

impl StubFreePlatform {
    pub(crate) fn of(platform: Platform) -> Option<Self> {
        match platform {
            Platform::MacosArm64 => None,
            Platform::LinuxArm64 => Some(Self::LinuxArm64),
            Platform::LinuxX86_64 => Some(Self::LinuxX86_64),
        }
    }

    pub(crate) fn code(self) -> u8 {
        match self {
            Self::LinuxArm64 => 1,
            Self::LinuxX86_64 => 2,
        }
    }
}

enum ImageTarget {
    StubFree(StubFreePlatform),
    Darwin { sdk: blaze_apple_sdk::SdkId, tree: ContentId, stubs: ContentId },
}

/// The store key of the native image linking `crates` (content-addressed by native link inputs
/// alone, before the work): excludes the program's identity and pure-Rust crates with empty link
/// tables and no build script so binaries/tests sharing a native closure share one store record
/// and one dylib file (`v2/run/records/<key>`).
fn image_key(target: ImageTarget, producer: &ProducerId<Native>, crates: &[CrateIn<'_>]) -> Key {
    let mut h = blaze_ids::Hasher::new(KEY_FORM);
    let code = match &target {
        ImageTarget::StubFree(platform) => platform.code(),
        ImageTarget::Darwin { .. } => 0,
    };
    h.update(&[code]).update(&producer.id().0);
    let contributing = crates.iter().filter(|c| contributes_native(c)).count();
    h.update(&u64::try_from(contributing).unwrap_or(u64::MAX).to_le_bytes());
    for (idx, c) in crates.iter().enumerate() {
        if !contributes_native(c) {
            continue;
        }
        // Only the root crate's own build script has `rustc-link-arg` validated (natives.rs `link_line`).
        h.update(&[u8::from(idx == 0 && c.script.is_some())]);
        h.update(&bstd::int::Cast::<usize, u64>::widen(c.package.len()).to_le_bytes()).update(c.package.as_bytes());
        h.update(&[c.links.kind.wire_byte()]).update(&c.links.subject.0).update(&native_links::table_digest(c.table).0);
        match c.script {
            None => {
                h.update(&[0]);
            }
            Some(script) => {
                h.update(&[1, script.name.kind.wire_byte()]).update(&script.name.subject.0).update(&script.out.0);
            }
        }
    }
    match target {
        ImageTarget::StubFree(_) => {
            h.update(&[0]);
        }
        ImageTarget::Darwin { sdk, tree, stubs } => {
            // Tag 2 covered the SDK build and resolved stubs only. Keep Linux keys unchanged.
            h.update(&[3]).update(&sdk.key()).id(&tree).id(&stubs);
        }
    }
    Key(h.finish())
}

/// The store as the image reads and writes it (rule 78: one seam; the command's store, and the
/// tests' model).
pub(crate) trait ImageStore<'m> {
    /// The record at `key`, in place; `None` when there is none.
    fn get(&mut self, cx: &Cx, key: Key) -> Result<Option<&'m [u8]>, CliError>;
    /// The record whose bytes are the concatenation of `parts`, at `key`.
    fn put_parts(&mut self, cx: &Cx, key: Key, parts: &[&[u8]]) -> Result<(), CliError>;
}

/// The command's store as an [`ImageStore`].
pub(crate) struct OnStore<'s, 'm>(pub(crate) &'s mut dyn Store<'m>);

impl<'m> ImageStore<'m> for OnStore<'_, 'm> {
    fn get(&mut self, cx: &Cx, key: Key) -> Result<Option<&'m [u8]>, CliError> {
        Ok(self.0.get(cx, key)?.map(|held| held.bytes))
    }

    fn put_parts(&mut self, cx: &Cx, key: Key, parts: &[&[u8]]) -> Result<(), CliError> {
        self.0.put_parts(cx, key, parts)
    }
}

/// `text` kept in the command's frame for the error that names it.
fn held<'w>(text: &str, ask: &NativeAsk<'w>) -> &'w str {
    crate::work::held_str(text, ask.words)
}

struct PreparedCrates<'r, 's> {
    sdk: Option<blaze_apple_sdk::Sdk<'r>>,
    crates: blaze_run::guarded::GuardedVec<'s, CrateIn<'s>>,
}

/// PE imports are carried by the emitted records. They do not need a separate native
/// image or Unix SDK. A request for an actual native input is checked at export.
#[derive(Clone, Copy)]
enum NativePlan {
    Image(Platform),
    Arm64Pe,
}

/// Gathers the program's link-closure crates in link order, runs deferred C tasks for native images,
/// and reads each crate's link table into `scratch`. Shared by [`image_for`] (`run`/`test`) and
/// [`export_native_for`] (`export`).
fn prepare_crates<'task, 'r: 'task, 'm: 's, 's>(
    cx: &Cx,
    standing: &'task mut Standing<'r, 'm>,
    plan: NativePlan,
    closure: &[CrateAt],
    watch: &dyn blaze_screen::Watch,
    scratch: &'s Frame,
) -> Result<PreparedCrates<'r, 's>, NativeError<'r>> {
    let target = standing.target;
    let Some(first) = closure.first() else { return Err(NativeError::NoProgram) };
    // macOS: each library's install name is the SDK's stub's, so resolve the SDK lazily on demand
    // here (at most once per command via `Standing::resolve_sdk`, reusing the open `~/.blaze` dir
    // or resolving `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` / `~/.blaze/sysroots/aarch64-apple-darwin`
    // when cross-compiling from Linux!) instead of eagerly during `Standing` construction.
    let use_pinned_darwin = !target.is_host()
        || standing
            .place
            .darwin_sysroot_env
            .map_or(false, |v| !v.trim_end_matches('/').is_empty());
    // The returned SDK lives for the command. Only the C tasks borrow the digest cache.
    let sdk: Option<blaze_apple_sdk::Sdk<'r>> = match plan {
        NativePlan::Image(Platform::MacosArm64) => Some(standing.resolve_sdk(cx).map_err(|why| NativeError::Sdk {
            words: held(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str(), &standing.native),
        })?),
        NativePlan::Image(Platform::LinuxArm64 | Platform::LinuxX86_64) | NativePlan::Arm64Pe => None,
    };
    let target_sdk: Option<crate::native_runner_c::TargetSdk<'task>> = match sdk {
        None if matches!(plan, NativePlan::Arm64Pe) => None,
        Some(sdk) if use_pinned_darwin => Some(crate::native_runner_c::TargetSdk::PinnedDarwin(sdk, &standing.native.sdk_tree)),
        Some(sdk) => Some(crate::native_runner_c::TargetSdk::Macos(sdk, &standing.native.sdk_tree)),
        None if target.is_host() => Some(crate::native_runner_c::TargetSdk::LinuxHost(standing.linux_sysroot_resolver())),
        None => Some(crate::native_runner_c::TargetSdk::PinnedCross { env_override: standing.place.target_sysroot_env }),
    };
    // Disjoint fields: the ask and the readers are shared, the store is the one mutable borrow.
    let (ask, names, graph) = (&standing.native, standing.names, standing.graph);
    let store: &mut dyn Store<'m> = &mut *standing.store;
    let err = standing.err;
    let checkout_root = standing.place.served.root_text();
    // A crate whose script deferred C requests: run here, before the link (native_runner_c.rs),
    // on macOS (Apple SDK), Linux (host `/usr` sysroot + pinned clang shelf), and cross targets
    // (`Sysroot::Pinned` via `VerifiedPinnedSysroot`).
    let mut c_tasks = target_sdk.map(|sdk| crate::native_runner_c::CTasks::new(
        ask.home,
        ask.home_root,
        checkout_root,
        target,
        sdk,
        &ask.fs,
        standing.workers.get(),
        standing.heap,
        ask.shelf_mode,
        ask.tls,
    ));

    // The crate list, in place from the unit graph's record.
    let payload = native_image::payload_in_place(cx, store, &graph).map_err(NativeError::Store)?;
    let sections = crate::graph_payload::sections(payload).map_err(|why| NativeError::Graph { name: graph.name, why })?;
    let Some(list) = sections.crates().map_err(|why| NativeError::Graph { name: graph.name, why })? else {
        return Err(NativeError::NoWorld { name: graph.name });
    };
    let Some(root) = (0..list.len()).find(|r| list.key(*r) == first.key) else {
        return Err(NativeError::NotListed { krate: first.key });
    };
    let _program = match list.root(root).strip_prefix("/0/") {
        Some(path) if native_image::linked(&list, root) => native_image::program_name_for(path, target),
        Some(_) | None => return Err(NativeError::NotAProgram { package: held(list.name(root), ask) }),
    };

    // The crates handed in, by key, to check each crate the walk reaches against.
    let erased = blaze_own::Erased::new(scratch);
    let alloc = erased.handle();
    let mut handed = with alloc = alloc {
        let mut handed = crate::guarded::Scratch::with_capacity(closure.len());
        handed.extend_from_iter(closure.iter().map(|c| c.key.0.0));
        handed
    };
    handed.sort_unstable();

    let order = native_image::closure(&list, root, &handed, scratch);
    // Each crate's script as it ran (the deferred record, when its C was deferred), read in
    // place before any crate's C runs: a reader's `OUT_DIR` spellings are found among them
    // (native_runner_c.rs `dep_out`).
    let mut ran: crate::guarded::Scratch<'_, (usize, ScriptIn<'m>)> = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(order.len())
    };
    for r in order.iter().copied() {
        let package = list.name(r);
        if handed.binary_search(&list.key(r).0.0).is_err() {
            return Err(NativeError::NotHanded { package: held(package, ask) });
        }
        let Some(bytes) = list.script(r) else { continue };
        let Some(name) = native_image::script_name(bytes) else { return Err(NativeError::ScriptKind { package: held(package, ask) }) };
        let Some(run) = names(name) else { return Err(NativeError::NoScript { package: held(package, ask), script: name }) };
        let payload = native_image::payload_in_place(cx, store, &run).map_err(NativeError::Store)?;
        with alloc = alloc { ran.push((r, ScriptIn { name, out: run.out, payload })); }
    }
    let mut done: crate::guarded::Scratch<'_, (usize, ScriptIn<'s>)> = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(ran.len())
    };
    let deferred_total: u32 = if c_tasks.is_some() {
        let count = ran
            .iter()
            .filter(|(_, script)| {
                crate::scripts::payload_parts(script.payload)
                    .and_then(|(_, record)| blaze_build_script::outputs::OutputsRef::open(record).ok())
                    .map_or(false, |o| o.c_requests().next().is_some())
            })
            .count();
        u32::try_from(count).unwrap_or(u32::MAX)
    } else {
        0
    };
    let mut deferred_done = 0u32;
    // ran is already the script-bearing subsequence of order.
    for &(r, script) in ran.iter().rev() {
        let script = match c_tasks.as_mut() {
            None => script,
            Some(c) => {
                let package = list.name(r);
                let defers = crate::scripts::payload_parts(script.payload).and_then(|(_, record)| blaze_build_script::outputs::OutputsRef::open(record).ok()).map_or(false, |o| o.c_requests().next().is_some());
                if defers {
                    use core::fmt::Write as _;
                    let mut label = blaze_own::FixedString::<{ blaze_screen::ITEM_LABEL_BYTES }>::new();
                    let _ = write!(label, "{package} · cc/c++");
                    let items = [blaze_screen::ActiveItemRef { label: label.as_str(), elapsed_ms: 0 }];
                    let remaining = deferred_total.saturating_sub(deferred_done).saturating_sub(1);
                    let groups = [blaze_screen::ActiveGroupRef {
                        kind: blaze_screen::WorkKind::BuildScript,
                        items: &items,
                        extra: u16::try_from(remaining).unwrap_or(u16::MAX),
                    }];
                    watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
                        verb: "building",
                        progress: (deferred_total > 0).then_some((deferred_done, deferred_total)),
                        active: 1,
                        hint: None,
                        groups: &groups,
                    }));
                }
                let producers = crate::native_runner_c::Producers { scripts: &ran, done: &done, graph: sections.graph };
                let built = crate::native_runner_c::built_for(cx, c, store, &list, r, package, script, &producers, scratch);
                if defers {
                    deferred_done = deferred_done.saturating_add(1);
                }
                match built {
                    Ok((script, report)) => {
                        if let Some(report) = report {
                            watch.see(blaze_screen::Step::Says);
                            err.line(cx, format_args!("{}", crate::native_runner_c::Said { package, report: &report })).map_err(|e| NativeError::Store(CliError::Out(e)))?;
                        }
                        script
                    }
                    // A failed C step fails the program's image naming the package (rule 3, no
                    // fallback): an image without the package's archives was a stopgap of the
                    // rebuild (c37a1429e4, "not a merge candidate"), never a decided design (D174
                    // decides only that the C is compiled lazily, here), and it hid the failure
                    // (CI run 46051980331: psm, ring, corosensei) until a call into its C names.
                    Err(why) => return Err(NativeError::CTasks { package: held(package, ask), words: held(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str(), ask) }),
                }
            }
        };
        with alloc = alloc { done.push((r, script)); }
    }
    // done was filled in reverse order, skipping crates without scripts.
    let mut scripts = done.iter().rev().copied().peekable();
    let mut crates: blaze_run::guarded::GuardedVec<'s, CrateIn<'s>> = blaze_run::guarded::GuardedVec::with_capacity_in(order.len(), scratch.arena().alloc());
    for r in order.iter().copied() {
        let (package, key) = (list.name(r), list.key(r));
        let scope = blaze_drive::key::crate_scope_name(&key);
        let Some(scope_in) = names(scope) else { return Err(NativeError::NoNames { package: held(package, ask) }) };
        let table = table_of(cx, store, &scope_in, package, ask)?;
        let script = scripts.next_if(|(at, _)| *at == r).map(|(_, script)| script);
        crates.push(CrateIn { package, links: Name::links_of(scope), table, script });
    }
    {
        let root_pkg = list.name(root);
        let items = [blaze_screen::ActiveItemRef { label: root_pkg, elapsed_ms: 0 }];
        let groups = [blaze_screen::ActiveGroupRef {
            kind: blaze_screen::WorkKind::Blaze,
            items: &items,
            extra: 0,
        }];
        watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
            verb: "linking",
            progress: None,
            active: 1,
            hint: None,
            groups: &groups,
        }));
    }
    Ok(PreparedCrates { sdk, crates })
}

/// THE CONTRACT OF E3: the native image of the program whose crates are `closure`, found by its
/// key ([`image_key`]), else made now from each crate's link table and its build script's
/// record and put. A program with no C input has a real image that links the system library.
///
/// `closure[0]` is the program's crate; the rest is the set of crates it may link, in any order
/// (engine_seeds.rs `crates_of` with the program's first will do). The link order is the unit
/// graph's (native_image.rs `closure`), never the caller's, and a crate the program links that is
/// not in `closure` is refused by name ([`NativeError::NotHanded`]). Each crate's records are
/// read through `Standing::names`, the one reader of the check's records (rule 30).
pub(crate) fn image_for<'r>(
    cx: &Cx,
    standing: &mut Standing<'r, '_>,
    closure: &[CrateAt],
    watch: &dyn blaze_screen::Watch,
) -> Result<ProgramImage<'r>, NativeError<'r>> {
    image_for_mode(cx, standing, closure, watch, true)
}

/// [`image_for`] with explicit control over whether [`NativeSend`] is constructed (`need_send`):
/// when `need_send` is `false` (callers that only need `image.key`, e.g. `build_jit_program`),
/// CAS hits validate the envelope header without decompressing the dylib or running `send_of`.
/// When `need_send` is `true`, the image payload is decoded at most once and reused directly.
pub(crate) fn image_for_mode<'r>(
    cx: &Cx,
    standing: &mut Standing<'r, '_>,
    closure: &[CrateAt],
    watch: &dyn blaze_screen::Watch,
    need_send: bool,
) -> Result<ProgramImage<'r>, NativeError<'r>> {
    let cx = cx.span("native: the program's image by key");
    let scratch = Frame::with_reserve(NATIVE_FRAME, bstd::mem::Tag::Other).map_err(|_| NativeError::Frame)?;
    let Some(platform) = native_image::link_platform(standing.target).native_platform() else {
        return Err(NativeError::Platform { triple: standing.target.as_str() });
    };
    let prepared = prepare_crates(&cx, standing, NativePlan::Image(platform), closure, watch, &scratch)?;
    let ask = &standing.native;
    let store: &mut dyn Store<'_> = &mut *standing.store;
    let sdk = match prepared.sdk {
        Some(sdk) => {
            let tree = ask.sdk_tree.get_or_init(|| crate::sdk::darwin_tree_digest(sdk.folder())).as_ref().map_err(|error| NativeError::Sdk {
                words: held(blaze_own::text::format(&scratch, core::format_args!("hashing Darwin SDK {}: {error}", sdk.folder())).as_str(), ask),
            })?;
            Some((sdk, *tree))
        }
        None => None,
    };
    let (image, payload) = image_in_with_payload(&cx, &mut OnStore(store), &prepared.crates, platform, sdk, ask, need_send, need_send, &scratch)?;
    let send = match payload {
        Some(decoded) => send_of(&cx, image.key, decoded, &prepared.crates, platform, ask, &scratch)?,
        None => None,
    };
    Ok(ProgramImage { key: image.key, send })
}

/// Standalone PE can bind foreign symbols directly from emitted records. Never
/// discard a library, initializer or deferred build-script input that needs an
/// object linker. Ordinary build-script cfg and environment outputs are fine.
fn pe_native_input<'a>(krate: &ProgramCrate<'a>) -> Option<(&'static str, &'a str)> {
    // core::ffi selects the dynamic CRT with a /defaultlib directive. The PE
    // writer already binds its CRT calls and known system APIs directly.
    // Keep checking every other request, including the static CRT.
    if let Some(decl) = krate.links.decls.iter().find(|decl| {
        !decl.is_msvc_dynamic_crt() && !decl.is_windows_system_library()
    }) {
        return Some(("native library", decl.name));
    }
    if let Some(init) = krate.links.inits.first() {
        return Some(("initializer section", init.section));
    }
    let (_, outputs) = krate.outputs?;
    if outputs.c_requests().next().is_some() {
        return Some(("deferred compilation", "C/C++"));
    }
    if let Some(name) = outputs.link_libs().next() {
        return Some(("build-script library", name));
    }
    if let Some((_, path)) = outputs.link_search().next() {
        return Some(("library search path", path));
    }
    outputs.link_args().next().map(|(_, _, arg)| ("linker argument", arg))
}

/// The laid-out native image (`blaze_native::image::Image`), sorted Rust C exports, and Rust
/// `.init_array`/`__mod_init_func` initializer statics for `blaze export`, allocated in `out_bump`.
pub(crate) fn export_native_for<'r, 'm: 's, 's>(
    cx: &Cx,
    standing: &mut Standing<'r, 'm>,
    closure: &[CrateAt],
    watch: &dyn blaze_screen::Watch,
    out_frame: &'s Frame,
    out_bump: blaze_own::Bump<'s>,
) -> Result<ExportNative<'s>, NativeError<'r>> {
    let cx = cx.span("native: layout for export");
    let link = native_image::link_platform(standing.target);
    let plan = match link.native_platform() {
        Some(platform) => NativePlan::Image(platform),
        None if link == native_image::LinkPlatform::Pe32PlusArm64 => NativePlan::Arm64Pe,
        None => return Err(NativeError::Platform { triple: standing.target.as_str() }),
    };
    let prepared = prepare_crates(&cx, standing, plan, closure, watch, out_frame)?;
    let ask = &standing.native;
    let alloc = out_bump.alloc();
    let crates = &prepared.crates;
    let mut tables = Vec::with_capacity_in(crates.len(), out_frame);
    let mut outputs = Vec::with_capacity_in(crates.len(), out_frame);
    for c in crates.iter() {
        match native_links::open_table(c.table, alloc) {
            Ok(Table::Links(links)) => tables.push(links),
            Ok(Table::Refused(words)) => return Err(NativeError::TableRefused { package: held(c.package, ask), words: held(words, ask) }),
            Err(why) => return Err(NativeError::TableForm { package: held(c.package, ask), why }),
        }
        match c.script {
            None => outputs.push(None),
            Some(script) => match native_image::script_outputs(script.payload, ask.home_root) {
                Ok((opened, area)) => {
                    let area: &blaze_world::StoredFiles = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(area, out_frame));
                    outputs.push(Some((script.out, opened.with_area(area))));
                }
                Err(why) => return Err(NativeError::Script { package: held(c.package, ask), script: script.name, why }),
            },
        }
    }
    let tables = tables.into_bump_slice();
    let outputs = outputs.into_bump_slice();

    let mut linked = Vec::with_capacity_in(crates.len(), out_frame);
    for (c, (table, output)) in crates.iter().zip(tables.iter().zip(outputs.iter().copied())) {
        linked.push(ProgramCrate { package: c.package, outputs: output, links: table });
    }
    let linked: &'s [ProgramCrate<'s>] = linked.into_bump_slice();
    let NativePlan::Image(platform) = plan else {
        for krate in linked {
            if let Some((kind, name)) = pe_native_input(krate) {
                let words = bstd::mem::format_in!(out_frame, "Windows ARM64 cannot link {kind} `{name}` requested by `{}`", krate.package);
                return Err(NativeError::Link { what: "the program's PE image", words: held(words.as_str(), ask) });
            }
        }
        return Ok(ExportNative {
            image: None,
            exports: Covariant::new(CapVec::new(), alloc),
            items: Covariant::new(CapVec::new(), alloc),
            inits: Covariant::new(CapVec::new(), alloc),
        });
    };

    // Collect Rust initializer statics matching the target platform's section convention across
    // EVERY crate in the closure (even when the program links no native C objects, e.g. pure-Rust
    // `bstd` binaries on Linux that capture `(argc, argv, envp)` via `.init_array.00098`).
    let mut inits = Covariant::new(CapVec::new(), alloc);
    for table in tables.iter() {
        for init in table.inits.iter() {
            let matches_platform = match platform {
                Platform::LinuxArm64 | Platform::LinuxX86_64 => init.section == ".init_array" || init.section.starts_with(".init_array."),
                Platform::MacosArm64 => {
                    init.section == "__DATA,__mod_init_func"
                        || init.section == "__DATA_CONST,__mod_init_func"
                        || init.section.starts_with("__DATA,__mod_init_func,")
                        || init.section.starts_with("__DATA_CONST,__mod_init_func,")
                }
            };
            if matches_platform {
                with alloc = alloc { inits.push((init.item, init.priority)); }
            }
        }
    }
    sort_inits(&mut inits);

    let producer: &'s ProducerId<Native> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(ask.producer, out_frame));
    let installs = match native_links::program_libraries(linked, platform, producer, alloc) {
        Ok(asked) => stubs_read(&cx, &asked, prepared.sdk, ask, out_frame)?.installs,
        Err(error) => return Err(NativeError::Link { what: "the program's libraries", words: held(blaze_own::text::format(out_frame, core::format_args!("{error:?}")).as_str(), ask) }),
    };
    let installs: &'s [Linked<'s>] = installs.into_bump_slice();
    let image = match native_links::program_layout(linked, installs, platform, producer, blaze_hash::FixedState, out_bump) {
        Ok(image) => image,
        Err(error) => return Err(NativeError::Link { what: "the program's native image", words: held(blaze_own::text::format(out_frame, core::format_args!("{error:?}")).as_str(), ask) }),
    };
    let has_text = image.region(blaze_native::image::Region::Text).map_or(false, |r| r.len > 0);
    let has_extra_lib = image.libraries.iter().any(|l| {
        let install = l.install().as_bytes();
        install != LIB_SYSTEM && install != LIBC_LINUX && install != LIBM_LINUX
    });
    if !has_text && image.words.is_empty() && image.inits == 0 && image.tls.is_empty() && !has_extra_lib {
        return Ok(ExportNative { image: None, exports: Covariant::new(CapVec::new(), alloc), items: Covariant::new(CapVec::new(), alloc), inits });
    }
    // Collect only the Rust C exports referenced by `image.words` (matching `send_of`), sorted by
    // name for `native_merge`. Unreferenced `#[no_mangle]` items in the closure (such as Linux
    // `compiler_builtins` outline-atomic helpers like `__aarch64_cas16_acq`) are never called by
    // the native image and must not be forced as mandatory export roots.
    referenced_exports(linked, image, inits, alloc)
        .map_err(|(name, why)| NativeError::Send { words: held(blaze_own::text::format(out_frame, core::format_args!("export `{name}` symbol: {why:?}")).as_str(), ask) })
}

/// Index native words once and retain each Rust root in first-observed order.
fn referenced_exports<'s>(
    linked: &[ProgramCrate<'s>],
    image: blaze_native::image::Image<'s>,
    inits: Covariant<'s, CapVec<(blaze_id::ItemKey, Option<u32>)>>,
    alloc: blaze_own::Alloc<'s>,
) -> Result<ExportNative<'s>, (&'s str, blaze_ladder::symbols::SymbolError)> {
    let mut exports = Covariant::new(CapVec::new(), alloc);
    let mut items = Covariant::new(CapVec::new(), alloc);
    if !image.words.is_empty() {
        let strip_underscore = image.platform == Platform::MacosArm64;
        let mut needed = with alloc = alloc {
            crate::guarded::guard(blaze_hash::cap::Set::with_capacity(image.words.len()), alloc)
        };
        let mut seen = crate::guarded::guard(blaze_hash::cap::Set::new(), alloc);
        for &word in image.words.iter() {
            let name = if strip_underscore { word.strip_prefix(b"_").unwrap_or(word) } else { word };
            with alloc = alloc { needed.0.insert(name); }
        }
        for krate in linked {
            for export in krate.links.exports.iter() {
                let raw_name = export.name.as_bytes();
                if !needed.0.contains(raw_name) {
                    continue;
                }
                let checker = blaze_ladder::front2::keys::checker_of(export.item);
                let symbol = blaze_ladder::symbols::fn_symbol(checker, blaze_typeck::List::EMPTY, blaze_typeck::PTys::EMPTY, alloc)
                    .map_err(|why| (export.name, why))?;
                with alloc = alloc {
                    exports.push(blaze_export::CExport { name: raw_name, symbol });
                    if seen.0.insert(export.item) {
                        items.push(export.item);
                    }
                }
            }
        }
    }
    exports.sort_unstable_by(|a, b| a.name.cmp(b.name));
    Ok(ExportNative { image: Some(image), exports, items, inits })
}

/// One resolved host-module crate's native link inputs for [`layout_native_module_crates`].
pub(crate) struct NativeModuleCrate<'a> {
    pub(crate) package: &'a str,
    pub(crate) table: &'a [u8],
    pub(crate) outputs: Option<(ContentId, blaze_build_script::outputs::OutputsRef<'a>)>,
}

/// Lays out native C archives, system libraries, Rust C exports, and platform initializer statics
/// for a self-compiled native build-script executable or proc-macro shared library (Issue #2988,
/// Rule 30: shares `native_links::program_libraries`, `.tbd` stub reading, and
/// `native_links::program_layout` with [`export_native_for`]).
///
/// Returns `Ok(None)` immediately when no crate carries build-script outputs or a non-empty link
/// table (zero overhead for pure-Rust modules).
#[expect(clippy::too_many_arguments, reason = "explicit capability parameters for native module archive layout")]
pub(crate) fn layout_native_module_crates<'s>(
    cx: &Cx,
    platform: Platform,
    producer: ProducerId<Native>,
    crates: &[NativeModuleCrate<'s>],
    sdk: Option<Result<blaze_apple_sdk::Sdk<'_>, blaze_apple_sdk::SdkRefused<'_>>>,
    fs: Option<&bstd::fs::Fs>,
    out_frame: &'s Frame,
    out_bump: blaze_own::Bump<'s>,
) -> Result<Option<ExportNative<'s>>, std::string::String> {
    if crates.iter().all(|c| c.outputs.is_none() && c.table == EMPTY_LINK_TABLE) {
        return Ok(None);
    }
    let alloc = out_bump.alloc();
    let mut tables = Vec::with_capacity_in(crates.len(), out_frame);
    for c in crates.iter() {
        match native_links::open_table(c.table, alloc) {
            Ok(Table::Links(links)) => tables.push(links),
            Ok(Table::Refused(words)) => {
                let mut msg = std::string::String::from("native link table refused for ");
                msg.push_str(c.package);
                msg.push_str(": ");
                msg.push_str(words);
                return Err(msg);
            }
            Err(why) => {
                return Err(blaze_own::text::format(
                    out_frame,
                    core::format_args!(
                        "malformed native link table for {}: {why:?}",
                        c.package
                    ),
                )
                .as_str()
                .to_owned());
            }
        }
    }
    let tables = tables.into_bump_slice();

    let mut inits = Covariant::new(CapVec::new(), alloc);
    for table in tables.iter() {
        for init in table.inits.iter() {
            let matches_platform = match platform {
                Platform::LinuxArm64 | Platform::LinuxX86_64 => init.section == ".init_array" || init.section.starts_with(".init_array."),
                Platform::MacosArm64 => {
                    init.section == "__DATA,__mod_init_func"
                        || init.section == "__DATA_CONST,__mod_init_func"
                        || init.section.starts_with("__DATA,__mod_init_func,")
                        || init.section.starts_with("__DATA_CONST,__mod_init_func,")
                }
            };
            if matches_platform {
                with alloc = alloc { inits.push((init.item, init.priority)); }
            }
        }
    }
    sort_inits(&mut inits);

    let mut linked = Vec::with_capacity_in(crates.len(), out_frame);
    for (c, table) in crates.iter().zip(tables.iter()) {
        linked.push(ProgramCrate { package: c.package, outputs: c.outputs, links: table });
    }
    let linked: &'s [ProgramCrate<'s>] = linked.into_bump_slice();
    let producer_ref: &'s ProducerId<Native> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(producer, out_frame));
    let asked = native_links::program_libraries(linked, platform, producer_ref, alloc)
        .map_err(|error| {
            blaze_own::text::format(out_frame, core::format_args!("resolving native module libraries: {error:?}"))
                .as_str()
                .to_owned()
        })?;
    let mut installs = Vec::with_capacity_in(asked.len(), out_frame);
    for one in asked.iter() {
        let Source::Stub(at) = one.source else { continue };
        let sdk = match sdk {
            Some(Ok(sdk)) => sdk,
            Some(Err(why)) => {
                return Err(blaze_own::text::format(
                    out_frame,
                    core::format_args!(
                        "macOS SDK required to link native module library for {}: {why}",
                        one.package
                    ),
                )
                .as_str()
                .to_owned());
            }
            None => {
                let mut msg = std::string::String::from("macOS SDK unavailable to link native module library for ");
                msg.push_str(one.package);
                return Err(msg);
            }
        };
        let Some(fs) = fs else {
            let mut msg = std::string::String::from("missing filesystem capability to read SDK stub for ");
            msg.push_str(one.package);
            return Err(msg);
        };
        let folder = bstd::path::Path::new(at.folder()).map_err(|e| e.to_string())?;
        let file_name = blaze_own::text::format(out_frame, core::format_args!("{}", at.file()));
        let file = bstd::path::Path::new(file_name.as_str()).map_err(|e| e.to_string())?;
        let dir = fs.home(cx, sdk.folder(), &folder).map_err(|e| {
            blaze_own::text::format(out_frame, core::format_args!("opening SDK stub dir for {}: {e}", one.package))
                .as_str()
                .to_owned()
        })?;
        let mut bytes = bstd::mem::Bytes::new_in(out_frame, "an SDK library stub for native module");
        dir.read_all(cx, &file, &mut bytes).map_err(|e| {
            blaze_own::text::format(
                out_frame,
                core::format_args!(
                    "reading SDK stub {}/{at} for {}: {e}",
                    sdk.folder().trim_end_matches('/'),
                    one.package
                ),
            )
            .as_str()
            .to_owned()
        })?;
        let bytes: &'s bstd::mem::Bytes<'s> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(bytes, out_frame));
        let linked_stub = at.linked(bytes.as_slice()).map_err(|why| {
            blaze_own::text::format(out_frame, core::format_args!("parsing SDK stub for {}: {why}", one.package))
                .as_str()
                .to_owned()
        })?;
        installs.push(linked_stub);
    }
    let installs: &'s [Linked<'s>] = installs.into_bump_slice();
    let image = native_links::program_layout(linked, installs, platform, producer_ref, blaze_hash::FixedState, out_bump)
        .map_err(|error| {
            blaze_own::text::format(out_frame, core::format_args!("laying out native module C archives: {error:?}"))
                .as_str()
                .to_owned()
        })?;
    let has_text = image.region(blaze_native::image::Region::Text).map_or(false, |r| r.len > 0);
    let has_extra_lib = image.libraries.iter().any(|l| {
        let install = l.install().as_bytes();
        install != LIB_SYSTEM && install != LIBC_LINUX && install != LIBM_LINUX
    });
    if !has_text && image.words.is_empty() && image.inits == 0 && image.tls.is_empty() && !has_extra_lib {
        if inits.is_empty() {
            return Ok(None);
        }
        return Ok(Some(ExportNative {
            image: None,
            exports: Covariant::new(CapVec::new(), alloc),
            items: Covariant::new(CapVec::new(), alloc),
            inits,
        }));
    }
    referenced_exports(linked, image, inits, alloc)
        .map(Some)
        .map_err(|(name, why)| blaze_own::text::format(out_frame, core::format_args!("resolving native export symbol {name}: {why:?}")).as_str().to_owned())
}

/// The link table of the crate whose `CrateScope` record `scope` names: that record's `links`
/// section, in place.
fn table_of<'m, 'w>(cx: &Cx, store: &mut dyn Store<'m>, scope: &Input, package: &str, ask: &NativeAsk<'w>) -> Result<&'m [u8], NativeError<'w>> {
    let payload = native_image::payload_in_place(cx, store, scope).map_err(NativeError::Store)?;
    // A crate refused before its names were resolved files no sections.
    if payload.is_empty() {
        return Err(NativeError::NoTable { package: held(package, ask), why: "it holds no sections (its names were not resolved)" });
    }
    match crate::names::sections::sections(payload) {
        Ok(sections) => Ok(sections.links),
        Err(_) => Err(NativeError::NoTable { package: held(package, ask), why: "its payload does not open as a `CrateScope` payload (names/sections.rs `sections`)" }),
    }
}

/// The native image linking `crates` (link order, the program's crate first): found at
/// [`image_key`] in `store`, else made in `scratch` and put there. Content-addressed by native
/// link inputs only (never the program name), so binaries and tests sharing a native closure
/// share one record and one dylib file. `sdk`: the macOS SDK and its tree digest
/// (`None` on Linux).
#[cfg(test)]
pub(crate) fn image_in<'w>(
    cx: &Cx,
    store: &mut dyn ImageStore<'_>,
    crates: &[CrateIn<'_>],
    platform: Platform,
    sdk: Option<(blaze_apple_sdk::Sdk<'_>, ContentId)>,
    ask: &NativeAsk<'w>,
    scratch: &Frame,
) -> Result<Image, NativeError<'w>> {
    image_in_with_payload(cx, store, crates, platform, sdk, ask, false, true, scratch).map(|(image, _)| image)
}

#[expect(clippy::too_many_arguments, reason = "each is one input of the image or of its key, named at the call")]
fn image_in_with_payload<'s, 'w>(
    cx: &Cx,
    store: &mut dyn ImageStore<'_>,
    crates: &[CrateIn<'_>],
    platform: Platform,
    sdk: Option<(blaze_apple_sdk::Sdk<'_>, ContentId)>,
    ask: &NativeAsk<'w>,
    need_payload: bool,
    validate_payload: bool,
    scratch: &'s Frame,
) -> Result<(Image, Option<&'s [u8]>), NativeError<'w>> {
    let cx = cx.span("native: find or make the image");
    if crates.is_empty() {
        return Err(NativeError::NoProgram);
    }
    enum Lookup<'a> {
        Miss(Key),
        Pending((blaze_apple_sdk::Sdk<'a>, ContentId)),
    }
    let lookup = match StubFreePlatform::of(platform) {
        Some(target) => {
            let key = image_key(ImageTarget::StubFree(target), &ask.producer, crates);
            if let Some(hit) = cached_image(&cx, store, key, need_payload, validate_payload, scratch)? {
                return Ok(hit);
            }
            Lookup::Miss(key)
        }
        None => Lookup::Pending(sdk.ok_or_else(|| NativeError::Sdk { words: "none was handed to the image (engine_native.rs `image_in`)" })?),
    };
    let sdk = match &lookup {
        Lookup::Miss(_) => None,
        Lookup::Pending((sdk, _)) => Some(*sdk),
    };
    // Darwin needs the link line even for a hit. Reuse these same inputs on a miss.
    let erased = blaze_own::Erased::new(scratch);
    let alloc = erased.handle();
    let (mut tables, mut outputs) = with alloc = alloc {
        (crate::guarded::Scratch::with_capacity(crates.len()), crate::guarded::Scratch::with_capacity(crates.len()))
    };
    for c in crates.iter() {
        match native_links::open_table(c.table, alloc) {
            Ok(Table::Links(links)) => with alloc = alloc { tables.push(links); },
            Ok(Table::Refused(words)) => return Err(NativeError::TableRefused { package: held(c.package, ask), words: held(words, ask) }),
            Err(why) => return Err(NativeError::TableForm { package: held(c.package, ask), why }),
        }
        match c.script {
            None => with alloc = alloc { outputs.push(None); },
            Some(script) => match native_image::script_outputs(script.payload, ask.home_root) {
                Ok((opened, area)) => {
                    // Held in the scratch frame for as long as the link reads the outputs.
                    let area: &blaze_world::StoredFiles = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(area, scratch));
                    with alloc = alloc { outputs.push(Some((script.out, opened.with_area(area)))); }
                }
                Err(why) => return Err(NativeError::Script { package: held(c.package, ask), script: script.name, why }),
            },
        }
    }
    let linked = with alloc = alloc {
        let mut linked = crate::guarded::Scratch::with_capacity(crates.len());
        for ((c, &output), links) in crates.iter().zip(outputs.iter()).zip(tables.iter()) {
            linked.push(ProgramCrate { package: c.package, outputs: output, links });
        }
        linked
    };
    let resolved = match native_links::program_libraries(&linked, platform, &ask.producer, alloc) {
        Ok(asked) => stubs_read(&cx, &asked, sdk, ask, scratch)?,
        Err(error) => return Err(NativeError::Link { what: "the program's libraries", words: held(blaze_own::text::format(scratch, core::format_args!("{error:?}")).as_str(), ask) }),
    };
    let key = match lookup {
        Lookup::Miss(key) => key,
        Lookup::Pending((sdk, tree)) => {
            let target = ImageTarget::Darwin { sdk: sdk.identity(), tree, stubs: resolved.digest };
            let key = image_key(target, &ask.producer, crates);
            if let Some(hit) = cached_image(&cx, store, key, need_payload, validate_payload, scratch)? {
                return Ok(hit);
            }
            key
        }
    };
    let record_name = Name::new(Kind::Native, key.0);
    let installs = resolved.installs;
    let out = match native_links::program_key(&linked, &installs, platform, &ask.producer, alloc) {
        Ok(out) => out,
        Err(error) => return Err(NativeError::Link { what: "the program's native key", words: held(blaze_own::text::format(scratch, core::format_args!("{error:?}")).as_str(), ask) }),
    };
    let mut image = Covariant::new(CapVec::new(), alloc);
    if let Err(error) = native_links::program_image(&linked, &installs, platform, &ask.producer, blaze_hash::FixedState, &mut image, erased.bump()) {
        return Err(NativeError::Link { what: "the program's native image", words: held(blaze_own::text::format(scratch, core::format_args!("{error:?}")).as_str(), ask) });
    }
    // What it read, in link order: each native-contributing crate's table (by its digest) and
    // its script's run. Pure-Rust crates with empty link tables and no build script are omitted
    // so two programs sharing a native closure write identical record bytes under one key
    // (rule 21, rule 25).
    let reads = with alloc = alloc {
        let mut reads = crate::guarded::Scratch::with_capacity(crates.len() * 2);
        for c in crates.iter().filter(|c| contributes_native(c)) {
            reads.push((c.links, native_links::table_digest(c.table)));
            if let Some(script) = c.script {
                reads.push((script.name, script.out));
            }
        }
        reads
    };
    let encoded = crate::store::record_codec::encode_selective_in(image.as_slice(), NATIVE_IMAGE_MAX_BYTES, scratch)
        .map_err(|why| NativeError::Link { what: "compressing the program's native image", words: held(blaze_own::text::format(scratch, core::format_args!("{why}")).as_str(), ask) })?;
    let stored_payload = encoded.as_slice();
    let head = blaze_drive::record::write_plain_head(record_name, key.0, out, &reads, stored_payload.len(), alloc);
    let head = head.try_as_slice().map_err(|error| NativeError::Store(CliError::RecordEncode(error)))?;
    store.put_parts(&cx, key, &[head, stored_payload]).map_err(NativeError::Store)?;
    let payload: Option<&'s [u8]> = need_payload.then(|| &*scratch.alloc_slice_copy(image.as_slice()));
    Ok((Image { key, made: true, bytes: image.len() }, payload))
}

fn cached_image<'s, 'w>(
    cx: &Cx,
    store: &mut dyn ImageStore<'_>,
    key: Key,
    need_payload: bool,
    validate_payload: bool,
    scratch: &'s Frame,
) -> Result<Option<(Image, Option<&'s [u8]>)>, NativeError<'w>> {
    let record_name = Name::new(Kind::Native, key.0);
    if let Some(bytes) = store.get(cx, key).map_err(NativeError::Store)? {
        let view = match blaze_drive::record::open(bytes) {
            Ok(Stored::Whole(view)) => view,
            Ok(Stored::Shape(_)) => return Err(NativeError::Damaged { key, why: "a shape record, which holds no image" }),
            Err(_) => return Err(NativeError::Damaged { key, why: "bytes that are no drive record" }),
        };
        if view.name != record_name || view.source != key.0 {
            return Err(NativeError::Damaged { key, why: "the record of another native image or of other inputs" });
        }
        if view.payload.is_empty() {
            return Err(NativeError::Damaged { key, why: "an empty image (a program with no C input still has one)" });
        }
        if need_payload || validate_payload {
            let decoded = decode_image_payload(key, view.payload, scratch)?;
            let len = decoded.as_slice().len();
            if len == 0 {
                return Err(NativeError::Damaged { key, why: "an empty image (a program with no C input still has one)" });
            }
            let payload: Option<&'s [u8]> = if need_payload {
                Some(match decoded {
                    crate::store::record_codec::Decoded::Owned(buf) => &*buf.into_bump_slice(),
                    crate::store::record_codec::Decoded::Borrowed(raw) => &*scratch.alloc_slice_copy(raw),
                })
            } else {
                None
            };
            return Ok(Some((Image { key, made: false, bytes: len }, payload)));
        }
        let len = check_image_payload_header(key, view.payload)?;
        return Ok(Some((Image { key, made: false, bytes: len }, None)));
    }
    Ok(None)
}

/// Install names in link order and the canonical digest of the exact bytes they borrow.
struct ResolvedStubs<'s> {
    installs: Vec<Linked<'s>, &'s Frame>,
    digest: ContentId,
}

/// Each library `asked` names by an SDK stub (macOS), linked as its stub states: the stub read
/// through `ask.fs` under the SDK's folder into `scratch` and parsed by blaze-native tbd.rs.
/// Linux asks for none. A stub missing or unread is refused by name ([`NativeError::Stub`]).
fn stubs_read<'s, 'w>(cx: &Cx, asked: &[Asked<'s>], sdk: Option<blaze_apple_sdk::Sdk<'_>>, ask: &NativeAsk<'w>, scratch: &'s Frame) -> Result<ResolvedStubs<'s>, NativeError<'w>> {
    let erased = blaze_own::Erased::new(scratch);
    let mut entries = with alloc = erased.handle() { crate::guarded::Scratch::with_capacity(asked.len()) };
    let mut installs = Vec::with_capacity_in(asked.len(), scratch);
    for one in asked {
        let Source::Stub(at) = one.source else { continue };
        let Some(sdk) = sdk else { return Err(NativeError::Sdk { words: "none was handed to the image (engine_native.rs `stubs_read`)" }) };
        let library = at.library();
        let refused = |why: StubWhy<'w>| {
            let named = match library.kind {
                LibraryKind::Dylib => blaze_own::text::format(scratch, core::format_args!("`-l{}`", library.name)),
                LibraryKind::Framework => blaze_own::text::format(scratch, core::format_args!("`-framework {}`", library.name)),
            };
            let path = blaze_own::text::format(scratch, core::format_args!("{}/{at}", sdk.folder().trim_end_matches('/')));
            NativeError::Stub { package: held(one.package, ask), library: held(named.as_str(), ask), path: held(path.as_str(), ask), why }
        };
        let unread = |words: &str| refused(StubWhy::Unread { words: held(words, ask) });
        let folder = bstd::path::Path::new(at.folder()).map_err(|e| unread(blaze_own::text::format(scratch, core::format_args!("{e}")).as_str()))?;
        let file_name = blaze_own::text::format(scratch, core::format_args!("{}", at.file()));
        let file = bstd::path::Path::new(file_name.as_str()).map_err(|e| unread(blaze_own::text::format(scratch, core::format_args!("{e}")).as_str()))?;
        let dir = ask.fs.home(cx, sdk.folder(), &folder).map_err(|e| unread(blaze_own::text::format(scratch, core::format_args!("{e}")).as_str()))?;
        let mut bytes = bstd::mem::Bytes::new_in(scratch, "an SDK library stub");
        match dir.read_all(cx, &file, &mut bytes) {
            Ok(_) => {}
            Err(error) if error.kind == bstd::fs::FsKind::NotFound => return Err(refused(StubWhy::Missing)),
            Err(error) => return Err(unread(blaze_own::text::format(scratch, core::format_args!("{error}")).as_str())),
        }
        // Held in the scratch frame for as long as the link reads the install name.
        let bytes: &'s bstd::mem::Bytes<'s> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(bytes, scratch));
        installs.push(at.linked(bytes.as_slice()).map_err(|why| refused(StubWhy::Form(why)))?);
        let mut entry = blaze_ids::Hasher::new("blaze-cli Darwin SDK relative stub and content 1");
        entry.part(at.folder().as_bytes()).part(file_name.as_str().as_bytes()).part(bytes.as_slice());
        with alloc = erased.handle() { entries.push(entry.finish()); }
    }
    // program_libraries deduplicates by kind and name. Sort only the fixed-width hashes,
    // preserving the link order of the borrowed install names.
    entries.sort_unstable();
    let mut set = blaze_ids::Hasher::new("blaze-cli Darwin SDK resolved stub set 1");
    for entry in entries.iter() {
        set.id(entry);
    }
    Ok(ResolvedStubs { installs, digest: set.finish() })
}

#[cfg(test)]
mod tests {
    //! The image by key over a model store: the tables are written in native_links.rs's form by
    //! hand (its doc: magic, form, state, counts, then each decl), the script runs are real
    //! outputs records (blaze-build-script `Outputs::read` of a script's printed lines).
    //! Sources: Reference, items.extern.attributes.link (`#[link(name = "z")]` names a native
    //! library the program links); Cargo book, build-scripts `cargo::rustc-link-lib=LIB` ("the
    //! library is passed to the linker").

    use blaze_build_script::instr::OutputLimits;
    use blaze_build_script::outputs::Outputs;
    use blaze_ids::producer::Producers;
    use bstd::io::{Io, Limits, SimWorld};

    use super::{
        CliError, ContentId, CrateIn, Cx, ElfNativeRead, Frame, Image, ImageStore, ImageTarget,
        Key, Kind, NATIVE_IMAGE_MAX_BYTES, Name, Native, NativeAsk, NativeError, Platform,
        ProducerId, ScriptIn, Stored, StubFreePlatform, StubWhy, Table, decode_image_payload,
        elf_holds_native, image_in, image_key, macho_exports_pure_symbol, native_links,
    };

    /// The store of one home: records by key, each put once (equal bytes again are the same
    /// record, other bytes under one key are a test failure: rule 21).
    #[derive(Default)]
    struct Model {
        held: std::vec::Vec<(Key, &'static [u8])>,
        gets: u32,
        puts: u32,
    }

    impl ImageStore<'static> for Model {
        fn get(&mut self, _cx: &Cx, key: Key) -> Result<Option<&'static [u8]>, CliError> {
            self.gets += 1;
            Ok(self.held.iter().find(|(at, _)| *at == key).map(|(_, bytes)| *bytes))
        }

        fn put_parts(&mut self, _cx: &Cx, key: Key, parts: &[&[u8]]) -> Result<(), CliError> {
            self.puts += 1;
            let bytes: &'static [u8] = std::boxed::Box::leak(parts.concat().into_boxed_slice());
            match self.held.iter().find(|(at, _)| *at == key) {
                Some((_, old)) => assert_eq!(*old, bytes, "two records under one key (rule 21)"),
                None => self.held.push((key, bytes)),
            }
            Ok(())
        }
    }

    impl Model {
        /// The raw stored payload bytes inside the `Whole` record at `key` (may be `BZR1`-compressed).
        fn raw_payload(&self, key: Key) -> &'static [u8] {
            let (_, bytes) = self.held.iter().find(|(at, _)| *at == key).unwrap_or_else(|| panic!("no record at {key:?}"));
            match blaze_drive::record::open(bytes) {
                Ok(Stored::Whole(view)) => view.payload,
                Ok(Stored::Shape(_)) => panic!("expected a whole record at {key:?}, got a shape"),
                Err(error) => panic!("cannot open the record at {key:?}: {error:?}"),
            }
        }

        /// The decoded image bytes (transparently unwrapping `BZR1` when compressed).
        fn image(&self, key: Key) -> &'static [u8] {
            let raw = self.raw_payload(key);
            let alloc = blaze_own::testing::heap().alloc();
            match crate::store::record_codec::decode_if_envelope_in(raw, NATIVE_IMAGE_MAX_BYTES, alloc)
                .unwrap_or_else(|why| panic!("the record at {key:?} failed BZR1 decode: {why}"))
            {
                crate::store::record_codec::Decoded::Borrowed(bytes) => bytes,
                crate::store::record_codec::Decoded::Owned(bytes) => leak(bytes.as_slice().to_vec()),
            }
        }
    }

    /// A table of native_links.rs's form with one dylib decl a name, no foreign name, no export.
    fn table(decls: &[&str]) -> std::vec::Vec<u8> {
        let mut t = std::vec::Vec::new();
        t.extend_from_slice(&native_links::TABLE_MAGIC);
        t.extend_from_slice(&native_links::TABLE_FORM.to_le_bytes());
        t.extend_from_slice(&[0, 0]);
        for n in [decls.len(), 0, 0, 0] {
            t.extend_from_slice(&u32::try_from(n).expect("a small count").to_le_bytes());
        }
        for name in decls {
            t.extend_from_slice(&u32::try_from(name.len()).expect("a short name").to_le_bytes());
            t.extend_from_slice(name.as_bytes());
            // Dylib, no modifiers, on the outline's item 0.
            t.extend_from_slice(&[0, 0]);
            t.extend_from_slice(&0u32.to_le_bytes());
        }
        t
    }

    /// A `Script` payload (scripts.rs `payload_parts`: the run's kind, then its outputs record)
    /// of a script that printed `printed`.
    fn script_payload(printed: &[u8]) -> std::vec::Vec<u8> {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the outputs' frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let outputs = Outputs::read(printed, "/out", OutputLimits::DEFAULT, alloc).expect("the script's lines read");
        let mut record = blaze_build_script::guarded::GuardedVec::new_in(alloc);
        outputs.encode_into(&mut record);
        let mut payload = std::vec![crate::scripts::RanAs::Native.wire_byte()];
        payload.extend_from_slice(&record);
        payload
    }

    fn links(n: u8) -> Name {
        Name::links_of(Name::new(Kind::CrateScope, ContentId([n; 32])))
    }

    fn script(n: u8, payload: &'static [u8]) -> ScriptIn<'static> {
        ScriptIn { name: Name::new(Kind::Script, ContentId([n; 32])), out: ContentId::of("engine_native tests script out", payload), payload }
    }

    fn leak(bytes: std::vec::Vec<u8>) -> &'static [u8] {
        std::boxed::Box::leak(bytes.into_boxed_slice())
    }

    struct Fixture {
        io: Io,
        words: Frame,
        scratch: Frame,
        producer: ProducerId<Native>,
        platform: Platform,
        sdk: blaze_apple_sdk::Sdk<'static>,
    }

    /// A text stub of the SDK's form (tbd v4, as the macOS 27.2 SDK's), naming `install`.
    fn stub(install: &str) -> std::string::String {
        std::format!("--- !tapi-tbd\ntbd-version:     4\ntargets:         [ x86_64-macos, arm64e-macos ]\ninstall-name:    '{install}'\nexports:\n  - targets: [ x86_64-macos, arm64e-macos ]\n    symbols: [ _f ]\n...\n")
    }

    /// The fake SDK at `/sdk`: `libc.tbd` (libSystem's), `libz.tbd`, Foundation under
    /// `Versions/C` and IOKit under `Versions/A`; no `Kernel` stub (a header-only framework).
    const SDK_STUBS: &[(&str, &str)] = &[
        ("sdk/usr/lib/libc.tbd", "/usr/lib/libSystem.B.dylib"),
        ("sdk/usr/lib/libz.tbd", "/usr/lib/libz.1.dylib"),
        ("sdk/System/Library/Frameworks/Foundation.framework/Foundation.tbd", "/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation"),
        ("sdk/System/Library/Frameworks/IOKit.framework/IOKit.tbd", "/System/Library/Frameworks/IOKit.framework/Versions/A/IOKit"),
    ];

    /// `text` written at `path` beneath the sim's root, each folder made as a folder.
    fn put(io: &Io, path: &str, text: &str) {
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").root();
        for (at, _) in path.match_indices('/') {
            let folder = bstd::path::Path::new(&path[..at]).expect("a path");
            if root.stat(&cx, &folder).expect("stat").is_none() {
                root.make_dir(&cx, &folder, bstd::fs::Durable::No).expect("a folder");
            }
        }
        root.publish(&cx, &bstd::path::Path::new(path).expect("a path"), bstd::fs::Content::bytes(text.as_bytes()), bstd::fs::Durable::No).expect("write");
    }

    /// The SDK at `folder` whose settings name a version and whose build file names `build`, as
    /// the edge resolves one.
    fn sdk_at(folder: &'static str, settings: &'static str, build: &'static str) -> blaze_apple_sdk::Sdk<'static> {
        blaze_apple_sdk::resolve(
            Some(folder),
            || -> Result<&'static str, blaze_apple_sdk::XcrunFailed<'static>> { panic!("SDKROOT is set") },
            |_| -> Result<&'static str, blaze_apple_sdk::Unread<'static>> { Ok(settings) },
            |_| -> Result<&'static str, blaze_apple_sdk::Unread<'static>> { Ok(build) },
        )
        .expect("an SDK")
    }

    const BUILD_26B118: &str = "<key>ProductBuildVersion</key><string>26B118</string>";

    fn fixture(producer: &[u8]) -> Fixture {
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        for (path, install) in SDK_STUBS {
            put(&io, path, &stub(install));
        }
        Fixture {
            io,
            words: Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the words' frame"),
            scratch: Frame::with_reserve(256 << 20, bstd::mem::Tag::Other).expect("the image's frame"),
            producer: Producers::for_tests(producer).get::<Native>(),
            // The fixture constructs a simulated Apple SDK at `/sdk` (`SDK_STUBS`) and exercises
            // Mach-O image writing purely over simulated IO, so pin the target platform rather than
            // reading the host OS (otherwise Linux CI fails with `Write(NotMac)`).
            platform: Platform::MacosArm64,
            sdk: sdk_at("/sdk", r#"{"Version":"27.2"}"#, BUILD_26B118),
        }
    }

    fn try_image<'f>(f: &'f Fixture, store: &mut Model, crates: &[CrateIn<'_>]) -> Result<Image, NativeError<'f>> {
        let cx = f.io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let ask = NativeAsk {
            sdk_tree: std::sync::OnceLock::new(),
            producer: f.producer,
            home: None,
            home_root: None,
            words: &f.words,
            fs: f.io.need_fs().expect("files"),
            shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
            tls: blaze_proc_macro::clang_shelf::TlsCertPlaces::default(),
        };
        image_in(&cx, store, crates, f.platform, Some((f.sdk, ContentId([1; 32]))), &ask, &f.scratch)
    }

    fn image(f: &Fixture, store: &mut Model, crates: &[CrateIn<'_>]) -> Image {
        match try_image(f, store, crates) {
            Ok(image) => image,
            Err(e) => panic!("the image: {e}"),
        }
    }

    fn contains(bytes: &[u8], needle: &[u8]) -> bool {
        bytes.windows(needle.len()).any(|window| window == needle)
    }

    /// The hand-written tables are native_links.rs's form: they open to the decls written.
    #[test]
    fn the_fixture_tables_open() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        let bytes = table(&["z"]);
        match native_links::open_table(&bytes, erased.handle()) {
            Ok(Table::Links(links)) => assert_eq!(links.decls.iter().map(|d| d.name).collect::<std::vec::Vec<_>>(), ["z"]),
            Ok(Table::Refused(why)) => panic!("the fixture's links were refused: {why}"),
            Err(error) => panic!("cannot open the fixture's table: {error:?}"),
        }
    }

    #[test]
    fn pe_satisfies_only_the_dynamic_crt_directive_and_plain_system_libraries() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        const CRT: &str = "/defaultlib:msvcrt";
        for (names, verbatim, refused) in [
            (&[CRT][..], true, None),
            (&[CRT][..], false, Some(CRT)),
            (&["/defaultlib:libcmt"][..], true, Some("/defaultlib:libcmt")),
            (&[CRT, "z"][..], true, Some("z")),
            (&["KERNEL32", "User32", "synchronization"][..], false, None),
            (&["user32", "z"][..], false, Some("z")),
            (&["kernel32"][..], true, Some("kernel32")),
            (&["../user32"][..], false, Some("../user32")),
            (&["user32.lib"][..], false, Some("user32.lib")),
        ] {
            let bytes = table(names);
            let Table::Links(mut links) = native_links::open_table(&bytes, erased.handle()).unwrap() else { panic!("link table") };
            links.decls[0].modifiers.verbatim = verbatim;
            let krate = ProgramCrate { package: "core", outputs: None, links: &links };
            assert_eq!(pe_native_input(&krate), refused.map(|name| ("native library", name)));
        }
    }

    #[test]
    fn pe_accepts_rust_inputs_and_refuses_native_dependencies() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("a frame");
        let erased = blaze_own::Erased::new(&frame);
        let empty = table(&[]);
        let declared = table(&["z"]);
        let Table::Links(rust) = native_links::open_table(&empty, erased.handle()).unwrap() else { panic!("empty link table") };
        let Table::Links(native) = native_links::open_table(&declared, erased.handle()).unwrap() else { panic!("native link table") };
        let package = "app";
        assert_eq!(pe_native_input(&ProgramCrate { package, outputs: None, links: &rust }), None);
        assert_eq!(pe_native_input(&ProgramCrate { package, outputs: None, links: &native }), Some(("native library", "z")));
        for (line, expected) in [
            ("cargo::rustc-cfg=has_feature\n", None),
            ("cargo::rustc-link-lib=static=z\n", Some(("build-script library", "static=z"))),
            ("cargo::rustc-link-lib=user32\n", Some(("build-script library", "user32"))),
            ("cargo::rustc-link-search=native=/out\n", Some(("library search path", "/out"))),
            ("cargo::rustc-link-arg=x.obj\n", Some(("linker argument", "x.obj"))),
        ] {
            let payload = script_payload(line.as_bytes());
            let (opened, _) = native_image::script_outputs(&payload, None).expect("script outputs");
            let outputs = Some((ContentId([0; 32]), opened));
            assert_eq!(pe_native_input(&ProgramCrate { package, outputs, links: &rust }), expected);
        }
    }

    /// A program with no C input (one crate, an empty table, no script) gets a real image that
    /// links the system library alone, made once; a second call is a HIT: no put, the same key.
    /// CONTROL: the same program with a `#[link(name = "z")]` table is another key, made, so the
    /// hit is the key's and not a key that ignores the table.
    ///
    /// Prints `engine_native: no C input: made 1 then 0, <n> bytes`.
    #[test]
    fn no_c_input_is_a_system_image_and_a_repeat_is_a_hit() {
        let f = fixture(b"engine_native no C input");
        let empty = leak(table(&[]));
        let crates = [CrateIn { package: "app", links: links(1), table: empty, script: None }];
        let mut store = Model::default();
        let first = image(&f, &mut store, &crates);
        assert!(first.made && store.puts == 1, "the first start makes the image: {first:?}");
        assert!(first.bytes > 0, "no empty case: the image is written");
        assert!(!contains(store.image(first.key), b"libz"), "a program with no C input links no libz");
        let again = image(&f, &mut store, &crates);
        assert_eq!((again.key, again.made, store.puts), (first.key, false, 1), "the repeat is a hit: 0 made");
        let with_z = [CrateIn { package: "app", links: links(1), table: leak(table(&["z"])), script: None }];
        let moved = image(&f, &mut store, &with_z);
        assert!(moved.made && moved.key != first.key, "control: a table that moved is another key, made");
        std::println!("engine_native: no C input: made 1 then 0, {} bytes", first.bytes);
    }

    /// A crate of the program with a `#[link(name = "z")]` block: its library is on the image's
    /// link line (the image names `libz`), and the record's reads list that crate's `Links`.
    /// CONTROL: the program without that crate names no `libz` (previous test).
    ///
    /// Prints `engine_native: #[link(name = "z")] in a dependency: the image names libz`.
    #[test]
    fn a_link_block_is_in_the_image() {
        let f = fixture(b"engine_native link block");
        let (app, zl) = (leak(table(&[])), leak(table(&["z"])));
        let crates = [CrateIn { package: "app", links: links(1), table: app, script: None }, CrateIn { package: "zl", links: links(2), table: zl, script: None }];
        let mut store = Model::default();
        let made = image(&f, &mut store, &crates);
        assert!(contains(store.image(made.key), b"libz"), "the image does not name libz");
        let (_, bytes) = store.held.iter().find(|(at, _)| *at == made.key).expect("the record");
        let Ok(Stored::Whole(view)) = blaze_drive::record::open(bytes) else { panic!("no whole record") };
        let reads: std::vec::Vec<(Name, ContentId)> = view.reads().collect();
        assert!(reads.contains(&(links(2), native_links::table_digest(zl))), "the record's reads do not list `zl`'s table: {reads:?}");
        std::println!("engine_native: #[link(name = \"z\")] in a dependency: the image names libz");
    }

    /// A build script that prints `cargo::rustc-link-lib=z`: its run's library is in the image.
    /// CONTROL: the same crate whose script prints only a cfg names no `libz`, under another key
    /// (the run's out is in the key).
    ///
    /// Prints `engine_native: a build script's link line: the image names libz; a cfg-only script does not`.
    #[test]
    fn a_build_scripts_link_line_is_in_the_image() {
        let f = fixture(b"engine_native script link");
        let empty = leak(table(&[]));
        let linking = leak(script_payload(b"cargo::rustc-link-lib=z\n"));
        let cfg_only = leak(script_payload(b"cargo::rustc-cfg=has_z\n"));
        let program = |run: ScriptIn<'static>| [CrateIn { package: "app", links: links(1), table: empty, script: None }, CrateIn { package: "zsys", links: links(2), table: empty, script: Some(run) }];
        let mut store = Model::default();
        let linked = image(&f, &mut store, &program(script(3, linking)));
        assert!(contains(store.image(linked.key), b"libz"), "the script's link line is not in the image");
        let plain = image(&f, &mut store, &program(script(3, cfg_only)));
        assert!(plain.made && plain.key != linked.key, "control: another run is another key");
        assert!(!contains(store.image(plain.key), b"libz"), "control: a cfg-only script links no libz");
        std::println!("engine_native: a build script's link line: the image names libz; a cfg-only script does not");
    }

    /// RESTORE EQUALS FRESH (rule 26): the image made in two homes of the same inputs is the same
    /// key and the same bytes, and the record a hit finds is the one made fresh. CONTROL: another
    /// producer is another key (the producer is in the key, D105).
    ///
    /// Prints `engine_native: two homes, one key, equal bytes (<n>)`.
    #[test]
    fn restore_equals_fresh() {
        let f = fixture(b"engine_native restore");
        let (app, zl) = (leak(table(&[])), leak(table(&["z"])));
        let run = script(3, leak(script_payload(b"cargo::rustc-link-lib=z\n")));
        let crates = [CrateIn { package: "app", links: links(1), table: app, script: None }, CrateIn { package: "zl", links: links(2), table: zl, script: Some(run) }];
        let (mut one, mut two) = (Model::default(), Model::default());
        let (a, b) = (image(&f, &mut one, &crates), image(&f, &mut two, &crates));
        assert_eq!(a.key, b.key, "two homes, two keys");
        assert_eq!(one.held[0].1, two.held[0].1, "two homes, two records");
        let hit = image(&f, &mut two, &crates);
        assert!(!hit.made && hit.key == a.key && two.image(hit.key) == one.image(a.key), "the hit's image is not the fresh one");
        let other = fixture(b"engine_native restore: another producer");
        assert_ne!(image(&other, &mut one, &crates).key, a.key, "control: the producer is not in the key");
        std::println!("engine_native: two homes, one key, equal bytes ({})", a.bytes);
    }

    /// A record at the image's key that is not this program's image is refused by its key, never
    /// made again over. CONTROL: the same store emptied makes the image.
    #[test]
    fn a_damaged_record_is_refused_by_its_key() {
        let f = fixture(b"engine_native damaged");
        let crates = [CrateIn { package: "app", links: links(1), table: leak(table(&[])), script: None }];
        let key = image(&f, &mut Model::default(), &crates).key;
        let mut store = Model::default();
        store.held.push((key, &b"not a record"[..]));
        match try_image(&f, &mut store, &crates) {
            Err(NativeError::Damaged { key: at, .. }) => assert_eq!(at, key),
            other => panic!("a damaged record was not refused: {:?}", other.map(|image| image.key)),
        }
        assert_eq!(store.puts, 0, "nothing was put over it");
        let mut fresh = Model::default();
        assert!(image(&f, &mut fresh, &crates).made, "control: an empty store makes it");
    }

    /// The program's crates as one app crate over a `-sys` crate whose build script printed
    /// `printed`.
    fn over_script(printed: &[u8]) -> [CrateIn<'static>; 2] {
        let empty = leak(table(&[]));
        [CrateIn { package: "app", links: links(1), table: empty, script: None }, CrateIn { package: "ksys", links: links(2), table: empty, script: Some(script(3, leak(script_payload(printed)))) }]
    }

    /// macOS: each framework's load command names the install name its SDK stub states, read from
    /// the stub (Foundation under `Versions/C`, IOKit under `Versions/A`), never made from the
    /// name. TWIN (rule 3): a framework with no stub in the SDK (`Kernel`, header-only) is refused
    /// naming the library, the crate that links it and the path asked, and nothing is put.
    ///
    /// Prints `engine_native: Foundation is Versions/C and IOKit Versions/A, read from the SDK; Kernel refused: <refusal>`.
    #[cfg(target_os = "macos")]
    #[test]
    fn a_frameworks_install_name_is_its_sdk_stubs() {
        let f = fixture(b"engine_native frameworks");
        let mut store = Model::default();
        let made = image(&f, &mut store, &over_script(b"cargo::rustc-link-lib=framework=Foundation\ncargo::rustc-link-lib=framework=IOKit\n"));
        let bytes = store.image(made.key);
        assert!(contains(bytes, b"/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation"), "Foundation's stub's install name is not in the image");
        assert!(contains(bytes, b"/System/Library/Frameworks/IOKit.framework/Versions/A/IOKit"), "IOKit's stub's install name is not in the image");
        let mut empty = Model::default();
        let refused = try_image(&f, &mut empty, &over_script(b"cargo::rustc-link-lib=framework=Kernel\n"));
        let words = match refused {
            Err(error @ NativeError::Stub { package: "ksys", library: "`-framework Kernel`", path: "/sdk/System/Library/Frameworks/Kernel.framework/Kernel.tbd", why: StubWhy::Missing }) => std::format!("{error}"),
            other => panic!("a framework with no stub was not refused by name: {:?}", other.map(|image| image.key)),
        };
        assert_eq!(empty.puts, 0, "nothing was put for a refused image");
        std::println!("engine_native: Foundation is Versions/C and IOKit Versions/A, read from the SDK; Kernel refused: {words}");
    }

    #[test]
    fn darwin_image_key_tracks_the_tree_under_an_unchanged_build() {
        use std::fs;
        let base = blaze_core::temp::TempDir::for_test("darwin-image-key-");
        let producer = Producers::for_tests(b"Darwin SDK tree").get::<Native>();
        let settings = r#"{"Version":"27.2"}"#;
        let id = sdk_at("/sdk", settings, BUILD_26B118).identity();
        let files = ["usr/include/z.h", "usr/lib/libz.tbd", "usr/lib/libz.a"];
        let key = |folder: &std::path::Path| {
            let tree = crate::sdk::darwin_tree_digest(folder.to_str().expect("SDK path")).expect("complete SDK");
            image_key(ImageTarget::Darwin { sdk: id, tree, stubs: ContentId([42; 32]) }, &producer, &[])
        };
        let first = base.join("first");
        let second = base.join("second");
        for folder in [&first, &second] {
            for dir in ["System/Library/CoreServices", "usr/include", "usr/lib"] {
                fs::create_dir_all(folder.join(dir)).expect("SDK directories");
            }
            fs::write(folder.join(blaze_apple_sdk::SETTINGS), settings).expect("version");
            fs::write(folder.join(blaze_apple_sdk::SYSTEM_VERSION), BUILD_26B118).expect("build");
            for file in files {
                fs::write(folder.join(file), b"old").expect("SDK input");
            }
        }
        let original = key(&first);
        assert_eq!(original, key(&second), "relocated SDK");
        for file in files {
            fs::write(first.join(file), b"new").expect("same-size edit");
            assert_ne!(original, key(&first), "unkeyed SDK input {file}");
            fs::write(first.join(file), b"old").expect("restore");
            assert_eq!(original, key(&first));
        }
    }

    #[test]
    fn darwin_requires_resolved_stub_contents_even_on_a_cache_hit() {
        assert!(StubFreePlatform::of(Platform::MacosArm64).is_none());
        let f = fixture(b"Darwin stub contents");
        let crates = over_script(b"cargo::rustc-link-lib=z\ncargo::rustc-link-lib=framework=Foundation\n");
        let mut store = Model::default();
        let first = image(&f, &mut store, &crates);

        // Hold the simulated tree digest fixed to isolate the resolved-stub input.
        put(&f.io, SDK_STUBS[3].0, "unread by this program");
        let hit = image(&f, &mut store, &crates);
        assert_eq!((first.key, false), (hit.key, hit.made));

        // Same SDK metadata, file size, and install names. Only exported symbols change.
        let mut previous = first.key;
        for &(path, install) in &SDK_STUBS[1..=2] {
            put(&f.io, path, &stub(install).replace("_f ]", "_g ]"));
            let changed = image(&f, &mut store, &crates);
            assert!(changed.made && changed.key != previous, "unchanged key for {path}");
            previous = changed.key;
        }
        for &(path, install) in &SDK_STUBS[1..=2] {
            put(&f.io, path, &stub(install));
        }
        let restored = image(&f, &mut store, &crates);
        assert_eq!((first.key, false), (restored.key, restored.made));

        let gets = store.gets;
        put(&f.io, SDK_STUBS[1].0, "malformed");
        let Err(error) = try_image(&f, &mut store, &crates) else { panic!("accepted malformed stub") };
        assert!(matches!(&error, NativeError::Stub { why: StubWhy::Form(_), .. }), "{error}");
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        let cx = f.io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let path = bstd::path::Path::new(SDK_STUBS[1].0).expect("libz path");
        f.io.need_fs().expect("files").root().remove(&cx, &path, bstd::fs::Durable::No).expect("remove libz stub");
        let Err(error) = try_image(&f, &mut store, &crates) else { panic!("accepted missing stub") };
        assert!(matches!(&error, NativeError::Stub { why: StubWhy::Missing, .. }), "{error}");
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        assert_eq!(store.gets, gets, "a bad stub must fail before lookup");
    }

    /// CONTROL of the read (rule 21, 23): the same program over an SDK whose `libz.tbd` states
    /// another install name makes another image, whose own key (the record's out, natives.rs
    /// `native_key`) moved and whose load command names the new path; a stub that is no stub is
    /// refused by its form. And the SDK's identity is in the image's key: one version in two
    /// folders is one key (no path of the machine in it, rule 25), another version another key.
    ///
    /// Prints `engine_native: a stub's install name moves the image's own key; the SDK's version moves its key, its folder does not`.
    #[cfg(target_os = "macos")]
    #[test]
    fn a_stubs_install_name_moves_the_images_key() {
        let f = fixture(b"engine_native stub control");
        let crates = [CrateIn { package: "app", links: links(1), table: leak(table(&["z"])), script: None }];
        let out = |store: &Model, key: Key| {
            let (_, bytes) = store.held.iter().find(|(at, _)| *at == key).expect("the record");
            let Ok(Stored::Whole(view)) = blaze_drive::record::open(bytes) else { panic!("no whole record") };
            view.out
        };
        let mut one = Model::default();
        let first = image(&f, &mut one, &crates);
        assert!(contains(one.image(first.key), b"/usr/lib/libz.1.dylib"));
        put(&f.io, "sdk/usr/lib/libz.tbd", &stub("/usr/lib/libz.2.dylib"));
        let mut two = Model::default();
        let second = image(&f, &mut two, &crates);
        assert_ne!(out(&one, first.key), out(&two, second.key), "the image's own key does not hold the stub's install name");
        assert!(contains(two.image(second.key), b"/usr/lib/libz.2.dylib"), "the image does not name the stub's install name");
        put(&f.io, "sdk/usr/lib/libz.tbd", "not a stub");
        match try_image(&f, &mut Model::default(), &crates) {
            Err(NativeError::Stub { package: "app", library: "`-lz`", why: StubWhy::Form(_), .. }) => {}
            other => panic!("a stub of no form was not refused: {:?}", other.map(|image| image.key)),
        }
        let key = |sdk: blaze_apple_sdk::Sdk<'static>| {
            let target = ImageTarget::Darwin { sdk: sdk.identity(), tree: ContentId([1; 32]), stubs: ContentId([42; 32]) };
            image_key(target, &f.producer, &crates)
        };
        let tools = sdk_at("/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk", r#"{"Version":"27.2"}"#, BUILD_26B118);
        let older = sdk_at("/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk", r#"{"Version":"26.5"}"#, "<key>ProductBuildVersion</key><string>25F70</string>");
        let beta = sdk_at("/Library/Developer/CommandLineTools/SDKs/MacOSX27.2.sdk", r#"{"Version":"27.2"}"#, "<key>ProductBuildVersion</key><string>26B5044k</string>");
        assert_eq!(key(f.sdk), key(tools), "one SDK build in two folders keyed two images");
        assert_ne!(key(f.sdk), key(older), "two SDK versions keyed one image");
        assert_ne!(key(f.sdk), key(beta), "two builds of one SDK version keyed one image");
        std::println!("engine_native: a stub's install name moves the image's own key; the SDK's version and build move its key, its folder does not");
    }

    /// Linux ELF shared objects: `elf_holds_native` reports `false` for a bare
    /// `libc.so.6`+`libm.so.6`-only image with empty `.text`, and `true` when the image links an
    /// extra library (`libgcc_s.so.1`).
    #[test]
    fn elf_holds_native_detects_extra_libraries_and_empty_text() {
        let f = fixture(b"engine_native elf holds");
        let cx = f.io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let ask = NativeAsk {
            sdk_tree: std::sync::OnceLock::new(),
            producer: f.producer,
            home: None,
            home_root: None,
            words: &f.words,
            fs: f.io.need_fs().expect("files"),
            shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
            tls: blaze_proc_macro::clang_shelf::TlsCertPlaces::default(),
        };
        let empty = leak(table(&[]));
        let with_m = leak(table(&["m"]));
        let with_gcc_s = leak(table(&["gcc_s"]));
        let mut store = Model::default();
        let bare = image_in(
            &cx,
            &mut store,
            &[CrateIn { package: "app", links: links(1), table: empty, script: None }],
            Platform::LinuxArm64,
            None,
            &ask,
            &f.scratch,
        )
        .expect("bare linux image");
        assert_eq!(elf_holds_native(store.image(bare.key)), Ok(false), "empty .text + libc.so.6/libm.so.6 alone holds no native code");
        let mut damaged = store.image(bare.key).to_vec();
        for field in [40usize, 32] {
            damaged[field..field + 8].copy_from_slice(&u64::MAX.to_le_bytes());
            assert!(matches!(elf_holds_native(&damaged), Err(ElfNativeRead::Bounds(_))));
            damaged.copy_from_slice(store.image(bare.key));
        }
        let phoff = usize::try_from(u64::from_le_bytes(damaged[32..40].try_into().expect("e_phoff"))).expect("offset");
        let phnum = usize::from(u16::from_le_bytes(damaged[56..58].try_into().expect("e_phnum")));
        let dynamic = damaged[phoff..].chunks_exact_mut(56).take(phnum)
            .find(|header| header.starts_with(&2u32.to_le_bytes())).expect("PT_DYNAMIC");
        dynamic[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(blaze_native::descriptor::read(&damaged, Platform::LinuxArm64).is_ok());
        assert!(matches!(elf_holds_native(&damaged), Err(ElfNativeRead::Bounds("PT_DYNAMIC" | "PT_DYNAMIC offset"))));
        let linked_m = image_in(
            &cx,
            &mut store,
            &[CrateIn { package: "app", links: links(1), table: with_m, script: None }],
            Platform::LinuxArm64,
            None,
            &ask,
            &f.scratch,
        )
        .expect("linux image linking libm");
        assert_eq!(elf_holds_native(store.image(linked_m.key)), Ok(false), "DT_NEEDED libm.so.6 is already provided by the launcher");
        let linked_gcc_s = image_in(
            &cx,
            &mut store,
            &[CrateIn { package: "app", links: links(1), table: with_gcc_s, script: None }],
            Platform::LinuxArm64,
            None,
            &ask,
            &f.scratch,
        )
        .expect("linux image linking libgcc_s");
        assert_eq!(elf_holds_native(store.image(linked_gcc_s.key)), Ok(true), "DT_NEEDED libgcc_s.so.1 holds native dependency");

        // Linux x86-64: distinct content key from arm64, EM_X86_64 (62) header, BNL2 descriptor readable.
        let bare_x64 = image_in(
            &cx,
            &mut store,
            &[CrateIn { package: "app", links: links(1), table: empty, script: None }],
            Platform::LinuxX86_64,
            None,
            &ask,
            &f.scratch,
        )
        .expect("bare linux x86_64 image");
        assert_ne!(bare_x64.key, bare.key, "LinuxX86_64 image key must be disjoint from LinuxArm64");
        let x64_bytes = store.image(bare_x64.key);
        assert_eq!(u16::from_le_bytes([x64_bytes[18], x64_bytes[19]]), 62, "LinuxX86_64 native .so must stamp EM_X86_64");
        assert_eq!(elf_holds_native(x64_bytes), Ok(false));
        assert!(blaze_native::descriptor::read(x64_bytes, Platform::LinuxX86_64).is_ok());
        let gcc_s_x64 = image_in(
            &cx,
            &mut store,
            &[CrateIn { package: "app", links: links(1), table: with_gcc_s, script: None }],
            Platform::LinuxX86_64,
            None,
            &ask,
            &f.scratch,
        )
        .expect("linux x86_64 image linking libgcc_s");
        assert_eq!(elf_holds_native(store.image(gcc_s_x64.key)), Ok(true));
    }

    #[test]
    fn macho_exports_pure_symbol_flags_libc_overrides_and_allows_c_libraries() {
        let alloc = blaze_own::testing::heap().alloc();
        let build_macho = |exports: &[&[u8]], include_symtab: bool| {
            let mut strtab = blaze_run::guarded::GuardedVec::new_in(alloc);
            strtab.push(0u8);
            let mut nlists = blaze_run::guarded::GuardedVec::new_in(alloc);
            for name in exports {
                let strx = u32::try_from(strtab.len()).expect("strx");
                strtab.extend_from_slice(name);
                strtab.push(0u8);
                // nlist_64: n_strx (4), n_type (1 = N_SECT | N_EXT = 0x0f), n_sect (1), n_desc (2), n_value (8)
                nlists.extend_from_slice(&strx.to_le_bytes());
                nlists.push(0x0f);
                nlists.push(1);
                nlists.extend_from_slice(&0u16.to_le_bytes());
                nlists.extend_from_slice(&0x4000u64.to_le_bytes());
            }
            let ncmds: u32 = if include_symtab { 1 } else { 0 };
            let symoff: u32 = 32 + if include_symtab { 24 } else { 0 };
            let stroff: u32 = symoff + u32::try_from(nlists.len()).expect("nlists len");
            let mut file = blaze_run::guarded::GuardedVec::new_in(alloc);
            file.extend_from_slice(&0xfeed_facfu32.to_le_bytes());
            file.extend_from_slice(&0x0100_000cu32.to_le_bytes());
            file.extend_from_slice(&0u32.to_le_bytes());
            file.extend_from_slice(&6u32.to_le_bytes()); // MH_DYLIB
            file.extend_from_slice(&ncmds.to_le_bytes());
            file.extend_from_slice(&(ncmds * 24).to_le_bytes());
            file.extend_from_slice(&0u32.to_le_bytes());
            file.extend_from_slice(&0u32.to_le_bytes());
            if include_symtab {
                file.extend_from_slice(&0x2u32.to_le_bytes()); // LC_SYMTAB
                file.extend_from_slice(&24u32.to_le_bytes());
                file.extend_from_slice(&symoff.to_le_bytes());
                file.extend_from_slice(&u32::try_from(exports.len()).expect("nsyms").to_le_bytes());
                file.extend_from_slice(&stroff.to_le_bytes());
                file.extend_from_slice(&u32::try_from(strtab.len()).expect("strsize").to_le_bytes());
                file.extend_from_slice(&nlists);
                file.extend_from_slice(&strtab);
            }
            file
        };

        let safe = build_macho(&[b"___blaze_native_v1", b"_blst_p1_mult", b"_secp256k1_ecdsa_verify"], true);
        assert!(!macho_exports_pure_symbol(&safe), "regular C library exports allow lazy loading");

        let overriding = build_macho(&[b"___blaze_native_v1", b"_malloc"], true);
        assert!(macho_exports_pure_symbol(&overriding), "dylib overriding malloc must stay eager");

        let no_symtab = build_macho(&[], false);
        assert!(macho_exports_pure_symbol(&no_symtab), "missing LC_SYMTAB fails closed to eager");
    }

    #[test]
    fn bnl2_record_compresses_large_images_with_bzr1_round_trips_and_rejects_corruption() {
        let f = fixture(b"engine_native bzr1 roundtrip");
        let crates = [CrateIn { package: "app", links: links(1), table: leak(table(&["z"])), script: None }];
        let mut store = Model::default();

        // 1. Real Mach-O BNL2 image (>= 4 KiB) compresses into BZR1 envelope and round-trips byte-exact.
        let made = image(&f, &mut store, &crates);
        assert!(made.made && made.bytes >= crate::store::record_codec::COMPRESS_MIN_BYTES);
        let stored_payload = store.raw_payload(made.key);
        assert!(
            crate::store::record_codec::is_envelope(stored_payload),
            "large BNL2 native image must be wrapped in BZR1 envelope"
        );
        assert!(
            stored_payload.len() * 4 < made.bytes,
            "expected >4x BZR1 compression on page-aligned BNL2 image: {} -> {} bytes",
            made.bytes,
            stored_payload.len()
        );
        let decoded_bytes = store.image(made.key);
        assert_eq!(decoded_bytes.len(), made.bytes);
        assert_eq!(&decoded_bytes[..4], &0xfeed_facfu32.to_le_bytes());
        assert!(contains(decoded_bytes, b"libz"));

        // Cache hit validates BZR1 envelope and returns exact uncompressed byte length.
        let hit = image(&f, &mut store, &crates);
        assert_eq!((hit.key, hit.made, hit.bytes, store.puts), (made.key, false, made.bytes, 1));

        // 2. Small (< 4 KiB) raw payload stays zero-copy (Decoded::Borrowed, not compressed).
        let mut small_raw = std::vec![0xcf, 0xfa, 0xed, 0xfe];
        small_raw.resize(1024, 0xab);
        let enc_small = crate::store::record_codec::encode_selective_in(&small_raw, NATIVE_IMAGE_MAX_BYTES, &f.scratch).expect("encode small");
        assert!(!enc_small.is_compressed(), "small payloads stay raw");
        let dec_small = decode_image_payload(made.key, enc_small.as_slice(), &f.scratch).expect("decode small");
        assert!(!dec_small.was_compressed(), "raw payloads borrow zero-copy");
        assert_eq!(dec_small.as_slice(), small_raw.as_slice());

        // 3. Corrupted BZR1 envelope is refused loudly as NativeError::Damaged with 0 re-puts.
        let mut corrupted_store = Model::default();
        let (_, whole_bytes) = store.held.iter().find(|(at, _)| *at == made.key).expect("stored record");
        let mut flipped = whole_bytes.to_vec();
        let last = flipped.len() - 1;
        flipped[last] ^= 0x01;
        corrupted_store.held.push((made.key, leak(flipped)));
        match try_image(&f, &mut corrupted_store, &crates) {
            Err(NativeError::Damaged { key, .. }) => assert_eq!(key, made.key),
            other => panic!("corrupted BZR1 BNL2 record must be refused as Damaged, got {:?}", other.map(|img| img.key)),
        }
        assert_eq!(corrupted_store.puts, 0, "must not overwrite corrupted record");
    }

    /// Two distinct binaries/tests with different program crates and pure-Rust intermediate deps
    /// but identical native link inputs produce the exact same `image_key`, share one store record
    /// (zero duplicate links or dylibs), and write byte-identical records across fresh stores.
    /// CONTROL: a program crate that itself contributes native `#[link]` or a build script moves
    /// `image_key`.
    #[test]
    fn different_programs_with_identical_native_closure_share_one_key_and_image() {
        let f = fixture(b"engine_native dedup by native inputs");
        let empty = leak(table(&[]));
        let with_z = leak(table(&["z"]));
        let run = script(3, leak(script_payload(b"cargo::rustc-link-lib=z\n")));
        let crates_a = [
            CrateIn { package: "bin_alpha@0.1.0", links: links(10), table: empty, script: None },
            CrateIn { package: "pure_helper_a@0.1.0", links: links(11), table: empty, script: None },
            CrateIn { package: "zsys@1.0.0", links: links(2), table: with_z, script: Some(run) },
        ];
        let crates_b = [
            CrateIn { package: "test_beta@0.1.0", links: links(20), table: empty, script: None },
            CrateIn { package: "zsys@1.0.0", links: links(2), table: with_z, script: Some(run) },
        ];

        // Shared store: second program hits the first program's record with 0 new puts.
        let mut shared = Model::default();
        let first = image(&f, &mut shared, &crates_a);
        assert!(first.made && shared.puts == 1);
        let second = image(&f, &mut shared, &crates_b);
        assert_eq!((second.key, second.made, second.bytes, shared.puts), (first.key, false, first.bytes, 1));

        // Fresh store rule 21/25: both programs emit byte-identical records (header + LC_ID_DYLIB + payload).
        let mut fresh_b = Model::default();
        let made_b = image(&f, &mut fresh_b, &crates_b);
        assert_eq!(made_b.key, first.key);
        assert_eq!(shared.held[0].1, fresh_b.held[0].1, "records under one native key must be byte-equal");
        assert_eq!(shared.image(first.key), fresh_b.image(made_b.key), "dylib bytes including LC_ID_DYLIB must be identical");

        // CONTROL: a program crate that itself contributes a native link decl or build script moves the key.
        let crates_native_prog = [
            CrateIn { package: "bin_gamma@0.1.0", links: links(30), table: with_z, script: None },
            CrateIn { package: "zsys@1.0.0", links: links(2), table: with_z, script: Some(run) },
        ];
        assert_ne!(
            image(&f, &mut shared, &crates_native_prog).key,
            first.key,
            "control: a program crate with its own native link table must produce a distinct image_key"
        );
    }
}
