//! `blaze export`'s one entry: a program's records in, one native executable's bytes out, and
//! what the command prints about it. Nothing is kept; the same input gives the same bytes on
//! every machine.

use core::fmt;

use blaze_code::record::{CodeView, Space, Symbol, Target};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_native::Platform as NativePlatform;
use blaze_native::image::Region as NativeRegion;
use blaze_own::{AString, AVec, Alloc, String, Vec};

use crate::eh_out::{Outside, eh_room_with_par, eh_sections_with_par};
use crate::error::ExportError;
use crate::input::{DEFAULT_PRODUCER, Entry, Panic, Platform, ProgramIn, Tier};
use crate::layout::{InitPlan, Member, TlsPlan, lay_out_with_tls_par};
use crate::native_merge::{self, MergeError};
use crate::par::{ExportLinkTimes, ExportRunner, SequentialExportRunner};
use crate::start::{main_of, start, tls_init_only};
use crate::{elf, macho};

/// What a panic does in the exported file, said in its report. Unwind tables are written under
/// both strategies (eh_out.rs): std's backtraces walk them under `panic = "abort"` too.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Panics {
    /// The program can unwind by its profile; `functions` placed functions have unwind entries.
    Unwind { functions: u32 },
    /// The profile says `panic = "abort"`; `functions` have unwind entries, for backtraces.
    Abort { functions: u32 },
}

/// What one export wrote, for the command's report ([`Exported::report`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Exported {
    pub platform: Platform,
    /// The program's functions placed, folded ones included.
    pub functions: u32,
    /// Of them, those whose code an equal record placed earlier holds.
    pub folded: u32,
    pub fast: u32,
    pub optimized: u32,
    /// Start records the export made.
    pub made: u32,
    /// C names the loader binds.
    pub imports: u32,
    pub len: u64,
    /// `LC_UUID` or the GNU build id: a digest of the content and the profile's digest.
    pub identity: [u8; 16],
    pub profile: Option<[u8; 32]>,
    pub panics: Panics,
}

fn hex(f: &mut impl fmt::Write, bytes: &[u8]) -> fmt::Result {
    bytes.iter().try_for_each(|b| write!(f, "{b:02x}"))
}

impl Exported {
    /// The lines `blaze export` prints, each ending in a newline. The tier line never claims a
    /// tier the records were not made at.
    pub fn report(&self, f: &mut impl fmt::Write) -> fmt::Result {
        match (self.fast, self.optimized) {
            (fast, 0) => writeln!(f, "exported at the fast tier: {fast} functions; the optimized tier is not built yet")?,
            (0, optimized) => writeln!(f, "exported at the optimized tier: {optimized} functions")?,
            (fast, optimized) => writeln!(
                f,
                "exported: {optimized} functions at the optimized tier, {fast} at the fast tier (the optimized tier is not built yet for those {fast})"
            )?,
        }
        if self.folded > 0 {
            writeln!(f, "folded: {} functions share an equal function's code", self.folded)?;
        }
        match self.panics {
            Panics::Unwind { functions } => writeln!(f, "panics: unwind tables for {functions} functions")?,
            Panics::Abort { functions } => {
                writeln!(f, "panics: abort (the profile's `panic = \"abort\"`); unwind tables for {functions} functions, for backtraces")?
            }
        }
        match self.profile {
            None => writeln!(f, "profile: none; functions in call-graph order from the entry")?,
            Some(digest) => {
                write!(f, "profile: ")?;
                hex(f, &digest[..6])?;
                writeln!(f, "; its hot functions first")?;
            }
        }
        let form = match self.platform {
            Platform::MacosArm64 => "Mach-O for arm64 macOS, signed ad hoc",
            Platform::LinuxArm64 => "ELF for arm64 Linux",
        };
        write!(f, "wrote {} bytes ({form}), {} C names bound at start, identity ", self.len, self.imports)?;
        hex(f, &self.identity)?;
        writeln!(f)
    }
}

/// What a panic does in the file, with the count of functions given unwind entries.
fn panics(program: &ProgramIn<'_>, functions: u32) -> Panics {
    match program.panic {
        Panic::Unwind => Panics::Unwind { functions },
        Panic::Abort => Panics::Abort { functions },
    }
}

/// Exports `program` for `platform`: the file's bytes replace `out`'s contents.
pub fn export<'a>(program: &ProgramIn<'_>, platform: Platform, out: &mut AVec<'a, u8>, alloc: Alloc<'a>) -> Result<Exported, ExportError> {
    export_par(program, platform, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Exports `program` as a native shared library (`MH_DYLIB` on macOS arm64, ad-hoc signed;
/// `ET_DYN` `.so` on Linux arm64) exporting `exported_symbols` (each `(c_name, Symbol)`).
pub fn export_dylib<'a>(
    program: &ProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<Exported, ExportError> {
    export_dylib_par(program, platform, exported_symbols, install_name, out, alloc, &SequentialExportRunner).map(|(exported, _)| exported)
}

/// Parallel [`export`] using `runner` for unwind room sizing, fold hashing, text copy + ARM64 site
/// relocation patching, unwind section emission, segment writes, and Mach-O ad-hoc SHA-256 page
/// signing, returning both [`Exported`] and fine-grained sub-phase durations
/// ([`ExportLinkTimes`]). Output bytes are bit-for-bit identical to [`export`] regardless of
/// worker count (Rule 25).
pub fn export_par<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    platform: Platform,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    let mut times = ExportLinkTimes::default();
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    let has = |symbol: Symbol| program.functions.iter().any(|f| f.symbol == symbol);
    let main = main_of(program.entry);
    if !matches!(program.entry, Entry::Hosted { .. }) && !has(main) {
        return Err(ExportError::NoEntry { symbol: main });
    }
    if let Entry::LangStart { lang_start, .. } = program.entry
        && !has(lang_start)
    {
        return Err(ExportError::NoEntry { symbol: lang_start });
    }
    if let Some(tls) = program.tls
        && !has(tls.ender)
    {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender });
    }
    let start = start(program.entry, program.tls, platform, alloc)?;
    let mut members: AVec<'_, Member<'_>> = Vec::with_capacity_in(program.functions.len() + start.records.len(), alloc);
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    for (symbol, record) in start.views() {
        members.push(Member { symbol, record, tier: None });
    }
    // The native image (native_merge.rs): its libraries first, as header / `.dynamic` room depends on them.
    let natives = match (program.natives, platform) {
        (None, _) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
    };
    let (plan, initial_root, native_tail_len, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|_| ExportError::TooLarge { what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            (macho::plan_for(natives.as_ref().map(|(_, libraries)| &libraries[..])), 0u64, 0u64, ver_tail)
        }
        Platform::LinuxArm64 => {
            let libs = natives.as_ref().map(|(_, libraries)| &libraries[..]);
            let native_inits_len = natives.as_ref().and_then(|(image, _)| image.region(NativeRegion::Inits)).map_or(0, |r| r.len);
            let has_rust_inits = !program.inits.is_empty();
            let has_inits = has_rust_inits || native_inits_len > 0;
            let native_tail_len = if has_rust_inits { native_inits_len } else { 0 };
            let root_off = elf::tls_root_offset(natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            (elf::plan_for(libs, has_inits), root_off | blaze_code::tls::ROOT_OWN, native_tail_len, 0u64)
        }
    };
    let tls_plan = program.tls.map(|t| TlsPlan { descriptor: t.descriptor, initial_root });
    let init_plan = InitPlan { tls_init_fn: start.tls_init, statics: program.inits, native_tail_len };
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, alloc, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    let laid = lay_out_with_tls_par(
        &members,
        program.data,
        start.entry,
        program.profile,
        plan,
        room.saturating_add(ver_tail),
        tls_plan,
        init_plan,
        alloc,
        runner,
        &mut times,
    )?;
    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let (eh, identity, bound) = match platform {
        Platform::MacosArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let identity = macho::write_native_with_producer_par(
                &laid,
                &eh,
                merged.as_ref(),
                program.symbol_names,
                program.name,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = merged.as_ref().map_or(laid.imports.len(), |m| m.bound(laid.imports.len()));
            (eh, identity, bound)
        }
        Platform::LinuxArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let identity = elf::write_native_with_producer_par(&laid, &eh, merged.as_ref(), producer, &seed, out, alloc, runner, &mut times)?;
            let bound = merged.as_ref().map_or(laid.imports.len(), |m| m.bound(laid.imports.len()));
            (eh, identity, bound)
        }
    };
    let exported = summarize_exported(program, platform, &laid, eh.functions, bound, out.len(), identity)?;
    Ok((exported, times))
}

/// Exports `program` as a native shared library (`MH_DYLIB` on macOS arm64, ad-hoc signed;
/// `ET_DYN` `.so` on Linux arm64) exporting `exported_symbols` (each `(c_name, Symbol)` — e.g.
/// `("blaze_proc_macro_expand", sym)` and `("__rustc_proc_macro_decls_blaze__", sym)`) so
/// `blaze-proc-macro` can `dlopen` + `dlsym` and invoke directly in-process with zero Wasm/IPC.
pub fn export_dylib_par<'a, R: ExportRunner>(
    program: &ProgramIn<'_>,
    platform: Platform,
    exported_symbols: &[(&str, Symbol)],
    install_name: &str,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Exported, ExportLinkTimes), ExportError> {
    let mut times = ExportLinkTimes::default();
    if install_name.is_empty() || install_name.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "dylib install_name" });
    }
    let producer = program.producer.unwrap_or(DEFAULT_PRODUCER);
    if producer.as_bytes().contains(&0) {
        return Err(ExportError::InvalidExportName { what: "producer string" });
    }
    for &(name, _) in exported_symbols {
        if name.is_empty() || name.as_bytes().contains(&0) {
            return Err(ExportError::InvalidExportName { what: "dylib exported symbol name" });
        }
    }
    let has = |symbol: Symbol| program.functions.iter().any(|f| f.symbol == symbol);
    if let Some(tls) = program.tls
        && !has(tls.ender)
    {
        return Err(ExportError::TlsEnderNotPlaced { ender: tls.ender });
    }
    let tls_init_rec = match program.tls {
        Some(tls) => Some(tls_init_only(tls, platform, alloc)?),
        None => None,
    };
    let tls_init_sym = tls_init_rec.as_ref().map(|(sym, _)| *sym);
    let layout_entry = exported_symbols
        .iter()
        .find_map(|&(_, sym)| has(sym).then_some(sym))
        .or_else(|| {
            let m = main_of(program.entry);
            has(m).then_some(m)
        })
        .or_else(|| program.functions.first().map(|f| f.symbol))
        .or(tls_init_sym)
        .ok_or(ExportError::NoEntry { symbol: main_of(program.entry) })?;

    let mut members: AVec<'_, Member<'_>> = Vec::with_capacity_in(program.functions.len() + usize::from(tls_init_rec.is_some()), alloc);
    for f in program.functions {
        members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
    }
    if let Some((sym, bytes)) = tls_init_rec.as_ref() {
        let view = CodeView::read(bytes).map_err(ExportError::StartRecordDecode)?;
        members.push(Member { symbol: *sym, record: view, tier: None });
    }

    let natives = match (program.natives, platform) {
        (None, _) => None,
        (Some(image), Platform::MacosArm64) => {
            if image.platform != NativePlatform::MacosArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
        (Some(image), Platform::LinuxArm64) => {
            if image.platform != NativePlatform::LinuxArm64 {
                return Err(ExportError::Native(MergeError::Platform));
            }
            Some((image, native_merge::libraries(image, alloc).map_err(ExportError::Native)?))
        }
    };
    let (plan, initial_root, native_tail_len, ver_tail) = match platform {
        Platform::MacosArm64 => {
            let ver_tail = u64::try_from(producer.len().saturating_add(1))
                .map_err(|_| ExportError::TooLarge { what: "__TEXT,__blaze_ver", len: u64::MAX })?;
            (
                macho::plan_for_dylib(install_name, natives.as_ref().map(|(_, libraries)| &libraries[..])),
                0u64,
                0u64,
                ver_tail,
            )
        }
        Platform::LinuxArm64 => {
            let libs = natives.as_ref().map(|(_, libraries)| &libraries[..]);
            let native_inits_len = natives.as_ref().and_then(|(image, _)| image.region(NativeRegion::Inits)).map_or(0, |r| r.len);
            let has_rust_inits = !program.inits.is_empty() || tls_init_sym.is_some();
            let has_inits = has_rust_inits || native_inits_len > 0;
            let native_tail_len = if has_rust_inits { native_inits_len } else { 0 };
            let root_off = elf::tls_root_offset(natives.as_ref().map(|(image, _)| *image)).map_err(ExportError::Native)?;
            (elf::plan_for(libs, has_inits), root_off | blaze_code::tls::ROOT_OWN, native_tail_len, 0u64)
        }
    };
    let tls_plan = program.tls.map(|t| TlsPlan { descriptor: t.descriptor, initial_root });
    let init_plan = InitPlan { tls_init_fn: tls_init_sym, statics: program.inits, native_tail_len };
    let t_eh_room = runner.now_ns();
    let room = eh_room_with_par(&members, program.personality, platform, program.natives, alloc, runner)?;
    times.eh_room_ns = runner.now_ns().saturating_sub(t_eh_room);
    let laid = lay_out_with_tls_par(
        &members,
        program.data,
        layout_entry,
        program.profile,
        plan,
        room.saturating_add(ver_tail),
        tls_plan,
        init_plan,
        alloc,
        runner,
        &mut times,
    )?;

    // Resolve every requested `(c_name, Symbol)` to its placed function or static/vtable address.
    let mut fn_homes: Map<Symbol, Option<u64>, FixedState, Alloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(exported_symbols.len()) });
    for &(_, sym) in exported_symbols {
        fn_homes.insert(sym, None);
    }
    if !exported_symbols.is_empty() {
        for p in laid.placed.iter() {
            if let Some(slot) = fn_homes.get_mut(&p.symbol) {
                *slot = Some(p.at);
            }
        }
    }
    let mut resolved: AVec<'_, (&str, u64, bool)> = Vec::with_capacity_in(exported_symbols.len(), alloc);
    for &(c_name, sym) in exported_symbols {
        if let Some(Some(at)) = fn_homes.get(&sym).copied() {
            resolved.push((c_name, at, true));
        } else if let Some(at) = laid
            .data_home(Target { space: Space::Static, symbol: sym })
            .or_else(|| laid.data_home(Target { space: Space::Vtable, symbol: sym }))
        {
            resolved.push((c_name, at, false));
        } else {
            return Err(ExportError::ExportNotPlaced { symbol: sym });
        }
    }
    resolved.sort_unstable_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for pair in resolved.windows(2) {
        if let (Some(a), Some(b)) = (pair.first(), pair.get(1))
            && a.0 == b.0
        {
            return Err(ExportError::InvalidExportName { what: "duplicate dylib exported symbol name" });
        }
    }

    let seed = program.profile.map_or([0u8; 32], |p| p.digest);
    let identifier = if program.name.is_empty() { install_name } else { program.name };
    let (eh, identity, bound) = match platform {
        Platform::MacosArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            // macOS C ABI: Apple's `dlsym(handle, c_name)` always prepends `_` when searching
            // `LC_DYLD_EXPORTS_TRIE`, so every exported C symbol name gets a single leading `_`
            // (e.g. `blaze_proc_macro_expand` -> `_blaze_proc_macro_expand`,
            // `__rustc_proc_macro_decls_blaze__` -> `___rustc_proc_macro_decls_blaze__`).
            let mut prefixed_names: AVec<'_, AString<'a>> = Vec::with_capacity_in(resolved.len(), alloc);
            for &(c_name, _, _) in resolved.iter() {
                let mut s: AString<'a> = String::with_capacity_in(c_name.len().saturating_add(1), alloc);
                s.push('_');
                s.push_str(c_name);
                prefixed_names.push(s);
            }
            let mut macho_exports: AVec<'_, macho::DylibExport<'_>> = Vec::with_capacity_in(resolved.len(), alloc);
            for (name, &(_, at, _)) in prefixed_names.iter().zip(resolved.iter()) {
                macho_exports.push(macho::DylibExport { name: name.as_bytes(), at });
            }
            let identity = macho::write_dylib_par(
                &laid,
                &eh,
                merged.as_ref(),
                program.symbol_names,
                identifier,
                install_name,
                &macho_exports,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = merged.as_ref().map_or(laid.imports.len(), |m| m.bound(laid.imports.len()));
            (eh, identity, bound)
        }
        Platform::LinuxArm64 => {
            let merged = match natives {
                None => None,
                Some((image, libraries)) => Some(native_merge::merge_elf(&laid, image, program.exports, libraries, alloc).map_err(ExportError::Native)?),
            };
            let outside = match (program.natives, merged.as_ref()) {
                (Some(image), Some(m)) => Some(Outside { image, shift: m.shift }),
                _ => None,
            };
            let t_eh = runner.now_ns();
            let eh = eh_sections_with_par(&laid, &members, program.personality, platform, outside.as_ref(), alloc, runner)?;
            times.eh_sections_ns = runner.now_ns().saturating_sub(t_eh);
            let mut elf_exports: AVec<'_, elf::ElfExport<'_>> = Vec::with_capacity_in(resolved.len(), alloc);
            for &(name, at, is_func) in resolved.iter() {
                elf_exports.push(elf::ElfExport { name, at, is_func });
            }
            let identity = elf::write_dylib_par(
                &laid,
                &eh,
                merged.as_ref(),
                install_name,
                &elf_exports,
                producer,
                &seed,
                out,
                alloc,
                runner,
                &mut times,
            )?;
            let bound = merged.as_ref().map_or(laid.imports.len(), |m| m.bound(laid.imports.len()));
            (eh, identity, bound)
        }
    };
    let exported = summarize_exported(program, platform, &laid, eh.functions, bound, out.len(), identity)?;
    Ok((exported, times))
}

fn summarize_exported(
    program: &ProgramIn<'_>,
    platform: Platform,
    laid: &crate::layout::Laid<'_, '_>,
    eh_functions: u32,
    bound: usize,
    out_len: usize,
    identity: [u8; 16],
) -> Result<Exported, ExportError> {
    let panics = panics(program, eh_functions);
    let (mut functions, mut folded, mut fast, mut optimized, mut made) = (0u32, 0u32, 0u32, 0u32, 0u32);
    for p in laid.placed.iter() {
        match p.tier {
            None => made += 1,
            Some(tier) => {
                functions += 1;
                folded += u32::from(p.folded);
                match tier {
                    Tier::Fast => fast += 1,
                    Tier::Optimized => optimized += 1,
                }
            }
        }
    }
    let imports = u32::try_from(bound).map_err(|_| ExportError::TooLarge { what: "bound import count", len: u64::MAX })?;
    let len = u64::try_from(out_len).map_err(|_| ExportError::TooLarge { what: "output length", len: u64::MAX })?;
    Ok(Exported {
        platform,
        functions,
        folded,
        fast,
        optimized,
        made,
        imports,
        len,
        identity,
        profile: program.profile.map(|p| p.digest),
        panics,
    })
}

#[inline]
fn le_u16(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(2)?;
    let arr = <[u8; 2]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u16::from_le_bytes(arr))
}

#[inline]
fn le_u32(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    let arr = <[u8; 4]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u32::from_le_bytes(arr))
}

#[inline]
fn le_u64(bytes: &[u8], at: usize) -> Option<u64> {
    let end = at.checked_add(8)?;
    let arr = <[u8; 8]>::try_from(bytes.get(at..end)?).ok()?;
    Some(u64::from_le_bytes(arr))
}

#[inline]
fn macho_name16_eq(field: &[u8], expected: &[u8]) -> bool {
    if field.len() != 16 || expected.len() > 16 {
        return false;
    }
    let (Some(head), Some(tail)) = (field.get(..expected.len()), field.get(expected.len()..)) else {
        return false;
    };
    head == expected && tail.iter().all(|&b| b == 0)
}

/// Reads back the compiler provenance stamp embedded by `blaze-export` from any Mach-O
/// (`__TEXT,__blaze_ver`, executable or dylib) or ELF (`.comment`, executable or shared object)
/// image. Returns `None` if `bytes` is not a recognized image or carries no valid UTF-8 stamp.
pub fn read_producer(bytes: &[u8]) -> Option<&str> {
    if le_u32(bytes, 0) == Some(macho::MH_MAGIC_64) {
        let ncmds = usize::try_from(le_u32(bytes, 16)?).ok()?;
        let sizeofcmds = usize::try_from(le_u32(bytes, 20)?).ok()?;
        let cmds_end = 32usize.checked_add(sizeofcmds)?;
        if cmds_end > bytes.len() {
            return None;
        }
        let mut at = 32usize;
        for _ in 0..ncmds {
            let cmd = le_u32(bytes, at)?;
            let cmdsize = usize::try_from(le_u32(bytes, at.checked_add(4)?)?).ok()?;
            let next = at.checked_add(cmdsize)?;
            if cmdsize < 8 || !cmdsize.is_multiple_of(8) || next > cmds_end {
                return None;
            }
            if cmd == macho::LC_SEGMENT_64 && cmdsize >= 72 {
                let seg_name = bytes.get(at.checked_add(8)?..at.checked_add(24)?)?;
                if macho_name16_eq(seg_name, b"__TEXT") {
                    let nsects = usize::try_from(le_u32(bytes, at.checked_add(64)?)?).ok()?;
                    let expected_size = 72usize.checked_add(nsects.checked_mul(80)?)?;
                    if cmdsize != expected_size {
                        return None;
                    }
                    for k in 0..nsects {
                        let s = at.checked_add(72)?.checked_add(k.checked_mul(80)?)?;
                        let sect_name = bytes.get(s..s.checked_add(16)?)?;
                        if macho_name16_eq(sect_name, macho::BLAZE_VER_SECTION.as_bytes()) {
                            let size = usize::try_from(le_u64(bytes, s.checked_add(40)?)?).ok()?;
                            let offset = usize::try_from(le_u32(bytes, s.checked_add(48)?)?).ok()?;
                            let end = offset.checked_add(size)?;
                            let raw = bytes.get(offset..end)?;
                            let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                            return core::str::from_utf8(raw.get(..nul)?).ok();
                        }
                    }
                }
            }
            at = next;
        }
        return None;
    }

    if bytes.get(..6) == Some(&[0x7F, b'E', b'L', b'F', 2, 1][..]) {
        let shoff = usize::try_from(le_u64(bytes, 40)?).ok()?;
        let shentsize = usize::from(le_u16(bytes, 58)?);
        let shnum = usize::from(le_u16(bytes, 60)?);
        let shstrndx = usize::from(le_u16(bytes, 62)?);
        if shoff == 0 || shentsize < 64 || shnum == 0 || shstrndx >= shnum {
            return None;
        }
        let shstr_hdr = shoff.checked_add(shstrndx.checked_mul(shentsize)?)?;
        let shstr_off = usize::try_from(le_u64(bytes, shstr_hdr.checked_add(24)?)?).ok()?;
        let shstr_size = usize::try_from(le_u64(bytes, shstr_hdr.checked_add(32)?)?).ok()?;
        let shstrtab = bytes.get(shstr_off..shstr_off.checked_add(shstr_size)?)?;
        for k in 0..shnum {
            let hdr = shoff.checked_add(k.checked_mul(shentsize)?)?;
            let name_off = usize::try_from(le_u32(bytes, hdr)?).ok()?;
            let tail = shstrtab.get(name_off..)?;
            let name_len = tail.iter().position(|&b| b == 0)?;
            if tail.get(..name_len) == Some(b".comment".as_slice()) {
                let off = usize::try_from(le_u64(bytes, hdr.checked_add(24)?)?).ok()?;
                let size = usize::try_from(le_u64(bytes, hdr.checked_add(32)?)?).ok()?;
                let raw = bytes.get(off..off.checked_add(size)?)?;
                let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                return core::str::from_utf8(raw.get(..nul)?).ok();
            }
        }
    }
    None
}
