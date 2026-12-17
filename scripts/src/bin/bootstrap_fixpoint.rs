//! Verify that two successive self-hosted builds produce the same executable.
#![forbid(unsafe_code)]

use std::{
    ffi::OsStr,
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Component, Path, PathBuf},
    time::{Duration, Instant},
};

use blaze_blake3::Hasher;
use blaze_export::linker_diff::{BinaryFormat, BinaryImage, DiffReport, diff_binaries, parse_binary};
use blaze_hex::Hex;
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
use blaze_script::{
    TempDir,
    child::{self, Ended},
    exit, fail,
    input::{self, Fields, Input, InputError},
};

#[path = "thirdparty/file_chunks.rs"]
mod file_chunks;

const SCRIPT: &str = "bootstrap_fixpoint";
const FACT_SHIM: &str = "blaze-fact-shim";
const SHIM_REFUSAL: &str = "started outside blaze's native runner";
const SHIM_TIMEOUT: Duration = Duration::from_secs(10);

struct Verify {
    blaze: PathBuf,
    work: PathBuf,
    tree: PathBuf,
    package: String,
    bin: String,
    target: Option<String>,
    mode: BuildMode,
    timeout: Duration,
    gates: Gates,
}

enum BuildMode {
    Aot,
    Bundle,
    Release,
}

impl BuildMode {
    fn flags(&self) -> &'static [&'static str] {
        match self {
            Self::Aot => &["--aot-experimental"],
            Self::Bundle => &["--bundle=all"],
            // The CLI rejects --release on its own.
            Self::Release => &["--aot-experimental", "--release"],
        }
    }
}

struct Gates {
    cold: bool,
    fact_shim: Option<PathBuf>,
}

impl Gates {
    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        Ok(Self {
            cold: fields.bool("require_pgo_cold_section", Some(false))?,
            fact_shim: fields.str_or_null("fact_shim")?.map(PathBuf::from),
        })
    }
}

struct Inspect {
    binary: PathBuf,
    compare_with: Option<PathBuf>,
    gates: Gates,
}

enum Asked {
    Verify(Verify),
    Inspect(Inspect),
    Selftest,
}

impl Input for Asked {
    const FIELDS: &'static [&'static str] = &[
        "command", "blaze", "work", "tree", "package", "bin", "target", "build_mode",
        "require_pgo_cold_section", "fact_shim", "timeout_secs", "binary", "compare_with",
    ];

    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        let command = fields.one_of("command", &["verify", "inspect", "selftest"], Some("verify"))?;
        let allowed: &[&str] = match command.as_str() {
            "verify" => &[
                "command", "blaze", "work", "tree", "package", "bin", "target", "build_mode",
                "require_pgo_cold_section", "fact_shim", "timeout_secs",
            ],
            "inspect" => &["command", "binary", "compare_with", "require_pgo_cold_section", "fact_shim"],
            _ => &["command"],
        };
        for &name in Self::FIELDS {
            if !allowed.contains(&name) && fields.get(name).is_some() {
                return Err(InputError(format!("{} is unavailable for {command}", fields.at(name))));
            }
        }
        match command.as_str() {
            "verify" => {
                let mode = fields.one_of("build_mode", &["aot-experimental", "bundle", "release"], Some("aot-experimental"))?;
                let mode = match mode.as_str() {
                    "bundle" => BuildMode::Bundle,
                    "release" => BuildMode::Release,
                    _ => BuildMode::Aot,
                };
                let timeout = match fields.get("timeout_secs") {
                    None => Some(900),
                    Some(value) => value.as_u64().filter(|&n| n > 0),
                }.ok_or_else(|| InputError(format!("{} must be a positive u64", fields.at("timeout_secs"))))?;
                let bin = fields.str("bin", Some("blaze"))?;
                let package = fields.str("package", Some("blaze-cli"))?;
                for (field, value) in [("package", &package), ("bin", &bin)] {
                    if value.is_empty() || value.starts_with('-') {
                        return Err(InputError(format!("{} must be a nonempty name that does not start with '-'", fields.at(field))));
                    }
                }
                if !matches!(
                    (Path::new(&bin).components().next(), Path::new(&bin).file_name()),
                    (Some(Component::Normal(_)), Some(name)) if name == OsStr::new(&bin)
                ) {
                    return Err(InputError(format!("{} must be a single filename", fields.at("bin"))));
                }
                Ok(Self::Verify(Verify {
                    blaze: fields.str("blaze", None)?.into(),
                    work: fields.str("work", None)?.into(),
                    tree: fields.str("tree", Some("."))?.into(),
                    package,
                    bin,
                    target: fields.str_or_null("target")?,
                    mode,
                    timeout: Duration::from_secs(timeout),
                    gates: Gates::parse(fields)?,
                }))
            }
            "inspect" => Ok(Self::Inspect(Inspect {
                binary: fields.str("binary", None)?.into(),
                compare_with: fields.str_or_null("compare_with")?.map(PathBuf::from),
                gates: Gates::parse(fields)?,
            })),
            _ => Ok(Self::Selftest),
        }
    }
}

fn path_result<T>(path: &Path, result: io::Result<T>) -> Result<T, String> {
    result.map_err(|error| format!("{}: {error}", path.display()))
}

fn path_arg(path: &Path) -> Result<String, String> {
    path.to_str().map(str::to_owned).ok_or_else(|| format!("{} is not a UTF-8 path", path.display()))
}

struct Artifact {
    hash: [u8; 32],
    bytes: Vec<u8>,
}

fn read_artifact(path: &Path) -> Result<Artifact, String> {
    if !path_result(path, fs::metadata(path))?.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    let mut bytes = Vec::new();
    let mut hash = Hasher::new();
    file_chunks::visit(path, |data| {
        bytes.try_reserve(data.len()).map_err(|error| format!("reading {}: {error}", path.display()))?;
        hash.update(data);
        bytes.extend_from_slice(data);
        Ok(())
    })?;
    Ok(Artifact { hash: hash.finalize(), bytes })
}

fn compare_binaries(left: &Path, a: &Artifact, right: &Path, b: &Artifact, alloc: Alloc<'_>) -> Result<(), String> {
    if a.hash == b.hash && a.bytes == b.bytes {
        return Ok(());
    }
    let mut message = format!(
        "executables diverge\n{}  {}\n{}  {}",
        Hex(&a.hash), left.display(), Hex(&b.hash), right.display(),
    );
    match diff_binaries(&a.bytes, &b.bytes, alloc) {
        Ok(report) => {
            let report = LinearGuard::new(report, move |report: DiffReport| report.drop_with(alloc));
            message.push('\n');
            report.format_summary(&mut message).map_err(|error| error.to_string())?;
        }
        Err(error) => {
            use std::fmt::Write as _;
            write!(message, "\nbinary diff unavailable: {error}").map_err(|error| error.to_string())?;
        }
    }
    Err(message)
}

fn system_library(format: BinaryFormat, name: &str) -> bool {
    match format {
        BinaryFormat::MachO64 => {
            matches!(name, "/usr/lib/libSystem.B.dylib" | "/usr/lib/libobjc.A.dylib")
                || name.strip_prefix("/System/Library/Frameworks/").is_some_and(|relative| {
                    !relative.is_empty()
                        && relative.split('/').all(|part| !matches!(part, "" | "." | ".."))
                })
        }
        BinaryFormat::Elf64 => {
            matches!(name, "libc.so.6" | "libm.so.6" | "libdl.so.2" | "libpthread.so.2" | "librt.so.1" | "libgcc_s.so.1")
                || (!name.contains('/') && name.strip_prefix("ld-linux-")
                    .and_then(|tail| tail.split_once(".so."))
                    .is_some_and(|(arch, version)| !arch.is_empty() && !version.is_empty()))
        }
    }
}

fn check_release_gates(bytes: &[u8], cold: bool, alloc: Alloc<'_>) -> Result<(), String> {
    let image = parse_binary(bytes, alloc).map_err(|error| error.to_string())?;
    let image = LinearGuard::new(image, move |image: BinaryImage| image.drop_with(alloc));
    let cold_name = match image.format {
        BinaryFormat::MachO64 => "__text_cold",
        BinaryFormat::Elf64 => ".text.unlikely",
    };
    if cold && !image.sections.iter().any(|section| {
        let name = section.name.as_str();
        let name = match image.format {
            BinaryFormat::MachO64 => name.rsplit_once(',').map_or(name, |(_, tail)| tail),
            BinaryFormat::Elf64 => name,
        };
        name == cold_name && section.size > 0
    }) {
        return Err(format!("missing PGO cold section {cold_name} with nonzero size"));
    }
    for needle in ["unbuilt_stub", "__blaze_trap_stub"] {
        if let Some(name) = image.find_symbol_containing(needle) {
            return Err(format!("stub symbol {name}"));
        }
    }
    if image.has_dylib_matching("libiconv") {
        return Err("unexpected libiconv dependency".to_owned());
    }
    for lib in image.dylibs.iter() {
        if !system_library(image.format, lib.as_str()) {
            return Err(format!("unexpected dynamic library {}", lib.as_str()));
        }
    }
    match image.format {
        BinaryFormat::MachO64 if !image.integrity.code_signature_present => Err("missing Mach-O code signature".to_owned()),
        BinaryFormat::MachO64 if !image.integrity.code_signature_valid => {
            Err(match image.integrity.bad_signature_page {
                Some(page) => format!("invalid Mach-O code signature on page {page}"),
                None => "invalid Mach-O code signature".to_owned(),
            })
        }
        BinaryFormat::Elf64 if !image.integrity.build_id_present || image.integrity.uuid_or_build_id.is_empty() => {
            Err("missing ELF build ID".to_owned())
        }
        BinaryFormat::MachO64 | BinaryFormat::Elf64 => Ok(()),
    }
}

fn log_error(log: &Path, why: &str) -> String {
    let out = log.with_extension("out");
    let err = log.with_extension("err");
    let tail = (|| -> io::Result<Vec<u8>> {
        const LIMIT: u64 = 8192;
        let mut file = File::open(&err)?;
        let start = file.metadata()?.len().saturating_sub(LIMIT);
        file.seek(SeekFrom::Start(start))?;
        let mut bytes = Vec::new();
        file.take(LIMIT).read_to_end(&mut bytes)?;
        Ok(bytes)
    })();
    let tail = match tail {
        Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
        Err(error) => format!("could not read stderr: {error}"),
    };
    format!("{why}\nstdout: {}\nstderr: {}\nstderr tail:\n{tail}", out.display(), err.display())
}

fn expect_exit(ended: Ended, expected: i32, log: &Path) -> Result<(), String> {
    let why = match ended {
        Ended::Exited(run) if run.status == expected => return Ok(()),
        Ended::Exited(run) => format!("exited with status {}, expected {expected}", run.status),
        Ended::TimedOut { after } => format!("timed out after {after:?}"),
    };
    Err(log_error(log, &why))
}

fn check_fact_shim(path: &Path) -> Result<(), String> {
    let path = path_result(path, path.canonicalize())?;
    let tmp = TempDir::new("bootstrap-fact-shim-").map_err(|error| error.to_string())?;
    let log = tmp.path().join(FACT_SHIM);
    let ended = child::run_logged::<&OsStr>(&[path_arg(&path)?], tmp.path(), &[], &log, SHIM_TIMEOUT)
        .map_err(|why| log_error(&log, &why))?;
    expect_exit(ended, 127, &log).map_err(|why| format!("{}: {why}", path.display()))?;
    let err = log.with_extension("err");
    let stderr = path_result(&err, fs::read(&err))?;
    if !String::from_utf8_lossy(&stderr).contains(SHIM_REFUSAL) {
        let why = format!("{}: expected stderr to contain {SHIM_REFUSAL:?}", path.display());
        return Err(log_error(&log, &why));
    }
    Ok(())
}

fn discovered_shim(binary: &Path) -> Result<Option<PathBuf>, String> {
    let path = binary.with_file_name(FACT_SHIM);
    match path.symlink_metadata() {
        Ok(_) => Ok(Some(path)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => path_result(&path, Err(error)),
    }
}

fn gate_binary(path: &Path, bytes: &[u8], cold: bool, alloc: Alloc<'_>) -> Result<(), String> {
    check_release_gates(bytes, cold, alloc).map_err(|why| format!("{}: {why}", path.display()))
}

struct Stage {
    out: PathBuf,
    home: PathBuf,
    log: PathBuf,
}

impl Stage {
    fn create(work: &Path, name: &str, home: &str) -> Result<Self, String> {
        let out = work.join(name);
        let home = work.join(home);
        // Fresh directories are required for each build. Reusing an old artifact can hide drift.
        path_result(&out, fs::create_dir(&out))?;
        path_result(&home, fs::create_dir(&home))?;
        let log = work.join(name);
        Ok(Self { out, home, log })
    }

    fn build(&self, compiler: &Path, tree: &Path, ask: &Verify, home: &OsStr, path: &OsStr) -> Result<PathBuf, String> {
        let mut argv = vec![
            path_arg(compiler)?, "build".to_owned(), "-p".to_owned(), ask.package.clone(),
            "--bin".to_owned(), ask.bin.clone(), "--out-dir".to_owned(), path_arg(&self.out)?,
        ];
        argv.extend(ask.mode.flags().iter().map(|&flag| flag.to_owned()));
        if let Some(target) = &ask.target {
            argv.extend(["--target".to_owned(), target.clone()]);
        }
        let env = [
            ("HOME", home),
            ("PATH", path),
            ("TERM", OsStr::new("dumb")),
            ("LANG", OsStr::new("C.UTF-8")),
            (blaze_paths::env_vars::BLAZE_HOME, self.home.as_os_str()),
        ];
        let ended = child::run_logged(&argv, tree, &env, &self.log, ask.timeout)
            .map_err(|why| log_error(&self.log, &why))?;
        expect_exit(ended, 0, &self.log)?;
        let binary = self.out.join(&ask.bin);
        if !path_result(&binary, binary.symlink_metadata())?.is_file() {
            return Err(format!("{} is not a regular build artifact", binary.display()));
        }
        Ok(binary)
    }
}

fn stage_siblings(bootstrap: &Path, out: &Path) -> Result<(), String> {
    for name in ["blaze-launcher", FACT_SHIM] {
        let source = bootstrap.with_file_name(name);
        let dest = out.join(name);
        match dest.symlink_metadata() {
            Ok(_) => continue,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return path_result(&dest, Err(error)),
        }
        match fs::metadata(&source) {
            Ok(metadata) if metadata.is_file() => {
                fs::copy(&source, &dest).map_err(|error| {
                    format!("copying {} to {}: {error}", source.display(), dest.display())
                })?;
            }
            Ok(_) => return Err(format!("{} is not a regular file", source.display())),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return path_result(&source, Err(error)),
        }
    }
    Ok(())
}

fn host_target() -> Option<&'static str> {
    match (std::env::consts::ARCH, std::env::consts::OS) {
        ("aarch64", "macos") => Some("aarch64-apple-darwin"),
        ("aarch64", "linux") => Some("aarch64-unknown-linux-gnu"),
        ("x86_64", "linux") => Some("x86_64-unknown-linux-gnu"),
        ("aarch64", "windows") if cfg!(target_env = "msvc") => Some("aarch64-pc-windows-msvc"),
        ("x86_64", "windows") if cfg!(target_env = "msvc") => Some("x86_64-pc-windows-msvc"),
        _ => None,
    }
}

fn run_verify(ask: &Verify, alloc: Alloc<'_>) -> Result<(), String> {
    if let Some(target) = ask.target.as_deref() {
        if target.contains(',') {
            return Err(format!("--target {target:?} lists multiple targets; bootstrap verification requires a single native artifact"));
        }
        let host = host_target().ok_or("bootstrap verification requires a supported host target")?;
        if target != host && target != "native" {
            return Err(format!("--target {target:?} differs from host target {host}; bootstrap verification must execute Stage 2 locally"));
        }
    }
    if ask.timeout.checked_add(SHIM_TIMEOUT).and_then(|limit| Instant::now().checked_add(limit)).is_none() {
        return Err("timeout_secs exceeds the process deadline range".to_owned());
    }
    let home = std::env::var_os("HOME").ok_or("HOME must be set to locate the pinned toolchain")?;
    let path = std::env::var_os("PATH").filter(|p| !p.is_empty()).ok_or("PATH must be set for bootstrap tools")?;
    let bootstrap = path_result(&ask.blaze, ask.blaze.canonicalize())?;
    let tree = path_result(&ask.tree, ask.tree.canonicalize())?;
    path_result(&ask.work, fs::create_dir_all(&ask.work))?;
    let work = path_result(&ask.work, ask.work.canonicalize())?;
    let stage2 = Stage::create(&work, "stage2", "home-s2")?;
    let left = stage2.build(&bootstrap, &tree, ask, &home, &path)?;
    let a = read_artifact(&left)?;
    gate_binary(&left, &a.bytes, ask.gates.cold, alloc)?;
    stage_siblings(&bootstrap, &stage2.out)?;
    let stage3 = Stage::create(&work, "stage3", "home-s3")?;
    let right = stage3.build(&left, &tree, ask, &home, &path)?;
    let b = read_artifact(&right)?;
    compare_binaries(&left, &a, &right, &b, alloc)?;
    if let Some(shim) = &ask.gates.fact_shim {
        check_fact_shim(shim)?;
    } else {
        for binary in [&left, &right] {
            if let Some(shim) = discovered_shim(binary)? {
                check_fact_shim(&shim)?;
            }
        }
    }
    writeln!(io::stdout().lock(), "stage2 and stage3 are byte-identical (BLAKE3 {}) and passed release gates", Hex(&a.hash))
        .map_err(|error| error.to_string())
}

fn run_inspect(ask: &Inspect, alloc: Alloc<'_>) -> Result<(), String> {
    let artifact = read_artifact(&ask.binary)?;
    if let Some(other) = &ask.compare_with {
        let comparison = read_artifact(other)?;
        compare_binaries(&ask.binary, &artifact, other, &comparison, alloc)?;
        writeln!(io::stdout().lock(), "executables are byte-identical (BLAKE3 {})", Hex(&artifact.hash))
            .map_err(|error| error.to_string())?;
    }
    gate_binary(&ask.binary, &artifact.bytes, ask.gates.cold, alloc)?;
    if let Some(shim) = &ask.gates.fact_shim {
        check_fact_shim(shim)?;
    }
    writeln!(io::stdout().lock(), "{} passed release gates", ask.binary.display())
        .map_err(|error| error.to_string())
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let Some(json) = args.next().filter(|_| args.next().is_none()) else {
        fail(SCRIPT, "usage: bootstrap_fixpoint '<json>'");
    };
    let Some(json) = json.to_str() else {
        fail(SCRIPT, "the JSON argument must be UTF-8");
    };
    let alloc = Heap::process().alloc();
    let result = match input::parse::<Asked>(json, SCRIPT) {
        Asked::Verify(ask) => run_verify(&ask, alloc),
        Asked::Inspect(ask) => run_inspect(&ask, alloc),
        Asked::Selftest => selftest::run(alloc),
    };
    match result {
        Ok(()) => exit(0),
        Err(why) => fail(SCRIPT, &why),
    }
}

mod selftest {
    use super::{check_release_gates, compare_binaries, path_result, read_artifact};
    #[cfg(unix)]
    use super::{FACT_SHIM, SHIM_REFUSAL, check_fact_shim};
    use blaze_export::{SequentialExportRunner, sign};
    use blaze_own::{Alloc, DropWith, LinearGuard, cap};
    use blaze_script::TempDir;
    use std::{fs, io::{self, Write as _}};
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt as _;

    const TEXT: usize = 512;
    const TEXT_ADDR: u64 = 0x1_0000_0200;
    const SYMTAB: usize = TEXT + 8;
    const STRTAB: usize = SYMTAB + 16;

    fn put(bytes: &mut [u8], at: usize, field: &[u8]) -> Result<(), String> {
        let dest = bytes.get_mut(at..).and_then(|tail| tail.get_mut(..field.len()))
            .ok_or_else(|| format!("fixture field of {} bytes at {at} exceeds buffer", field.len()))?;
        dest.copy_from_slice(field);
        Ok(())
    }

    fn word(bytes: &mut [u8], at: usize, value: u32) -> Result<(), String> {
        put(bytes, at, &value.to_le_bytes())
    }

    fn wide(bytes: &mut [u8], at: usize, value: u64) -> Result<(), String> {
        put(bytes, at, &value.to_le_bytes())
    }

    fn field32(value: usize) -> Result<u32, String> {
        u32::try_from(value).map_err(|e| format!("Mach-O fixture field {value} exceeds 32 bits: {e}"))
    }

    // MH_EXECUTE with one __TEXT section and one N_SECT symbol. Each optional
    // command changes just the gate that the fixture is meant to exercise.
    fn macho(section: &str, symbol: &str, library: Option<&str>, bad_signature: bool, alloc: Alloc<'_>) -> Result<Vec<u8>, String> {
        const IDENTIFIER: &str = "bootstrap-fixture";
        let code_limit = (STRTAB + symbol.len() + 2 + 15) & !15;
        let limit = field32(code_limit)?;
        let signature_size = u32::try_from(sign::len(IDENTIFIER, u64::from(limit)))
            .map_err(|e| format!("Mach-O signature exceeds 32 bits: {e}"))?;
        let mut bytes = LinearGuard::new(cap::Vec::<u8>::new(), move |bytes| bytes.drop_with(alloc));
        with alloc = alloc { bytes.try_resize(code_limit, 0) }.map_err(|e| format!("allocating Mach-O fixture: {e:?}"))?;
        word(&mut bytes, 0, 0xfeed_facf)?;
        word(&mut bytes, 4, 0x0100_000c)?; // CPU_TYPE_ARM64
        word(&mut bytes, 12, 2)?; // MH_EXECUTE

        let segment = 32;
        word(&mut bytes, segment, 0x19)?; // LC_SEGMENT_64
        word(&mut bytes, segment + 4, 152)?;
        put(&mut bytes, segment + 8, b"__TEXT")?;
        let base = TEXT_ADDR - u64::from(field32(TEXT)?);
        wide(&mut bytes, segment + 24, base)?;
        wide(&mut bytes, segment + 32, 4096)?;
        let file_size = u64::from(field32(SYMTAB)?);
        wide(&mut bytes, segment + 48, file_size)?;
        word(&mut bytes, segment + 56, 5)?;
        word(&mut bytes, segment + 60, 5)?;
        word(&mut bytes, segment + 64, 1)?;
        let row = segment + 72;
        put(&mut bytes, row, section.as_bytes())?;
        put(&mut bytes, row + 16, b"__TEXT")?;
        wide(&mut bytes, row + 32, TEXT_ADDR)?;
        wide(&mut bytes, row + 40, 4)?;
        word(&mut bytes, row + 48, field32(TEXT)?)?;
        word(&mut bytes, row + 52, 2)?;
        word(&mut bytes, row + 64, 0x8000_0400)?;
        word(&mut bytes, TEXT, 0xd65f_03c0)?; // ret

        let sym = segment + 152;
        word(&mut bytes, sym, 2)?; // LC_SYMTAB
        word(&mut bytes, sym + 4, 24)?;
        word(&mut bytes, sym + 8, field32(SYMTAB)?)?;
        word(&mut bytes, sym + 12, 1)?;
        word(&mut bytes, sym + 16, field32(STRTAB)?)?;
        word(&mut bytes, sym + 20, field32(symbol.len() + 2)?)?;
        word(&mut bytes, SYMTAB, 1)?;
        put(&mut bytes, SYMTAB + 4, &[0x0f, 1])?; // N_SECT | N_EXT, section 1
        wide(&mut bytes, SYMTAB + 8, TEXT_ADDR)?;
        put(&mut bytes, STRTAB + 1, symbol.as_bytes())?;

        let mut command = sym + 24;
        let mut count = 2;
        if let Some(library) = library {
            let size = (24 + library.len() + 1 + 7) & !7;
            word(&mut bytes, command, 0xc)?; // LC_LOAD_DYLIB
            word(&mut bytes, command + 4, field32(size)?)?;
            word(&mut bytes, command + 8, 24)?;
            put(&mut bytes, command + 24, library.as_bytes())?;
            command += size;
            count += 1;
        }
        // __LINKEDIT contains the symbol table, strings and aligned signature.
        let linkedit_size = u64::from(limit) + u64::from(signature_size) - file_size;
        word(&mut bytes, command, 0x19)?; // LC_SEGMENT_64
        word(&mut bytes, command + 4, 72)?;
        put(&mut bytes, command + 8, b"__LINKEDIT")?;
        wide(&mut bytes, command + 24, base + 4096)?;
        wide(&mut bytes, command + 32, 4096)?;
        wide(&mut bytes, command + 40, file_size)?;
        wide(&mut bytes, command + 48, linkedit_size)?;
        word(&mut bytes, command + 56, 1)?;
        word(&mut bytes, command + 60, 1)?;
        command += 72;

        word(&mut bytes, command, 0x1d)?; // LC_CODE_SIGNATURE
        word(&mut bytes, command + 4, 16)?;
        word(&mut bytes, command + 8, limit)?;
        word(&mut bytes, command + 12, signature_size)?;
        command += 16;
        word(&mut bytes, 16, count + 2)?;
        word(&mut bytes, 20, field32(command - 32)?)?;
        // The exporter emits the SuperBlob and hashes the signed pages with SHA-256.
        let signed = with alloc = alloc {
            sign::sign_par(&mut bytes, IDENTIFIER, file_size, true, &SequentialExportRunner)
        }.map_err(|e| format!("signing Mach-O fixture: {e}"))?;
        if !signed {
            return Err("Mach-O fixture signature is not representable".to_owned());
        }
        if bad_signature {
            let first_hash = code_limit + sign::BLOB_HEADER + sign::DIRECTORY_HEADER + IDENTIFIER.len() + 1;
            *bytes.as_mut_slice().get_mut(first_hash).ok_or("Mach-O signature has no first hash")? ^= 1;
        }
        Ok(bytes.as_slice().to_vec())
    }

    // Sectionless ELF64 with a PT_NOTE containing a four-byte GNU build ID.
    fn elf(build_id: bool) -> Result<[u8; 140], String> {
        let mut bytes = [0; 140];
        put(&mut bytes, 0, b"\x7fELF\x02\x01\x01")?;
        put(&mut bytes, 16, &2u16.to_le_bytes())?; // ET_EXEC
        put(&mut bytes, 18, &183u16.to_le_bytes())?; // EM_AARCH64
        word(&mut bytes, 20, 1)?;
        wide(&mut bytes, 32, 64)?;
        put(&mut bytes, 52, &64u16.to_le_bytes())?;
        put(&mut bytes, 54, &56u16.to_le_bytes())?;
        if build_id {
            put(&mut bytes, 56, &1u16.to_le_bytes())?;
            word(&mut bytes, 64, 4)?; // PT_NOTE
            wide(&mut bytes, 72, 120)?;
            wide(&mut bytes, 96, 20)?;
            wide(&mut bytes, 104, 20)?;
            wide(&mut bytes, 112, 4)?;
            word(&mut bytes, 120, 4)?;
            word(&mut bytes, 124, 4)?;
            word(&mut bytes, 128, 3)?; // NT_GNU_BUILD_ID
            put(&mut bytes, 132, b"GNU\0")?;
            put(&mut bytes, 136, b"test")?;
        }
        Ok(bytes)
    }

    fn require_rejection<T>(result: Result<T, String>, expected: &str) -> Result<(), String> {
        match result {
            Err(error) if error.contains(expected) => Ok(()),
            Err(error) => Err(format!("expected {expected:?}, got {error:?}")),
            Ok(_) => Err(format!("accepted fixture expected to fail with {expected:?}")),
        }
    }

    pub(super) fn fixpoint(alloc: Alloc<'_>) -> Result<(), String> {
        let tmp = TempDir::new("bootstrap-fixpoint-").map_err(|error| error.to_string())?;
        let left = tmp.path().join("stage2");
        let right = tmp.path().join("stage3");
        let mut clean = macho("__text", "_main", None, false, alloc)?;
        // Cross two 64 KiB read boundaries, then end with a short read.
        clean.resize(2 * 64 * 1024 + 17, 0xa5);
        path_result(&left, fs::write(&left, &clean))?;
        path_result(&right, fs::write(&right, &clean))?;
        let a = read_artifact(&left)?;
        let b = read_artifact(&right)?;
        compare_binaries(&left, &a, &right, &b, alloc)?;
        if a.hash != blaze_blake3::hash(&clean) {
            return Err("streaming BLAKE3 disagrees with one-shot hashing".to_owned());
        }
        let mut changed = clean.clone();
        *changed.get_mut(TEXT + 1).ok_or("Mach-O fixture lacks second text byte")? ^= 1;
        path_result(&right, fs::write(&right, &changed))?;
        require_rejection(
            compare_binaries(&left, &a, &right, &read_artifact(&right)?, alloc),
            "section __TEXT,__text at +0x1 (_main)",
        )
    }

    pub(super) fn release_gates(alloc: Alloc<'_>) -> Result<(), String> {
        let clean = macho("__text", "_main", Some("/usr/lib/libSystem.B.dylib"), false, alloc)?;
        check_release_gates(&clean, false, alloc)?;
        require_rejection(check_release_gates(&clean, true, alloc), "missing PGO cold section")?;
        check_release_gates(&macho("__text_cold", "_main", None, false, alloc)?, true, alloc)?;
        for (symbol, library, bad_signature, expected) in [
            ("_main", Some("/usr/lib/libiconv.2.dylib"), false, "unexpected libiconv"),
            ("_main", Some("@rpath/libcustom.dylib"), false, "unexpected dynamic library"),
            ("__blaze_unbuilt_stub", None, false, "stub symbol __blaze_unbuilt_stub"),
            ("__blaze_trap_stub", None, false, "stub symbol __blaze_trap_stub"),
            ("_main", None, true, "invalid Mach-O code signature on page 0"),
        ] {
            let bytes = macho("__text", symbol, library, bad_signature, alloc)?;
            require_rejection(check_release_gates(&bytes, false, alloc), expected)?;
        }
        check_release_gates(&elf(true)?, false, alloc)?;
        require_rejection(check_release_gates(&elf(false)?, false, alloc), "missing ELF build ID")
    }

    #[cfg(unix)]
    pub(super) fn fact_shim() -> Result<(), String> {
        let tmp = TempDir::new("bootstrap-shim-fixture-").map_err(|error| error.to_string())?;
        let shim = tmp.path().join(FACT_SHIM);
        let refusal = format!("#!/bin/sh\n[ -z \"${{BLAZE_FACT_SHIM_RUN+x}}\" ] || exit 99\nprintf '%s\\n' \"{SHIM_REFUSAL}\" >&2\n");
        path_result(&shim, fs::write(&shim, format!("{refusal}exit 127\n")))?;
        path_result(&shim, fs::set_permissions(&shim, fs::Permissions::from_mode(0o700)))?;
        check_fact_shim(&shim)?;
        path_result(&shim, fs::write(&shim, b"#!/bin/sh\nexit 127\n"))?;
        require_rejection(check_fact_shim(&shim), SHIM_REFUSAL)?;
        path_result(&shim, fs::write(&shim, format!("{refusal}exit 0\n")))?;
        require_rejection(check_fact_shim(&shim), "exited with status 0, expected 127")
    }

    pub(super) fn run(alloc: Alloc<'_>) -> Result<(), String> {
        fixpoint(alloc)?;
        release_gates(alloc)?;
        #[cfg(unix)]
        fact_shim()?;
        writeln!(io::stdout().lock(), "bootstrap fixpoint selftest passed").map_err(|error| error.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::{Asked, input, selftest};

    #[track_caller]
    fn must_ok(result: Result<(), String>) {
        if let Err(error) = result {
            panic!("bootstrap selftest failed: {error}");
        }
    }

    #[test]
    fn streamed_hash_and_byte_diff() {
        must_ok(selftest::fixpoint(blaze_own::testing::heap().alloc()));
    }

    #[test]
    fn binary_release_gates() {
        must_ok(selftest::release_gates(blaze_own::testing::heap().alloc()));
    }

    #[cfg(unix)]
    #[test]
    fn fact_shim_must_refuse() {
        must_ok(selftest::fact_shim());
    }

    #[test]
    fn input_is_command_specific() {
        let parse = |text| input::read(text).and_then(|value| input::of::<Asked>(&value, ""));
        assert!(matches!(parse(r#"{"blaze":"stage1","work":"out"}"#), Ok(Asked::Verify(_))));
        assert!(matches!(parse(r#"{"command":"inspect","binary":"stage2"}"#), Ok(Asked::Inspect(_))));
        assert!(matches!(parse(r#"{"command":"selftest"}"#), Ok(Asked::Selftest)));
        for bad in [
            r#"{"command":"selftest","binary":"stage2"}"#,
            r#"{"command":"inspect"}"#,
            r#"{"blaze":"stage1","work":"out","bin":"../blaze"}"#,
            r#"{"blaze":"stage1","work":"out","timeout_secs":0}"#,
            r#"{"blaze":"stage1","work":"out","build_mode":"jit"}"#,
        ] {
            assert!(parse(bad).is_err(), "accepted {bad}");
        }
    }
}
