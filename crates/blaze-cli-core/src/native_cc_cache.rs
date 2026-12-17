//! Verified caching for the native C task runner's object, archive, and path-set records.
//!
//! A BZCC01 record contains payload bytes followed by a fixed footer containing the magic
//! and BLAKE3(request key || payload). Task records come from the runner's verified CStore keys.

use core::sync::atomic::{AtomicU64, Ordering};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};

pub const CC_OBJECTS_ROOT: &str = "cc-objects";
const MAGIC: &[u8; 6] = b"BZCC01";
const FOOTER_LEN: u64 = 38;
const PREFIX_MAPS: [&str; 3] = ["-ffile-prefix-map", "-fdebug-prefix-map", "-fmacro-prefix-map"];
const PATH_OPTIONS: [&str; 4] = ["-isystem", "-iquote", "-include", "-I"];
const OUTPUT_OPTIONS: [&str; 4] = ["-o", "-MF", "-MT", "-MQ"];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CcCachePlant {
    #[default]
    None,
    #[cfg(test)]
    SkipPathNormalization,
    #[cfg(test)]
    SkipCompilerIdInKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcArtifactKind {
    Object,
    Archive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CcObjectKey(pub [u8; 32]);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CcObjectKey>() == 32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcBypassReason {
    UnknownProgram,
    PreprocessOnly,
    DependencyOnly,
    NotObjectCompile,
    StandardInput,
    UnsupportedFlag,
    InvalidArgument,
    MultipleInputs,
    MissingInputOrOutput,
    UnsupportedArchiveOperation,
}

#[derive(Debug)]
#[must_use]
pub enum Cacheability {
    Cacheable(NormalizedCcRequest),
    Bypass(CcBypassReason),
}

#[derive(Clone, Copy)]
pub struct CcRoots<'a> {
    pub worktree_root: &'a Path,
    pub target_dir: &'a Path,
    pub cwd: &'a Path,
}

#[derive(Debug)]
pub struct NormalizedCcRequest {
    kind: CcArtifactKind,
    output: PathBuf,
    inputs: Vec<PathBuf>,
    emits_dependencies: bool,
}

impl NormalizedCcRequest {
    pub fn kind(&self) -> CcArtifactKind {
        self.kind
    }

    pub fn output(&self) -> &Path {
        &self.output
    }

    /// Ordered source or archive member paths, resolved against the original working directory.
    pub fn inputs(&self) -> &[PathBuf] {
        &self.inputs
    }

    /// A hit also requires the caller to reproduce any dependency-file side effect.
    pub fn emits_dependencies(&self) -> bool {
        self.emits_dependencies
    }
}

/// Interpret an argv from build.rs. Archive requests are cacheable only when executed against
/// a fresh output. The caller must bypass archive updates that depend on an existing archive.
pub fn normalize_cc_request(
    program: &str,
    args: &[&str],
    roots: CcRoots<'_>,
    plant: CcCachePlant,
) -> Cacheability {
    match normalize(program, args, roots, plant) {
        Ok(request) => Cacheability::Cacheable(request),
        Err(reason) => Cacheability::Bypass(reason),
    }
}

fn normalize(
    program: &str,
    args: &[&str],
    roots: CcRoots<'_>,
    plant: CcCachePlant,
) -> Result<NormalizedCcRequest, CcBypassReason> {
    use CcBypassReason as Why;

    let program =
        Path::new(program).file_name().and_then(|name| name.to_str()).ok_or(Why::UnknownProgram)?;
    let driver = program.strip_suffix(".exe").unwrap_or(program);
    let archive = match driver {
        "cc" | "gcc" | "clang" | "c++" | "g++" | "clang++" => false,
        "ar" | "llvm-ar" => true,
        _ => return Err(Why::UnknownProgram),
    };
    for path in [roots.worktree_root, roots.target_dir, roots.cwd] {
        if !path.is_absolute()
            || path.parent().is_none()
            || path.to_str().map_or(true, |text| text.contains(['=', '\0']))
            || has_parent_component(path)
        {
            return Err(Why::InvalidArgument);
        }
    }
    if roots.target_dir == roots.worktree_root
        || roots.worktree_root.starts_with(roots.target_dir)
        || args.iter().any(|arg| arg.is_empty() || arg.contains('\0'))
    {
        return Err(Why::InvalidArgument);
    }

    if archive {
        let [op, output, first, rest @ ..] = args else {
            return Err(Why::MissingInputOrOutput);
        };
        let operation = op.strip_prefix('-').unwrap_or(op);
        if !operation.chars().all(|c| matches!(c, 'q' | 'r' | 'c' | 's' | 'D'))
            || operation.chars().filter(|&c| matches!(c, 'q' | 'r')).count() != 1
        {
            return Err(Why::UnsupportedArchiveOperation);
        }
        output_path(output)?;
        let mut inputs = Vec::new();
        for arg in std::iter::once(first).chain(rest) {
            output_path(arg)?;
            inputs.push(roots.cwd.join(arg));
        }
        return Ok(NormalizedCcRequest {
            kind: CcArtifactKind::Archive,
            output: roots.cwd.join(output),
            inputs,
            emits_dependencies: false,
        });
    }

    let mut compile_only = false;
    let mut emits_dependencies = false;
    let mut output = None;
    let mut source = None;
    let mut options = true;
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        if arg == "-" {
            return Err(Why::StandardInput);
        }
        if arg.starts_with('@') {
            return Err(Why::UnsupportedFlag);
        }
        if !options || !arg.starts_with('-') {
            output_path(arg)?;
            if source.replace(roots.cwd.join(arg)).is_some() {
                return Err(Why::MultipleInputs);
            }
            continue;
        }
        match arg {
            "--" => {
                options = false;
            }
            "-c" => {
                compile_only = true;
            }
            "-E" => return Err(Why::PreprocessOnly),
            "-M" | "-MM" => return Err(Why::DependencyOnly),
            "-S" | "-fsyntax-only" => return Err(Why::NotObjectCompile),
            "-MD" | "-MMD" | "-MP" | "-MG" => {
                emits_dependencies = true;
            }
            _ if OUTPUT_OPTIONS.contains(&arg) => {
                let value = output_path(args.next().ok_or(Why::InvalidArgument)?)?;
                if arg == "-o" {
                    if output.replace(roots.cwd.join(value)).is_some() {
                        return Err(Why::InvalidArgument);
                    }
                } else {
                    emits_dependencies = true;
                }
            }
            _ if let Some(value) = arg.strip_prefix("-o") => {
                let value = output_path(value)?;
                if !Path::new(value).is_absolute() {
                    return Err(Why::UnsupportedFlag);
                }
                if output.replace(roots.cwd.join(value)).is_some() {
                    return Err(Why::InvalidArgument);
                }
            }
            _ if let Some((_, value)) = arg.split_once('=').filter(|(flag, _)| PREFIX_MAPS.contains(flag)) => {
                // The C task's canonical guest argv keys each complete map in compiler order.
                let (from, _) = value.split_once('=').ok_or(Why::InvalidArgument)?;
                let source = Path::new(output_path(from)?);
                if !mapped_prefix(source, roots, plant) {
                    return Err(Why::UnsupportedFlag);
                }
            }
            _ if let Some(flag) = PATH_OPTIONS.iter().copied().find(|f| arg.starts_with(*f)) => {
                let suffix = arg.strip_prefix(flag).ok_or(Why::InvalidArgument)?;
                let value = if suffix.is_empty() {
                    args.next().ok_or(Why::InvalidArgument)?
                } else {
                    suffix
                };
                // Longer switches such as -include-pch and -isystem-after are separate features.
                output_path(value)?;
            }
            "-D" | "-U" | "-x" | "-target" | "--target" | "-arch" => {
                let value = args.next().ok_or(Why::InvalidArgument)?;
                if value.starts_with(['-', '@']) {
                    return Err(Why::UnsupportedFlag);
                }
            }
            _ if admitted_flag(arg) => {}
            _ => return Err(Why::UnsupportedFlag),
        }
    }
    if !compile_only {
        return Err(Why::NotObjectCompile);
    }
    let (Some(source), Some(output)) = (source, output) else {
        return Err(Why::MissingInputOrOutput);
    };
    Ok(NormalizedCcRequest {
        kind: CcArtifactKind::Object,
        output,
        inputs: vec![source],
        emits_dependencies,
    })
}

fn output_path(value: &str) -> Result<&str, CcBypassReason> {
    let path = Path::new(value);
    if value.is_empty() || value.starts_with(['-', '@']) {
        Err(CcBypassReason::UnsupportedFlag)
    } else if has_ambiguous_anchor(path) || has_parent_component(path) {
        Err(CcBypassReason::InvalidArgument)
    } else {
        Ok(value)
    }
}

fn admitted_flag(arg: &str) -> bool {
    if ["-march=", "-mcpu=", "-mtune="].iter().any(|prefix| {
        arg.strip_prefix(*prefix).map_or(false, |cpu| cpu.split('+').next() == Some("native"))
    }) {
        return false;
    }
    matches!(
        arg,
        "-O" | "-O0"
            | "-O1"
            | "-O2"
            | "-O3"
            | "-Os"
            | "-Oz"
            | "-Og"
            | "-Ofast"
            | "-g"
            | "-g0"
            | "-g1"
            | "-g2"
            | "-g3"
            | "-gline-tables-only"
            | "-ggdb"
            | "-pipe"
            | "-pthread"
            | "-pedantic"
            | "-pedantic-errors"
            | "-w"
            | "-fPIC"
            | "-fpic"
            | "-fPIE"
            | "-fpie"
            | "-fno-pic"
            | "-fno-pie"
            | "-ffunction-sections"
            | "-fdata-sections"
            | "-fno-common"
            | "-fcommon"
            | "-fno-exceptions"
            | "-fexceptions"
            | "-fno-rtti"
            | "-frtti"
            | "-fno-strict-aliasing"
            | "-fstrict-aliasing"
            | "-fwrapv"
            | "-fno-builtin"
            | "-fno-omit-frame-pointer"
            | "-fomit-frame-pointer"
            | "-fno-ident"
            | "-fstack-protector"
            | "-fstack-protector-strong"
            | "-fno-stack-protector"
            | "-fno-asynchronous-unwind-tables"
            | "-fasynchronous-unwind-tables"
            | "-fno-unwind-tables"
            | "-funwind-tables"
            | "-fno-integrated-as"
            | "-m32"
            | "-m64"
            | "-msse2"
            | "-mssse3"
            | "-msse4.1"
            | "-msse4.2"
            | "-mavx"
            | "-mavx2"
            | "-maes"
            | "-mpclmul"
            | "-mbmi"
            | "-mbmi2"
            | "-msha"
            | "-mno-red-zone"
    ) || [
        "-std=",
        "-fvisibility=",
        "-march=",
        "-mcpu=",
        "-mtune=",
        "-mabi=",
        "-mmacosx-version-min=",
        "--target=",
    ]
    .iter()
    .any(|prefix| arg.starts_with(*prefix))
        || arg.starts_with("-D")
        || arg.starts_with("-U")
        || (arg.starts_with("-W")
            && !matches!(arg, "-Wa" | "-Wp" | "-Wl")
            && !["-Wa,", "-Wp,", "-Wl,"].iter().any(|prefix| arg.starts_with(*prefix)))
}

fn mapped_prefix(path: &Path, roots: CcRoots<'_>, plant: CcCachePlant) -> bool {
    let map_roots = match plant {
        CcCachePlant::None => true,
        #[cfg(test)]
        CcCachePlant::SkipPathNormalization => false,
        #[cfg(test)]
        CcCachePlant::SkipCompilerIdInKey => true,
    };
    map_roots
        && path.is_absolute()
        && (path.starts_with(roots.target_dir) || path.starts_with(roots.worktree_root))
}

fn has_parent_component(path: &Path) -> bool {
    path.components().any(|part| matches!(part, Component::ParentDir))
}

fn has_ambiguous_anchor(path: &Path) -> bool {
    !path.is_absolute()
        && (path.has_root() || matches!(path.components().next(), Some(Component::Prefix(_))))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CcCacheStats {
    pub hits: u64,
    pub misses: u64,
    pub bypasses: u64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CcCacheStats>() == 24);

static HITS: AtomicU64 = AtomicU64::new(0);
static MISSES: AtomicU64 = AtomicU64::new(0);
static BYPASSES: AtomicU64 = AtomicU64::new(0);
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

pub fn snapshot_telemetry() -> CcCacheStats {
    CcCacheStats {
        hits: HITS.load(Ordering::Relaxed),
        misses: MISSES.load(Ordering::Relaxed),
        bypasses: BYPASSES.load(Ordering::Relaxed),
    }
}

pub fn record_bypass() {
    BYPASSES.fetch_add(1, Ordering::Relaxed);
}

pub fn cc_object_rel_path(key: CcObjectKey) -> PathBuf {
    let mut encoded = [0; 64];
    let hex = blaze_hex::encode_array_str(&key.0, &mut encoded);
    Path::new(CC_OBJECTS_ROOT).join(&hex[..2]).join(format!("{hex}.bzcc"))
}

pub struct OsCcCache {
    store_root: PathBuf,
}

impl OsCcCache {
    pub fn new(store_root: PathBuf) -> Self {
        Self { store_root }
    }

    /// Publish an artifact from a successful subprocess. The caller owns coverage of secondary
    /// outputs and diagnostics. The record's checksum covers both the request key and the bytes.
    #[cfg(test)]
    pub fn store(&self, key: CcObjectKey, output: &Path) -> io::Result<()> {
        self.publish(key, &mut File::open(output)?)
    }

    pub fn store_bytes(&self, key: CcObjectKey, mut payload: &[u8]) -> io::Result<()> {
        self.publish(key, &mut payload)
    }

    fn publish(&self, key: CcObjectKey, source: &mut impl Read) -> io::Result<()> {
        let path = self.store_root.join(cc_object_rel_path(key));
        let parent = path.parent().ok_or_else(invalid_path)?;
        fs::create_dir_all(parent)?;
        let stage = Stage::new(parent)?;
        let staged = stage.file();
        let mut record = File::create(&staged)?;
        let checksum = transfer(key, source, &mut record)?;
        record.write_all(MAGIC)?;
        record.write_all(&checksum)?;
        record.sync_all()?;
        drop(record);
        fs::rename(staged, path)
    }

    fn open_record(path: &Path) -> io::Result<Option<(File, u64, [u8; 32])>> {
        let mut options = OpenOptions::new();
        options.read(true);
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            use blaze_sys::posix::io::OpenFlags;
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(i32::from_ne_bytes((OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits().to_ne_bytes()));
        }
        let mut record = match options.open(path) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                MISSES.fetch_add(1, Ordering::Relaxed);
                return Ok(None);
            }
            Err(error) => return Err(error),
        };
        let metadata = record.metadata()?;
        if !metadata.is_file() {
            return Err(bad_record());
        }
        let payload_len = metadata.len().checked_sub(FOOTER_LEN).ok_or_else(bad_record)?;
        record.seek(SeekFrom::Start(payload_len))?;
        let mut magic = [0; MAGIC.len()];
        let mut checksum = [0; 32];
        record.read_exact(&mut magic)?;
        record.read_exact(&mut checksum)?;
        if &magic != MAGIC {
            return Err(bad_record());
        }
        record.seek(SeekFrom::Start(0))?;
        Ok(Some((record, payload_len, checksum)))
    }

    pub fn load_bytes(&self, key: CcObjectKey) -> io::Result<Option<Vec<u8>>> {
        let path = self.store_root.join(cc_object_rel_path(key));
        let Some((record, payload_len, checksum)) = Self::open_record(&path)? else {
            return Ok(None);
        };
        let mut payload = Vec::new();
        let actual = transfer(key, &mut record.take(payload_len), &mut payload)?;
        if actual != checksum || bstd::int::Cast::<usize, u64>::widen(payload.len()) != payload_len {
            return Err(bad_record());
        }
        HITS.fetch_add(1, Ordering::Relaxed);
        Ok(Some(payload))
    }

    /// Verify a cached artifact and atomically materialize it. An absent record leaves output
    /// untouched. A corrupt record returns an error and never replaces an existing output.
    #[cfg(test)]
    pub fn materialize(&self, key: CcObjectKey, output: &Path) -> io::Result<bool> {
        let record_path = self.store_root.join(cc_object_rel_path(key));
        let Some((record, payload_len, checksum)) = Self::open_record(&record_path)? else {
            return Ok(false);
        };

        let stage = Stage::new(output.parent().ok_or_else(invalid_path)?)?;
        let staged = stage.file();
        let (mut object, cloned) = clone_stage(&record_path, &record, &staged)?;
        let actual = if cloned {
            object.set_len(payload_len)?;
            transfer(key, &mut object, &mut io::sink())?
        } else {
            transfer(key, &mut record.take(payload_len), &mut object)?
        };
        if actual != checksum || object.metadata()?.len() != payload_len {
            return Err(bad_record());
        }
        object.sync_all()?;
        drop(object);
        fs::rename(staged, output)?;
        HITS.fetch_add(1, Ordering::Relaxed);
        Ok(true)
    }
}

fn transfer(
    key: CcObjectKey,
    source: &mut impl Read,
    output: &mut impl Write,
) -> io::Result<[u8; 32]> {
    let mut hash = blaze_blake3::Hasher::new();
    hash.update(&key.0);
    let mut buffer = [0; 64 * 1024];
    loop {
        let count = source.read(&mut buffer)?;
        if count == 0 {
            return Ok(hash.finalize());
        }
        let bytes = &buffer[..count];
        hash.update(bytes);
        output.write_all(bytes)?;
    }
}

fn bad_record() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid BZCC01 artifact record")
}

fn invalid_path() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, "invalid native artifact path")
}

struct Stage(PathBuf);

impl Stage {
    fn new(parent: &Path) -> io::Result<Self> {
        for _ in 0..16 {
            let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(".blaze-cc-{}-{id}", std::process::id()));
            let builder = fs::DirBuilder::new();
            #[cfg(unix)]
            let builder = {
                use std::os::unix::fs::DirBuilderExt;
                let mut builder = builder;
                builder.mode(0o700);
                builder
            };
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(io::ErrorKind::AlreadyExists, "native artifact staging names occupied"))
    }

    fn file(&self) -> PathBuf {
        self.0.join("object")
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        let _ = fs::remove_file(self.file());
        let _ = fs::remove_dir(&self.0);
    }
}

#[cfg(test)]
fn clone_stage(source_path: &Path, source: &File, staged: &Path) -> io::Result<(File, bool)> {
    #[cfg(target_os = "macos")]
    {
        use blaze_sys::{Errno, Path as SysPath};
        use std::{ffi::CString, os::unix::ffi::OsStrExt};

        let from = CString::new(source_path.as_os_str().as_bytes()).map_err(|_| invalid_path())?;
        let to = CString::new(staged.as_os_str().as_bytes()).map_err(|_| invalid_path())?;
        match blaze_sys::posix::proc::clone_file(
            SysPath::new(from.as_c_str()),
            SysPath::new(to.as_c_str()),
        ) {
            Ok(()) => return Ok((OpenOptions::new().read(true).write(true).open(staged)?, true)),
            Err(Errno::XDev | Errno::NotSup | Errno::OpNotSupp) => {}
            Err(error) => return Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
        }
    }
    #[cfg(target_os = "linux")]
    {
        use blaze_sys::{Errno, Fd};
        use std::os::fd::AsRawFd;

        let _ = source_path;
        let dest = OpenOptions::new().read(true).write(true).create_new(true).open(staged)?;
        match blaze_sys::linux::ficlone(Fd::new(dest.as_raw_fd()), Fd::new(source.as_raw_fd())) {
            Ok(()) => Ok((dest, true)),
            Err(Errno::XDev | Errno::OpNotSupp | Errno::Inval | Errno::NoTty) => {
                dest.set_len(0)?;
                Ok((dest, false))
            }
            Err(error) => Err(io::Error::from_raw_os_error(i32::from(error.raw()))),
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (source_path, source);
        Ok((OpenOptions::new().write(true).create_new(true).open(staged)?, false))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CC_OBJECTS_ROOT, Cacheability, CcCachePlant, CcObjectKey, CcRoots, OsCcCache, Stage,
        cc_object_rel_path, normalize_cc_request,
    };
    use std::path::Path;
    use std::{fs, io};
    use blaze_build_script::c_tasks::{
        CcKeyPlant, CompilerKind, GuestRoots, Request, Toolchain, pre_key, pre_key_planted, read,
        rooted,
    };
    use blaze_own::planted::Plant;
    use blaze_sim::{Broke, Config, Tape};

    fn request(root: &str, unit: &str, plant: CcCachePlant) -> Option<String> {
        let target = format!("{root}/target");
        let source = format!("{root}/{unit}");
        let headers = format!("{root}/headers");
        let generated = format!("{target}/out/generated");
        let output = format!("{target}/out/unit.o");
        let remap_source = format!("-ffile-prefix-map={root}=/blaze-src");
        let remap_target = format!("-ffile-prefix-map={target}=/blaze-target");
        let roots = CcRoots {
            worktree_root: Path::new(root),
            target_dir: Path::new(&target),
            cwd: Path::new(root),
        };
        let Cacheability::Cacheable(request) = normalize_cc_request(
            "/usr/bin/clang",
            &[
                "-c",
                &source,
                "-I",
                &headers,
                "-isystem",
                &generated,
                &remap_source,
                &remap_target,
                "-O2",
                "-o",
                &output,
            ],
            roots,
            plant,
        ) else {
            return None;
        };
        let relative =
            request.inputs().first()?.strip_prefix(roots.worktree_root).ok()?.to_str()?;
        let mut recorded = String::new();
        rooted(
            &["clang", "-c", relative, "-O2", "-o", "/target/out/unit.o"],
            blaze_expand::seen::PACKAGE_ROOT,
            &mut recorded,
        )
        .ok()?;
        Some(recorded)
    }

    fn object_pre_key(
        recorded: &str,
        compiler: [u8; 32],
        source_digest: [u8; 32],
        plant: CcCachePlant,
    ) -> Result<CcObjectKey, Broke> {
        let alloc = blaze_own::Erased::new(std::alloc::Global);
        let roots = GuestRoots {
            package: blaze_expand::seen::PACKAGE_ROOT,
            out: "/target/out",
            builds: "/target/debug/build",
            deps: "/deps",
            sysroot: "/sysroot",
        };
        let Request::Object(unit) =
            read(0, 0, recorded, &roots, alloc.handle())
                .map_err(|e| Broke::Harness(format!("native request: {e:?}")))?
        else {
            return Err(Broke::Harness("expected an object compile".into()));
        };
        let toolchain = Toolchain {
            kind: CompilerKind::ShelfClang,
            compiler,
            sdk: b"test SDK",
            target: "aarch64-apple-darwin",
        };
        let key = if plant == CcCachePlant::SkipCompilerIdInKey {
            pre_key_planted(
                &unit,
                source_digest,
                &toolchain,
                Plant(CcKeyPlant::SkipCompilerIdInKey),
            )
        } else {
            pre_key(&unit, source_digest, &toolchain)
        };
        Ok(CcObjectKey(key.0))
    }

    fn cache_history(tape: &Tape, plant: CcCachePlant) -> Result<(), Broke> {
        let units = ["sqlite3.c", "crypto/aes.c", "skia/codec.c", "zstd/lib/common/entropy.c"];
        let unit = units[tape.index(units.len(), "native compilation unit")];
        let compiler = [u8::try_from(tape.below(256, "compiler identity"))
            .map_err(|e| Broke::Harness(format!("byte sample: {e}")))?; 32];
        let mut new_compiler = compiler;
        new_compiler[tape.index(32, "changed compiler byte")] ^= 1;
        let source = [u8::try_from(tape.below(256, "preprocessed byte"))
            .map_err(|e| Broke::Harness(format!("byte sample: {e}")))?; 32];
        let mut changed_source = source;
        changed_source[tape.index(32, "changed source byte")] ^= 1;
        let drive = if cfg!(windows) { "C:" } else { "" };
        const MISSED: &str = "equivalent worktrees missed the native object cache";
        let first = request(&format!("{drive}/worktrees/agent-a"), unit, plant)
            .ok_or_else(|| Broke::oracle(MISSED))?;
        let second = request(&format!("{drive}/worktrees/agent-b"), unit, plant)
            .ok_or_else(|| Broke::oracle(MISSED))?;
        let seed_key = object_pre_key(&first, compiler, source, plant)?;
        if object_pre_key(&second, compiler, source, plant)? != seed_key {
            return Err(Broke::oracle(MISSED));
        }
        if object_pre_key(&second, new_compiler, source, plant)? == seed_key {
            return Err(Broke::Oracle("a changed compiler reused a native object".into()));
        }
        if object_pre_key(&second, compiler, changed_source, plant)? == seed_key {
            return Err(Broke::Oracle("a changed source reused a native object".into()));
        }
        Ok(())
    }

    #[test]
    fn equivalent_worktrees_share_only_the_same_native_compilation() {
        blaze_sim::check(Config::cases(24), |tape| cache_history(tape, CcCachePlant::None));
    }

    #[test]
    fn the_oracle_catches_skip_path_normalization() {
        blaze_sim::control(
            Config::cases(24),
            CcCachePlant::None,
            CcCachePlant::SkipPathNormalization,
            "equivalent worktrees missed",
            cache_history,
        );
    }

    #[test]
    fn the_oracle_catches_skip_compiler_id_in_key() {
        blaze_sim::control(
            Config::cases(24),
            CcCachePlant::None,
            CcCachePlant::SkipCompilerIdInKey,
            "a changed compiler reused",
            cache_history,
        );
    }

    #[test]
    fn corrupt_native_record_keeps_the_existing_output() -> io::Result<()> {
        let stage = Stage::new(&std::env::temp_dir())?;
        let output = stage.file();
        let cache = OsCcCache::new(stage.0.clone());
        let key = CcObjectKey([1; 32]);
        let record = stage.0.join(cc_object_rel_path(key));
        fs::write(&output, b"compiled bytes")?;
        cache.store(key, &output)?;
        fs::remove_file(&output)?;
        assert!(cache.materialize(key, &output)?);
        assert_eq!(fs::read(&output)?.as_slice(), b"compiled bytes");

        let mut bytes = fs::read(&record)?;
        bytes[0] ^= 1;
        fs::write(&record, bytes)?;
        assert_eq!(
            cache.materialize(key, &output).map_err(|err| err.kind()),
            Err(io::ErrorKind::InvalidData),
        );
        assert_eq!(fs::read(&output)?.as_slice(), b"compiled bytes");
        fs::remove_dir_all(stage.0.join(CC_OBJECTS_ROOT))?;
        Ok(())
    }
}
