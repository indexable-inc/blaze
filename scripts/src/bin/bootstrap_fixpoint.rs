//! Bootstrap with --work DIR [--from latest|REF] or audit the full chain with --from-scratch.
//! A prior tag builds one bundle. Scratch publication requires all HC13 promotion gates.
//! `{"command":"hc13","work":"/absolute/fresh/directory"}` builds through Stage 4,
//! archives cold profiles for Stages 2–4, runs smoke and writes a promotion receipt. A skipped
//! smoke leaves the result ineligible for promotion. Keep work outside the checkout.
//! Promotion requires fresh profiles, the complete chain and a comparable baseline.
//! Only the latter two can be waived via allow_external_stages and allow_missing_baseline.
//! For verify, timeout_secs measures continuous inactivity across the build tree.
//! Inside work, use the default receipt name or a file under receipts/.
//! HC13 passes a .blzpgo profile to both bundle builds and records its digest.
#![forbid(unsafe_code)]

use std::{
    ffi::OsStr,
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Component, Path, PathBuf},
    process::Command,
    time::{Duration, SystemTime},
};

use blaze_blake3::Hasher;
use self::perf::BaselineStatus;
use blaze_export::linker_diff::{BinaryFormat, BinaryImage, DiffReport, diff_binaries, parse_binary};
use blaze_export::pe;
use blaze_hex::Hex;
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
use blaze_script::{
    TempDir,
    child::{self, Ended},
    exit, fail,
    input::{self, Fields, Input, InputError},
    json,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/file_chunks.rs"]
mod file_chunks;
#[cfg(windows)]
#[path = "shared/pinned_toolchain.rs"]
mod pinned_toolchain;

const SCRIPT: &str = "bootstrap_fixpoint";
const FACT_SHIM: &str = blaze_paths::FACT_SHIM_BIN;
const SHIM_REFUSAL: &str = "started outside blaze's native runner";
const SHIM_TIMEOUT: Duration = Duration::from_secs(10);

mod tag_store {
    use super::{VerifiedBuild, Fields, File, Hex, Input, InputError, Path, PathBuf, SystemTime,
        Hasher, Read, Write, atomic, file_chunks, fs, hc13_digest, input, io, json, path_result};
    use blaze_paths::{BLAZE_BIN, FACT_SHIM_BIN, LAUNCHER_BIN, env_vars, home};

    const MAX_INDEX_BYTES: usize = 256 << 20;
    const SCHEMA: &str = "blaze-bootstrap-tags/v1";

    pub(super) fn default_store() -> Result<PathBuf, String> {
        let var = |key: &str| std::env::var_os(key).filter(|v| !v.is_empty()).map(PathBuf::from);
        if let Some(root) = var(env_vars::BLAZE_HOME) {
            return Ok(root.join(home::names::STORE));
        }
        var(env_vars::HOME).or_else(|| var(env_vars::USERPROFILE))
            .map(|root| root.join(home::STORE))
            .ok_or_else(|| "set BLAZE_HOME, HOME, USERPROFILE or --store".into())
    }

    fn validate_name(s: &str, field: &str) -> Result<(), InputError> {
        if s.is_empty() || s.chars().any(|c| c.is_whitespace() || c.is_control()) {
            return Err(InputError(format!("invalid {field} {s:?}")));
        }
        Ok(())
    }

    pub(super) fn validate_version(version: &str) -> Result<(), InputError> {
        if version == "0.0.0" {
            return Err(InputError("invalid bootstrap version 0.0.0".into()));
        }
        validate_name(version, "version")
    }

    fn lower_hex(s: &str) -> bool {
        s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    }

    pub(super) fn git_id(s: &str) -> bool {
        matches!(s.len(), 40 | 64) && lower_hex(s)
    }

    fn digest(fields: &Fields<'_>, name: &str) -> Result<Option<String>, InputError> {
        if fields.get(name).is_none() {
            return Err(InputError(format!("missing {}", fields.at(name))));
        }
        let value = fields.str_or_null(name)?;
        if value.as_ref().is_some_and(|s| s.len() != 64 || !lower_hex(s)) {
            return Err(InputError(format!("invalid {}", fields.at(name))));
        }
        Ok(value)
    }

    fn required_digest(fields: &Fields<'_>, name: &str) -> Result<String, InputError> {
        digest(fields, name)?.ok_or_else(|| InputError(format!("null {}", fields.at(name))))
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub(super) enum BootstrapSelector {
        Latest,
        Ref(String),
    }

    impl BootstrapSelector {
        pub(super) fn parse(value: &str) -> Result<Self, InputError> {
            validate_name(value, "bootstrap selector")?;
            Ok(if value == "latest" { Self::Latest } else { Self::Ref(value.into()) })
        }

        pub(super) fn name(&self) -> &str {
            match self {
                Self::Latest => "latest",
                Self::Ref(value) => value,
            }
        }
    }

    #[derive(Clone, PartialEq, Eq)]
    pub(super) enum BootstrapProvenance {
        FromScratch,
        FromPrior { parent_digest: String },
    }

    impl Input for BootstrapProvenance {
        const FIELDS: &'static [&'static str] = &["kind", "parent_digest"];

        fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
            match f.str("kind", None)?.as_str() {
                "from_scratch" if f.get("parent_digest").is_none() => Ok(Self::FromScratch),
                "from_prior" => Ok(Self::FromPrior { parent_digest: required_digest(f, "parent_digest")? }),
                kind => Err(InputError(format!("invalid bootstrap provenance {kind}"))),
            }
        }
    }

    #[derive(Clone)]
    pub(super) struct TaggedBootstrapBin {
        version: String,
        git_commit: String,
        git_commit_short: String,
        tree_digest: String,
        pub(super) binary_digest: String,
        launcher_digest: Option<String>,
        fact_shim_digest: Option<String>,
        target_triple: String,
        provenance: BootstrapProvenance,
        pub(super) published_at_epoch_s: u64,
    }

    impl Input for TaggedBootstrapBin {
        const FIELDS: &'static [&'static str] = &[
            "version", "git_commit", "git_commit_short", "tree_digest", "binary_digest",
            "launcher_digest", "fact_shim_digest", "target_triple", "provenance", "published_at_epoch_s",
        ];

        fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
            let git_commit = f.str("git_commit", None)?;
            let git_commit_short = f.str("git_commit_short", None)?;
            if !git_id(&git_commit) || !(7..=16).contains(&git_commit_short.len())
                || !git_commit.starts_with(&git_commit_short)
            {
                return Err(InputError("invalid bootstrap git commit or short prefix".into()));
            }
            let version = f.str("version", None)?;
            let target_triple = f.str("target_triple", None)?;
            validate_version(&version)?;
            validate_name(&target_triple, "target_triple")?;
            Ok(Self {
                version, git_commit, git_commit_short, target_triple,
                binary_digest: required_digest(f, "binary_digest")?,
                tree_digest: required_digest(f, "tree_digest")?,
                launcher_digest: digest(f, "launcher_digest")?,
                fact_shim_digest: digest(f, "fact_shim_digest")?,
                provenance: f.object_required("provenance")?,
                published_at_epoch_s: f.get("published_at_epoch_s").and_then(|v| v.as_u64())
                    .ok_or_else(|| InputError("invalid published_at_epoch_s".into()))?,
            })
        }
    }

    impl TaggedBootstrapBin {
        pub(super) fn json(&self) -> json::Value {
            let provenance = match &self.provenance {
                BootstrapProvenance::FromScratch => json::object([("kind", json::text("from_scratch"))]),
                BootstrapProvenance::FromPrior { parent_digest } => json::object([
                    ("kind", json::text("from_prior")), ("parent_digest", json::text(parent_digest)),
                ]),
            };
            json::object([
                ("version", json::text(&self.version)), ("git_commit", json::text(&self.git_commit)),
                ("git_commit_short", json::text(&self.git_commit_short)),
                ("tree_digest", json::text(&self.tree_digest)),
                ("binary_digest", json::text(&self.binary_digest)),
                ("launcher_digest", json::of(&self.launcher_digest)),
                ("fact_shim_digest", json::of(&self.fact_shim_digest)),
                ("target_triple", json::text(&self.target_triple)),
                ("provenance", provenance), ("published_at_epoch_s", json::of(&self.published_at_epoch_s)),
            ])
        }

        fn files(&self) -> [(&'static str, Option<&str>); 3] {
            [
                (BLAZE_BIN, Some(&self.binary_digest)),
                (LAUNCHER_BIN, self.launcher_digest.as_deref()),
                (FACT_SHIM_BIN, self.fact_shim_digest.as_deref()),
            ]
        }

        fn verify(&self, dir: &Path) -> Result<(), String> {
            if !path_result(dir, dir.symlink_metadata())?.is_dir() {
                return Err(format!("invalid blob directory {}", dir.display()));
            }
            for (name, expected) in self.files() {
                let path = dir.join(name);
                if file_digest(&path)?.as_deref() != expected {
                    return Err(format!("bootstrap BLAKE3 mismatch or missing file {}", path.display()));
                }
                #[cfg(unix)]
                if expected.is_some() {
                    use std::os::unix::fs::PermissionsExt;
                    let meta = path_result(&path, fs::symlink_metadata(&path))?;
                    if !meta.is_file() || meta.permissions().mode() & 0o100 == 0 {
                        return Err(format!("bootstrap file lacks owner execute permission: {}", path.display()));
                    }
                }
            }
            Ok(())
        }
    }

    struct Index {
        latest: Option<String>,
        entries: Vec<TaggedBootstrapBin>,
    }

    impl Input for Index {
        const FIELDS: &'static [&'static str] = &["schema", "latest", "entries"];

        fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
            f.one_of("schema", &[SCHEMA], None)?;
            let latest = digest(f, "latest")?;
            let entries = f.objects::<TaggedBootstrapBin>("entries", true)?;
            if latest.as_ref().is_some_and(|id| !entries.iter().any(|e| &e.binary_digest == id)) {
                return Err(InputError("dangling latest bootstrap digest".into()));
            }
            Ok(Self { latest, entries })
        }
    }

    fn ensure_dir(parent: &Path, name: impl AsRef<Path>) -> Result<PathBuf, String> {
        let path = parent.join(name);
        match fs::create_dir(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return path_result(&path, Err(e)),
        }
        require_dir(&path)?;
        sync_dir(parent)?;
        Ok(path)
    }

    fn require_dir(path: &Path) -> Result<(), String> {
        if !path_result(path, fs::symlink_metadata(path))?.is_dir() {
            return Err(format!("expected non-symlink directory {}", path.display()));
        }
        Ok(())
    }

    fn regular_file(path: &Path) -> Result<bool, String> {
        match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => Ok(true),
            Ok(_) => Err(format!("expected non-symlink regular file {}", path.display())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => path_result(path, Err(e)),
        }
    }

    fn create_dir_durable(path: &Path) -> Result<(), String> {
        let mut missing = Vec::new();
        for ancestor in path.ancestors().take_while(|p| !p.as_os_str().is_empty()) {
            match ancestor.symlink_metadata() {
                Ok(meta) if meta.is_dir() => break,
                Ok(_) => return Err(format!("expected non-symlink directory {}", ancestor.display())),
                Err(e) if e.kind() == io::ErrorKind::NotFound => missing.push(ancestor),
                Err(e) => return path_result(ancestor, Err(e)),
            }
        }
        if missing.is_empty() {
            let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
            sync_dir(parent)?;
        }
        for child in missing.into_iter().rev() {
            let parent = child.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
            let name = child.file_name().ok_or_else(|| format!("invalid directory {}", child.display()))?;
            ensure_dir(parent, name)?;
        }
        Ok(())
    }

    fn open(store: &Path, publish: bool) -> Result<(Option<File>, PathBuf, Index), String> {
        let empty = || Index { latest: None, entries: Vec::new() };
        let root = if publish {
            create_dir_durable(store)?;
            ensure_dir(store, "bootstrap-tags")?
        } else {
            let root = store.join("bootstrap-tags");
            require_dir(store)?;
            match root.symlink_metadata() {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok((None, root, empty())),
                Err(e) => return path_result(&root, Err(e)),
                Ok(_) => require_dir(&root)?,
            }
            if !regular_file(&root.join("index.json"))? {
                return Ok((None, root, empty()));
            }
            root
        };
        let path = root.join(".lock");
        let existing_lock = || {
            if !regular_file(&path)? {
                return Err(format!("missing bootstrap lock {}", path.display()));
            }
            path_result(&path, File::options().read(true).write(publish).open(&path))
        };
        let lock = if publish {
            match File::create_new(&path) {
                Ok(file) => file,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => existing_lock()?,
                Err(e) => return path_result(&path, Err(e)),
            }
        } else {
            existing_lock()?
        };
        if publish {
            path_result(&path, lock.lock())?;
        } else {
            path_result(&path, lock.lock_shared())?;
        }
        let path = root.join("index.json");
        let index = if regular_file(&path)? {
            let file = path_result(&path, File::open(&path))?;
            if !path_result(&path, file.metadata())?.is_file() {
                return Err(format!("expected regular file {}", path.display()));
            }
            let limit = u64::try_from(MAX_INDEX_BYTES).map_err(|e| e.to_string())?;
            let mut bytes = Vec::new();
            path_result(&path, file.take(limit + 1).read_to_end(&mut bytes))?;
            if bytes.len() > MAX_INDEX_BYTES {
                return Err(format!("{} exceeds {MAX_INDEX_BYTES} byte reader limit", path.display()));
            }
            let value = json::parse_bytes(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            input::of::<Index>(&value, "bootstrap-tags").map_err(|e| format!("{}: {}", path.display(), e.0))?
        } else {
            empty()
        };
        Ok((Some(lock), root, index))
    }

    pub(super) struct ResolvedBootstrapBin {
        pub(super) entry: TaggedBootstrapBin,
        pub(super) binary_path: PathBuf,
    }

    pub(super) fn resolve(store: &Path, selector: &BootstrapSelector, target: &str)
        -> Result<ResolvedBootstrapBin, String>
    {
        let (_lock, root, index) = open(store, false)?;
        let key = selector.name();
        let missing = || format!("no bootstrap tag {key:?} for {target} in {}", root.display());
        let rank = |e: &TaggedBootstrapBin| -> Option<u8> {
            if e.target_triple != target {
                return None;
            }
            match selector {
                BootstrapSelector::Latest => Some(u8::from(index.latest.as_ref() != Some(&e.binary_digest))),
                BootstrapSelector::Ref(s) => {
                    if s == &e.binary_digest { Some(0) }
                    else if s == &e.git_commit { Some(1) }
                    else if s == &e.version { Some(2) }
                    else if s.len() >= 4 && lower_hex(s)
                        && [&e.binary_digest, &e.git_commit, &e.tree_digest].iter().any(|v| v.starts_with(s.as_str()))
                    { Some(3) } else { None }
                }
            }
        };
        let best = index.entries.iter().filter_map(rank).min().ok_or_else(missing)?;
        let mut matches = index.entries.iter().filter(|e| rank(e) == Some(best));
        let entry = match selector {
            // A pin follows publication order even if the clock moved backwards.
            BootstrapSelector::Latest if best == 0 => matches.next_back().ok_or_else(missing)?,
            // Only the target fallback ranks by time, taking the last entry on ties.
            BootstrapSelector::Latest => matches.max_by_key(|e| e.published_at_epoch_s).ok_or_else(missing)?,
            BootstrapSelector::Ref(_) => {
                let entry = matches.next_back().ok_or_else(missing)?;
                if matches.any(|e| e.binary_digest != entry.binary_digest) {
                    return Err(format!("ambiguous bootstrap tag {key:?} for {target}"));
                }
                entry
            }
        }.clone();
        let blobs = root.join("blobs");
        require_dir(&blobs)?;
        let dir = blobs.join(&entry.binary_digest);
        entry.verify(&dir)?;
        Ok(ResolvedBootstrapBin { entry, binary_path: dir.join(BLAZE_BIN) })
    }

    pub(super) fn file_digest(path: &Path) -> Result<Option<String>, String> {
        if !regular_file(path)? {
            return Ok(None);
        }
        hc13_digest(path).map(|(hash, _)| Some(Hex(&hash).to_string()))
    }

    #[cfg(unix)]
    fn sync_dir(dir: &Path) -> Result<(), String> {
        path_result(dir, File::open(dir).and_then(|file| file.sync_all()))
    }

    #[cfg(not(unix))]
    fn sync_dir(_dir: &Path) -> Result<(), String> {
        Err("bootstrap tag publication requires Unix directory durability".into())
    }

    fn copy_bundle(entry: &TaggedBootstrapBin, binary: &Path, dir: &Path) -> Result<(), String> {
        for (name, expected) in entry.files() {
            if let Some(expected) = expected {
                let source = if name == BLAZE_BIN { binary.to_owned() } else { binary.with_file_name(name) };
                if !regular_file(&source)? {
                    return Err(format!("missing bootstrap file {}", source.display()));
                }
                let dest = dir.join(name);
                let mut file = path_result(&dest, File::create_new(&dest))?;
                let mut hash = Hasher::new();
                file_chunks::visit(&source, |chunk| {
                    path_result(&dest, file.write_all(chunk))?;
                    hash.update(chunk);
                    Ok(())
                })?;
                if Hex(&hash.finalize()).to_string() != expected {
                    return Err(format!("bootstrap BLAKE3 mismatch copying {}", source.display()));
                }
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    path_result(&dest, file.set_permissions(fs::Permissions::from_mode(0o555)))?;
                }
                path_result(&dest, file.sync_all())?;
            }
        }
        Ok(())
    }

    impl ResolvedBootstrapBin {
        pub(super) fn materialize(&self, work: &Path) -> Result<PathBuf, String> {
            let dir = work.join("resolved-compiler");
            #[cfg(unix)]
            let created = {
                use std::os::unix::fs::DirBuilderExt;
                fs::DirBuilder::new().mode(0o700).create(&dir)
            };
            #[cfg(not(unix))]
            let created = fs::DirBuilder::new().create(&dir);
            path_result(&dir, created)?;
            copy_bundle(&self.entry, &self.binary_path, &dir)?;
            Ok(dir.join(BLAZE_BIN))
        }
    }

    fn install(blobs: &Path, entry: &TaggedBootstrapBin, binary: &Path) -> Result<(), String> {
        let dir = blobs.join(&entry.binary_digest);
        match dir.symlink_metadata() {
            Ok(_) => {
                entry.verify(&dir)?;
                return sync_dir(blobs);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return path_result(&dir, Err(e)),
        }
        let stamp = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_err(|e| e.to_string())?;
        let tmp = blobs.join(format!(".stage-{}-{}", std::process::id(), stamp.as_nanos()));
        path_result(&tmp, fs::create_dir(&tmp))?;
        let stage = || {
            copy_bundle(entry, binary, &tmp)?;
            entry.verify(&tmp)?;
            sync_dir(&tmp)?;
            path_result(&dir, fs::rename(&tmp, &dir))
        };
        if let Err(error) = stage() {
            fs::remove_dir_all(&tmp).map_err(|e| format!("{error}, removing {}: {e}", tmp.display()))?;
            return Err(error);
        }
        sync_dir(blobs)
    }

    pub(super) fn publish(
        store: &Path, build: &VerifiedBuild, version: &str, target: &str,
        provenance: BootstrapProvenance, set_latest: bool,
    ) -> Result<TaggedBootstrapBin, String> {
        if build.checkout.dirty {
            return Err(super::DIRTY_PUBLICATION.into());
        }
        validate_version(version).map_err(|e| e.0)?;
        let (_lock, root, mut index) = open(store, true)?;
        let binary = &build.binary;
        let git = &build.checkout;
        let entry = TaggedBootstrapBin {
            version: version.into(), target_triple: target.into(), provenance,
            git_commit: git.commit.clone(),
            git_commit_short: git.commit.get(..12).ok_or("invalid commit")?.into(),
            tree_digest: git.tree_digest.clone(),
            binary_digest: Hex(&build.hash).to_string(),
            launcher_digest: build.launcher_digest.clone(),
            fact_shim_digest: build.fact_shim_digest.clone(),
            published_at_epoch_s: SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)
                .map_err(|e| e.to_string())?.as_secs(),
        };
        input::of::<TaggedBootstrapBin>(&entry.json(), "publication").map_err(|e| e.0)?;
        for (name, expected) in entry.files() {
            let path = if name == BLAZE_BIN { binary.clone() } else { binary.with_file_name(name) };
            if file_digest(&path)?.as_deref() != expected {
                return Err(format!("{} changed after verification", path.display()));
            }
        }
        let mut stored = None;
        for prior in &index.entries {
            if prior.binary_digest == entry.binary_digest {
                if prior.launcher_digest != entry.launcher_digest || prior.fact_shim_digest != entry.fact_shim_digest {
                    return Err(format!("conflicting bootstrap companions for {}", entry.binary_digest));
                }
                if prior.version == entry.version && prior.git_commit == entry.git_commit
                    && prior.tree_digest == entry.tree_digest && prior.target_triple == entry.target_triple
                    && prior.provenance == entry.provenance
                {
                    stored = Some(prior);
                }
            }
        }
        let blobs = ensure_dir(&root, "blobs")?;
        install(&blobs, &entry, binary)?;
        if set_latest || index.latest.is_none() {
            index.latest = Some(entry.binary_digest.clone());
        }
        let published = match stored {
            Some(prior) => prior.clone(),
            None => {
                index.entries.push(entry.clone());
                entry
            }
        };
        let value = json::object([
            ("schema", json::text(SCHEMA)), ("latest", json::of(&index.latest)),
            ("entries", json::list(index.entries.iter().map(TaggedBootstrapBin::json))),
        ]);
        let path = root.join("index.json");
        let serialized = json::to_string(&value);
        if serialized.len() > MAX_INDEX_BYTES {
            return Err(format!("{} exceeds {MAX_INDEX_BYTES} byte reader limit", path.display()));
        }
        regular_file(&path)?;
        path_result(&path, atomic::write(&path, serialized.as_bytes()))?;
        sync_dir(&root)?;
        Ok(published)
    }
}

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
    fn validate_gates(&self, gates: Gates) -> Result<Gates, InputError> {
        if gates.cold && matches!(self, Self::Bundle) {
            return Err(InputError(
                "require_pgo_cold_section requires a standalone AOT/release binary. Native section inspection of launcher-wrapped --bundle=all would check blaze-launcher instead of the bundled CLI".into(),
            ));
        }
        Ok(gates)
    }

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

struct Hc13 {
    work: PathBuf,
    tree: PathBuf,
    package: String,
    bin: String,
    target: Option<String>,
    cc: String,
    jobs: u64,
    stage0: Option<PathBuf>,
    stage0_driver: Option<PathBuf>,
    stage1: Option<PathBuf>,
    pgo_profile: Option<PathBuf>,
    kpis_path: PathBuf,
    receipt_out: Option<PathBuf>,
    run_smoke: bool,
    allow_missing_baseline: bool,
    allow_external_stages: bool,
    stall: Duration,
    progress: Duration,
    gates: Gates,
}

fn build_names(fields: &Fields<'_>) -> Result<(String, String), InputError> {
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
    Ok((package, bin))
}

fn positive(fields: &Fields<'_>, name: &str, default: u64) -> Result<u64, InputError> {
    match fields.get(name) {
        None => Ok(default),
        Some(value) => value.as_u64().filter(|&n| n > 0)
            .ok_or_else(|| InputError(format!("{} must be a positive u64", fields.at(name)))),
    }
}

impl Hc13 {
    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        let (package, bin) = build_names(fields)?;
        let work = fields.str("work", None)?;
        let tree = fields.str("tree", Some("."))?;
        let cc = fields.str("cc", Some("clang"))?;
        let kpis_path = fields.str("kpis_path", Some("tools/orc/kpis.tab"))?;
        let valid = |name: &str, value: &str| {
            if value.trim().is_empty() || value.contains('\0') {
                return Err(InputError(format!("{} must be nonempty without NUL", fields.at(name))));
            }
            Ok(())
        };
        for (name, value) in [
            ("work", &work), ("tree", &tree), ("package", &package), ("bin", &bin),
            ("cc", &cc), ("kpis_path", &kpis_path),
        ] {
            valid(name, value)?;
        }
        let path = |name: &str| {
            fields.str_or_null(name)?.map(|value| {
                valid(name, &value)?;
                Ok::<_, InputError>(PathBuf::from(value))
            }).transpose()
        };
        let target = fields.str_or_null("target")?;
        if let Some(triple) = target.as_deref() {
            if triple != "native" && Some(triple) != host_target() {
                return Err(InputError(format!("{} must be native or the host triple", fields.at("target"))));
            }
        }
        let stage0 = path("stage0")?;
        let stage1 = path("stage1")?;
        if stage0.is_some() && stage1.is_some() {
            return Err(InputError("stage0 and stage1 are mutually exclusive".into()));
        }
        if cc.starts_with('-') || !cc.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-./+".contains(&b)) {
            return Err(InputError("cc must be a single safe compiler name or path".into()));
        }
        let pgo_profile = path("pgo_profile")?;
        if pgo_profile.as_ref().is_some_and(|p| p.extension() != Some(OsStr::new("blzpgo"))) {
            return Err(InputError("pgo_profile must name a .blzpgo file".into()));
        }
        let gates = BuildMode::Bundle.validate_gates(Gates {
            cold: fields.bool("require_pgo_cold_section", Some(false))?,
            fact_shim: path("fact_shim")?,
        })?;
        let stage0_driver = path("stage0_driver")?;
        if stage0_driver.is_some() && stage0.is_none() {
            return Err(InputError(format!("{} requires stage0", fields.at("stage0_driver"))));
        }
        let jobs = match fields.get("jobs") {
            Some(_) => positive(fields, "jobs", 1)?,
            None => {
                let count = std::thread::available_parallelism()
                    .map_err(|error| InputError(format!("determining jobs: {error}")))?;
                u64::try_from(count.get()).map_err(|error| InputError(format!("jobs: {error}")))?
            }
        };
        if !(1..=1024).contains(&jobs) {
            return Err(InputError("jobs must be in 1..=1024".into()));
        }
        Ok(Self {
            work: work.into(),
            tree: tree.into(),
            package,
            bin,
            target,
            cc,
            jobs,
            stage0,
            stage0_driver,
            stage1,
            pgo_profile,
            allow_missing_baseline: fields.bool("allow_missing_baseline", Some(false))?,
            allow_external_stages: fields.bool("allow_external_stages", Some(false))?,
            kpis_path: kpis_path.into(),
            receipt_out: path("receipt_out")?,
            run_smoke: fields.bool("run_smoke", Some(true))?,
            stall: Duration::from_secs(positive(fields, "stall_secs", 180)?),
            progress: Duration::from_secs(positive(fields, "progress_secs", 30)?),
            gates,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum BootstrapMode {
    FromPrior(tag_store::BootstrapSelector),
    FromScratch,
}

struct BootstrapAsk {
    mode: BootstrapMode,
    build: Hc13,
    store: Option<PathBuf>,
    version: Option<String>,
}

impl BootstrapAsk {
    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        for key in ["stage0", "stage0_driver", "stage1"] {
            if fields.get(key).is_some() {
                return Err(InputError(format!("{key} is only available for hc13")));
            }
        }
        if fields.bool("allow_external_stages", Some(false))? {
            return Err(InputError("allow_external_stages is only available for hc13".into()));
        }
        let from = fields.str_or_null("from")?;
        let mode = if fields.bool("from_scratch", Some(false))? {
            if from.is_some() {
                return Err(InputError("--from and --from-scratch are mutually exclusive".into()));
            }
            BootstrapMode::FromScratch
        } else {
            BootstrapMode::FromPrior(tag_store::BootstrapSelector::parse(from.as_deref().unwrap_or("latest"))?)
        };
        let store = fields.str_or_null("store")?;
        if store.as_ref().is_some_and(|s| s.trim().is_empty() || s.contains('\0')) {
            return Err(InputError("invalid store path".into()));
        }
        let version = fields.str_or_null("version")?;
        if let Some(value) = &version {
            tag_store::validate_version(value)?;
        }
        let build = Hc13::parse(fields)?;
        match &mode {
            BootstrapMode::FromScratch => {
                if !build.run_smoke {
                    return Err(InputError("from_scratch requires smoke verification (cannot combine with --no-smoke / run_smoke: false)".into()));
                }
            }
            BootstrapMode::FromPrior(_) => {
                if fields.get("allow_missing_baseline").is_some() || fields.get("kpis_path").is_some() {
                    return Err(InputError("--allow-missing-baseline and --kpis-path require --from-scratch".into()));
                }
            }
        }
        Ok(Self { mode, build, store: store.map(PathBuf::from), version })
    }
}

fn parse_args(args: &[String]) -> Result<Asked, InputError> {
    if args.is_empty() {
        return Err(InputError("usage: bootstrap_fixpoint JSON | FILE | - | selftest | --work DIR".into()));
    }
    if matches!(args, [arg] if arg == "selftest") {
        return Ok(Asked::Selftest);
    }
    // Translate the small flag vocabulary into the same strict command parser.
    let mut fields = std::collections::BTreeMap::new();
    let mut rest = args.iter().map(String::as_str);
    while let Some(arg) = rest.next() {
        let (flag, inline) = arg.split_once('=').map_or((arg, None), |(k, v)| (k, Some(v)));
        let (key, value) = match flag {
            "--from-scratch" if inline.is_none() => ("from_scratch", json::of(&true)),
            "--no-smoke" if inline.is_none() => ("run_smoke", json::of(&false)),
            "--allow-missing-baseline" if inline.is_none() => ("allow_missing_baseline", json::of(&true)),
            "--work" | "--tree" | "--from" | "--store" | "--version" | "--kpis-path" => {
                let value = inline
                    .or_else(|| rest.next().filter(|s| !s.starts_with("--")))
                    .ok_or_else(|| InputError(format!("missing value for {flag}")))?;
                let key = if flag == "--kpis-path" { "kpis_path" } else { flag.trim_start_matches("--") };
                (key, json::text(value))
            }
            // A lone filename may start with "--". Only the flags above are reserved.
            _ if args.len() == 1 => return input::read(arg).and_then(|v| input::of::<Asked>(&v, "")),
            other => return Err(InputError(format!("unexpected argument {other:?}"))),
        };
        if fields.insert(key, value).is_some() {
            return Err(InputError(format!("duplicate {flag}")));
        }
    }
    if !fields.contains_key("work") {
        return Err(InputError("missing --work".into()));
    }
    input::of::<Asked>(&json::object(fields), "")
}

enum Asked {
    Bootstrap(BootstrapAsk),
    Verify(Verify),
    Inspect(Inspect),
    Hc13(Hc13),
    Selftest,
}

impl Input for Asked {
    const FIELDS: &'static [&'static str] = &[
        "from", "from_scratch", "store", "version",
        "command", "blaze", "work", "tree", "package", "bin", "target", "build_mode",
        "require_pgo_cold_section", "fact_shim", "timeout_secs", "binary", "compare_with",
        "cc", "jobs", "stage0", "stage0_driver", "stage1", "pgo_profile", "kpis_path",
        "receipt_out", "run_smoke", "stall_secs", "progress_secs", "allow_missing_baseline", "allow_external_stages",
    ];

    fn parse(fields: &Fields<'_>) -> Result<Self, InputError> {
        let default = if fields.get("blaze").is_some() { "verify" } else { "bootstrap" };
        let command = fields.one_of("command", &["bootstrap", "verify", "inspect", "hc13", "selftest"], Some(default))?;
        let allowed: &[&str] = match command.as_str() {
            "hc13" | "bootstrap" => &[
                "command", "work", "tree", "package", "bin", "target", "cc", "jobs", "stage0",
                "stage0_driver", "stage1", "pgo_profile", "kpis_path", "receipt_out", "run_smoke",
                "allow_missing_baseline", "allow_external_stages", "stall_secs", "progress_secs", "require_pgo_cold_section", "fact_shim",
            ],
            "verify" => &[
                "command", "blaze", "work", "tree", "package", "bin", "target", "build_mode",
                "require_pgo_cold_section", "fact_shim", "timeout_secs",
            ],
            "inspect" => &["command", "binary", "compare_with", "require_pgo_cold_section", "fact_shim"],
            "selftest" => &["command"],
            other => return Err(InputError(format!("unknown command {other}"))),
        };
        for &name in Self::FIELDS {
            let available = match name {
                "from" | "from_scratch" | "store" | "version" => command == "bootstrap",
                "require_pgo_cold_section" if command == "bootstrap" => false,
                field => allowed.contains(&field),
            };
            if !available && fields.get(name).is_some() {
                return Err(InputError(format!("{} is unavailable for {command}", fields.at(name))));
            }
        }
        match command.as_str() {
            "bootstrap" => BootstrapAsk::parse(fields).map(Self::Bootstrap),
            "hc13" => Hc13::parse(fields).map(Self::Hc13),
            "verify" => {
                let mode = fields.one_of("build_mode", &["aot-experimental", "bundle", "release"], Some("aot-experimental"))?;
                let mode = match mode.as_str() {
                    "bundle" => BuildMode::Bundle,
                    "release" => BuildMode::Release,
                    "aot-experimental" => BuildMode::Aot,
                    other => return Err(InputError(format!("unknown build mode {other}"))),
                };
                let timeout = positive(fields, "timeout_secs", 900)?;
                let (package, bin) = build_names(fields)?;
                Ok(Self::Verify(Verify {
                    blaze: fields.str("blaze", None)?.into(),
                    work: fields.str("work", None)?.into(),
                    tree: fields.str("tree", Some("."))?.into(),
                    package,
                    bin,
                    target: fields.str_or_null("target")?,
                    gates: mode.validate_gates(Gates::parse(fields)?)?,
                    mode,
                    timeout: Duration::from_secs(timeout),
                }))
            }
            "inspect" => Ok(Self::Inspect(Inspect {
                binary: fields.str("binary", None)?.into(),
                compare_with: fields.str_or_null("compare_with")?.map(PathBuf::from),
                gates: Gates::parse(fields)?,
            })),
            "selftest" => Ok(Self::Selftest),
            other => Err(InputError(format!("unknown command {other}"))),
        }
    }
}

fn bootstrap_input_selftest() -> Result<(), String> {
    use tag_store::BootstrapSelector;

    let parse = |args: &[&str]| {
        let args: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        parse_args(&args).map_err(|e| e.0)
    };
    let check = |args: &[&str], expected: &BootstrapMode| -> Result<(), String> {
        let Asked::Bootstrap(ask) = parse(args)? else {
            return Err(format!("wrong command for {args:?}"));
        };
        if &ask.mode != expected || ask.build.work != Path::new("w") {
            return Err(format!("wrong bootstrap mode or work for {args:?}"));
        }
        Ok(())
    };
    let latest = BootstrapMode::FromPrior(BootstrapSelector::Latest);
    check(&["--work", "w"], &latest)?;
    check(&[r#"{"work":"w"}"#], &latest)?;
    for value in ["latest", "0.1", "0123456789abcdef0123456789abcdef01234567"] {
        let expected = if value == "latest" { latest.clone() }
            else { BootstrapMode::FromPrior(BootstrapSelector::Ref(value.into())) };
        check(&["--work=w", "--from", value], &expected)?;
        check(&["--work=w", &format!("--from={value}")], &expected)?;
        check(&[&format!(r#"{{"command":"bootstrap","work":"w","from":"{value}"}}"#)], &expected)?;
    }
    check(&["--work=w", "--from-scratch"], &BootstrapMode::FromScratch)?;
    for args in [
        &["--work=w", "--from-scratch", "--allow-missing-baseline", "--kpis-path", "ledger"][..],
        &["--work=w", "--from-scratch", "--allow-missing-baseline", "--kpis-path=ledger"][..],
    ] {
        let Asked::Bootstrap(ask) = parse(args)? else {
            return Err(format!("wrong command for {args:?}"));
        };
        if ask.mode != BootstrapMode::FromScratch || !ask.build.allow_missing_baseline
            || ask.build.kpis_path != Path::new("ledger")
        {
            return Err(format!("lost baseline options for {args:?}"));
        }
    }
    check(&[r#"{"work":"w","from_scratch":true,"from":null}"#], &BootstrapMode::FromScratch)?;
    let temp = TempDir::new("bootstrap-input-").map_err(|e| e.to_string())?;
    let file = temp.path().join("request.json");
    path_result(&file, fs::write(&file, r#"{"work":"w"}"#))?;
    check(&[&path_arg(&file)?], &latest)?;
    let Err(error) = parse(&["--missing-request.json"]) else {
        return Err("accepted missing request file".into());
    };
    if !error.contains("--missing-request.json") || error.contains("unexpected argument") {
        return Err(format!("expected a request file read error, got {error}"));
    }
    let release = temp.path().join("crates/blaze-cli/RELEASE");
    if workspace_version(temp.path()).is_ok() {
        return Err("accepted missing RELEASE".into());
    }
    let dir = release.parent().ok_or("missing RELEASE parent")?;
    path_result(dir, fs::create_dir_all(dir))?;
    for invalid in ["  ", "0.0.0\n"] {
        path_result(&release, fs::write(&release, invalid))?;
        if workspace_version(temp.path()).is_ok() {
            return Err(format!("accepted RELEASE {invalid:?}"));
        }
    }
    path_result(&release, fs::write(&release, "0.3-dev\n"))?;
    if workspace_version(temp.path())? != "0.3-dev" {
        return Err("incorrect RELEASE version".into());
    }
    for fields in [
        r#""stage0":"m""#, r#""stage1":"s""#, r#""stage0":"m","stage0_driver":"d""#,
        r#""allow_external_stages":true"#,
    ] {
        for scratch in [true, false] {
            let bad = format!(r#"{{"command":"bootstrap","work":"w","from_scratch":{scratch},{fields}}}"#);
            if parse(&[&bad]).is_ok() {
                return Err(format!("accepted {bad}"));
            }
        }
        let hc13 = format!(r#"{{"command":"hc13","work":"w",{fields}}}"#);
        if !matches!(parse(&[&hc13])?, Asked::Hc13(_)) {
            return Err(format!("wrong command for {hc13}"));
        }
    }
    let Asked::Bootstrap(custom) = parse(&["--work=w", "--tree=t", "--store=s", "--version=v", "--no-smoke"])? else {
        return Err("wrong command for custom bootstrap".into());
    };
    if custom.build.run_smoke || custom.build.tree != Path::new("t")
        || custom.store.as_deref() != Some(Path::new("s")) || custom.version.as_deref() != Some("v")
    {
        return Err("incorrect bootstrap flag overrides".into());
    }
    if !matches!(parse(&["--from-scratch"]), Err(error) if error == "missing --work") {
        return Err("expected --from-scratch to require --work".into());
    }
    for bad in [
        "", "--work w --bogus", "--work=w --version=0.0.0",
        "--work=w --from-scratch --no-smoke", "--work=w --allow-missing-baseline",
        "--work=w --from latest --kpis-path ledger", "--work=w --from=v --allow-missing-baseline",
        "--work=w --from latest --from-scratch", "--work=w --from=a --from=b",
        "--work=w --from-scratch --from-scratch", "--work=w --from=", "--work=w --from",
        "--work=w --unknown", "--work=w junk", "--from latest", "--work=w --work=w",
    ] {
        if parse(&bad.split_whitespace().collect::<Vec<_>>()).is_ok() {
            return Err(format!("accepted {bad}"));
        }
    }
    for bad in [
        r#"{"command":"bootstrap","work":"w","from":"latest","from_scratch":true}"#,
        r#"{"command":"bootstrap","work":"w","from_scratch":true,"run_smoke":false}"#,
        r#"{"work":"w","stage0":"m"}"#, r#"{"work":"w","stage1":"s"}"#,
        r#"{"work":"w","stage0_driver":"d"}"#, r#"{"work":"w","from":"a b"}"#,
        r#"{"work":"w","from":""}"#, r#"{"work":"w","from_scratch":"true"}"#,
    ] {
        if parse(&[bad]).is_ok() {
            return Err(format!("accepted {bad}"));
        }
    }
    for base in [
        r#""command":"verify","blaze":"b","work":"w""#, r#""command":"inspect","binary":"b""#,
        r#""command":"hc13","work":"w""#, r#""command":"selftest""#,
    ] {
        for extra in [r#""from":"latest""#, r#""from_scratch":false"#, r#""store":"s""#, r#""version":"v""#] {
            let bad = format!("{{{base},{extra}}}");
            if parse(&[&bad]).is_ok() {
                return Err(format!("accepted {bad}"));
            }
        }
    }
    Ok(())
}

#[cfg(unix)]
fn tag_store_selftest() -> Result<(), String> {
    use std::os::unix::fs::{PermissionsExt, symlink};
    use tag_store::{BootstrapProvenance, BootstrapSelector, publish, resolve};

    let temp = TempDir::new("bootstrap-tags-").map_err(|e| e.to_string())?;
    let store = temp.path().join("nested/home/store");
    let target = "aarch64-apple-darwin";
    let lookup = |key: &str| resolve(&store, &BootstrapSelector::parse(key).map_err(|e| e.0)?, target);
    let fixture = |name: &str, commit: String, tree_digest: String| -> Result<VerifiedBuild, String> {
        let dir = temp.path().join(name);
        path_result(&dir, fs::create_dir(&dir))?;
        let binary = dir.join(blaze_paths::BLAZE_BIN);
        path_result(&binary, fs::write(&binary, name))?;
        Ok(VerifiedBuild {
            hash: hc13_digest(&binary)?.0, binary, launcher_digest: None, fact_shim_digest: None,
            checkout: Checkout { commit, tree_id: "a".repeat(40), tree_digest, dirty: false },
        })
    };
    let first = fixture("first", "abcd".repeat(10), "1".repeat(64))?;
    let old = publish(&store, &first, "0.1", target, BootstrapProvenance::FromScratch, true)?;
    if lookup("latest")?.entry.binary_digest != old.binary_digest {
        return Err("scratch publication did not set latest".into());
    }
    let mut next = fixture("second", format!("abcd{}", "e".repeat(36)), "2".repeat(64))?;
    for name in [blaze_paths::LAUNCHER_BIN, blaze_paths::FACT_SHIM_BIN] {
        let path = next.binary.with_file_name(name);
        path_result(&path, fs::write(&path, name))?;
    }
    let prior = || BootstrapProvenance::FromPrior { parent_digest: old.binary_digest.clone() };
    if publish(&store, &next, "0.2", target, prior(), true).is_ok() {
        return Err("accepted companions added after verification".into());
    }
    let launcher = next.binary.with_file_name(blaze_paths::LAUNCHER_BIN);
    next.launcher_digest = tag_store::file_digest(&launcher)?;
    next.fact_shim_digest = tag_store::file_digest(&next.binary.with_file_name(FACT_SHIM))?;
    let new = publish(&store, &next, "0.2", target, prior(), true)?;
    for key in ["0.1", &first.checkout.commit, &old.binary_digest, "111111111111", "abcdabcd"] {
        if lookup(key)?.entry.binary_digest != old.binary_digest {
            return Err(format!("incorrect tag for {key}"));
        }
    }
    path_result(&launcher, fs::write(&launcher, "changed launcher"))?;
    if publish(&store, &next, "0.2", target, prior(), true).is_ok() {
        return Err("reused blob after launcher changed".into());
    }
    path_result(&launcher, fs::write(&launcher, blaze_paths::LAUNCHER_BIN))?;
    let shim = next.binary.with_file_name(FACT_SHIM);
    path_result(&shim, fs::remove_file(&shim))?;
    if publish(&store, &next, "0.2", target, prior(), true).is_ok() {
        return Err("reused blob after fact shim disappeared".into());
    }
    path_result(&shim, fs::write(&shim, FACT_SHIM))?;
    let repeated = publish(&store, &next, "0.2", target, prior(), true)?;
    if json::to_string(&repeated.json()) != json::to_string(&new.json()) {
        return Err("republication changed the stored bootstrap tag".into());
    }
    let latest = lookup("latest")?;
    let private = latest.materialize(temp.path())?;
    if latest.entry.binary_digest != new.binary_digest || lookup("missing").is_ok()
        || lookup("abc").is_ok() || !matches!(lookup("abcd"), Err(e) if e.contains("ambiguous"))
        || resolve(&store, &BootstrapSelector::Latest, "other").is_ok()
    {
        return Err("incorrect latest, target, missing or ambiguous tag resolution".into());
    }
    let linux = "x86_64-unknown-linux-gnu";
    let other = fixture("linux", "c".repeat(40), "3".repeat(64))?;
    let linux_entry = publish(&store, &other, "0.2", linux, BootstrapProvenance::FromScratch, true)?;
    if lookup("latest")?.entry.binary_digest != new.binary_digest
        || resolve(&store, &BootstrapSelector::Latest, linux)?.entry.binary_digest != linux_entry.binary_digest
    {
        return Err("latest did not respect target".into());
    }
    let root = store.join("bootstrap-tags");
    let blobs = root.join("blobs");
    let saved = temp.path().join("saved");
    for path in [
        store.clone(),
        root.clone(), root.join(".lock"), root.join("index.json"), blobs.clone(),
        blobs.join(&new.binary_digest), latest.binary_path.clone(),
        latest.binary_path.with_file_name(blaze_paths::LAUNCHER_BIN),
        latest.binary_path.with_file_name(FACT_SHIM),
    ] {
        path_result(&path, fs::rename(&path, &saved))?;
        path_result(&path, symlink(&saved, &path))?;
        if lookup("latest").is_ok() || publish(&store, &next, "0.2", target, prior(), true).is_ok() {
            return Err(format!("accepted symlink {}", path.display()));
        }
        path_result(&path, fs::remove_file(&path))?;
        path_result(&path, fs::rename(&saved, &path))?;
    }
    for path in [latest.binary_path.with_file_name(blaze_paths::LAUNCHER_BIN),
        latest.binary_path.with_file_name(blaze_paths::FACT_SHIM_BIN), latest.binary_path.clone()]
    {
        let bytes = path_result(&path, fs::read(&path))?;
        path_result(&path, fs::set_permissions(&path, fs::Permissions::from_mode(0o444)))?;
        if !matches!(lookup("latest"), Err(e) if e.contains("execute permission"))
            || !matches!(publish(&store, &next, "0.2", target, prior(), true),
                Err(e) if e.contains("execute permission"))
        {
            return Err(format!("accepted non-executable {}", path.display()));
        }
        path_result(&path, fs::remove_file(&path))?;
        if lookup("latest").is_ok() {
            return Err(format!("accepted missing {}", path.display()));
        }
        path_result(&path, fs::write(&path, b"tampered"))?;
        let copy = private.with_file_name(path.file_name().ok_or("missing artifact name")?);
        if path_result(&copy, fs::read(&copy))? != bytes
            || path_result(&copy, copy.metadata())?.permissions().mode() & 0o777 != 0o555
        {
            return Err(format!("private compiler bundle changed at {}", copy.display()));
        }
        let retry = TempDir::new("bootstrap-retry-").map_err(|e| e.to_string())?;
        if !matches!(latest.materialize(retry.path()), Err(e) if e.contains("BLAKE3 mismatch")) {
            return Err(format!("copied changed store artifact {}", path.display()));
        }
        if !matches!(lookup("latest"), Err(e) if e.contains("BLAKE3 mismatch"))
            || publish(&store, &next, "0.2", target, prior(), true).is_ok()
        {
            return Err(format!("accepted tampered {}", path.display()));
        }
        path_result(&path, fs::write(&path, bytes))?;
        path_result(&path, fs::set_permissions(&path, fs::Permissions::from_mode(0o555)))?;
    }
    let mut earlier = new.clone();
    earlier.published_at_epoch_s = 200;
    let mut later = new;
    later.published_at_epoch_s = 100;
    let index = json::object([
        ("schema", json::text("blaze-bootstrap-tags/v1")),
        ("latest", json::text(&later.binary_digest)),
        ("entries", json::list([earlier.json(), later.json()].into_iter())),
    ]);
    let path = root.join("index.json");
    path_result(&path, fs::write(&path, json::to_string(&index)))?;
    if lookup("latest")?.entry.published_at_epoch_s != 100 {
        return Err("pinned latest ignored publication order after clock rollback".into());
    }
    let lock = root.join(".lock");
    path_result(&lock, fs::remove_file(&lock))?;
    if !matches!(lookup("latest"), Err(e) if e.contains("missing bootstrap lock")) {
        return Err("indexed registry did not require a lock".into());
    }
    path_result(&path, fs::remove_file(&path))?;
    if !matches!(lookup("latest"), Err(e) if e.contains("no bootstrap tag")) {
        return Err("empty registry required a lock".into());
    }
    path_result(&root, fs::rename(&root, &saved))?;
    if !matches!(lookup("latest"), Err(e) if e.contains("no bootstrap tag")) {
        return Err("missing registry did not resolve as empty".into());
    }
    Ok(())
}

fn hc13_input_selftest() -> Result<(), String> {
    let parse = |text| input::read(text).and_then(|value| input::of::<Asked>(&value, ""))
        .map_err(|error| error.0);
    let Asked::Hc13(defaults) = parse(r#"{"command":"hc13","work":"out"}"#)? else {
        return Err("wrong command for hc13".to_owned());
    };
    if defaults.work != Path::new("out") || defaults.tree != Path::new(".")
        || defaults.package != "blaze-cli" || defaults.bin != "blaze" || defaults.cc != "clang"
        || defaults.allow_external_stages || defaults.allow_missing_baseline || defaults.jobs == 0 || !defaults.run_smoke || defaults.gates.cold
        || defaults.kpis_path != Path::new("tools/orc/kpis.tab")
        || defaults.stall != Duration::from_secs(180) || defaults.progress != Duration::from_secs(30)
        || defaults.stage0.is_some() || defaults.stage0_driver.is_some() || defaults.stage1.is_some()
        || defaults.pgo_profile.is_some() || defaults.receipt_out.is_some()
        || defaults.gates.fact_shim.is_some() || defaults.target.is_some()
    {
        return Err("unexpected hc13 defaults".to_owned());
    }
    let Asked::Hc13(custom) = parse(r#"{
        "command":"hc13","work":"out","tree":"repo","package":"tool","bin":"driver",
        "target":"native","cc":"cc","jobs":2,"stage0":"mblaze","stage0_driver":"bootstrap",
        "stage1":null,"pgo_profile":"hot.blzpgo","kpis_path":"ledger","receipt_out":null,
        "run_smoke":false,"stall_secs":3,"progress_secs":1,
        "fact_shim":"shim"
    }"#)? else {
        return Err("wrong command for custom hc13".to_owned());
    };
    if custom.run_smoke || custom.gates.cold || custom.jobs != 2
        || custom.stall.as_secs() != 3 || custom.progress.as_secs() != 1
        || custom.stage0_driver.as_deref() != Some(Path::new("bootstrap"))
        || custom.gates.fact_shim.as_deref() != Some(Path::new("shim"))
        || custom.pgo_profile.as_deref() != Some(Path::new("hot.blzpgo"))
    {
        return Err("incorrect hc13 overrides".to_owned());
    }
    parse(r#"{"command":"hc13","work":"w","stage1":"s","stage0":null,"target":null,"pgo_profile":null}"#)?;
    let Asked::Hc13(overrides) = parse(r#"{
        "command":"hc13","work":"w","jobs":1024,"pgo_profile":"hot.blzpgo","require_pgo_cold_section":false,
        "allow_missing_baseline":true,"allow_external_stages":true
    }"#)? else {
        return Err("expected hc13 overrides".into());
    };
    if overrides.gates.cold || !overrides.allow_external_stages || !overrides.allow_missing_baseline {
        return Err("incorrect HC13 gate overrides".into());
    }
    parse(r#"{"blaze":"s","work":"w","build_mode":"release","require_pgo_cold_section":true}"#)?;
    for bad in [
        r#"{"blaze":"s","work":"w","build_mode":"bundle","require_pgo_cold_section":true}"#,
        r#"{"command":"hc13","work":"w","require_pgo_cold_section":true}"#,
        r#"{"command":"hc13","work":"w","pgo_profile":"hot.txt"}"#,
        r#"{"command":"hc13"}"#,
        r#"{"command":"hc13","work":""}"#,
        r#"{"command":"hc13","work":"w","bin":"../tool"}"#,
        r#"{"command":"hc13","work":"w","package":"-p"}"#,
        r#"{"command":"hc13","work":"w","jobs":0}"#,
        r#"{"command":"hc13","work":"w","jobs":1025}"#,
        r#"{"command":"hc13","work":"w","cc":"cc;exit"}"#,
        r#"{"command":"hc13","work":"w","stage0":"a","stage1":"b"}"#,
        r#"{"command":"hc13","work":"w","allow_missing_baseline":1}"#,
        r#"{"command":"hc13","work":"w","allow_external_stages":"yes"}"#,
        r#"{"command":"hc13","work":"w","jobs":1.5}"#,
        r#"{"command":"hc13","work":"w","stall_secs":-1}"#,
        r#"{"command":"hc13","work":"w","progress_secs":0}"#,
        r#"{"command":"hc13","work":"w","run_smoke":1}"#,
        r#"{"command":"hc13","work":"w","stage0_driver":"d"}"#,
        r#"{"command":"hc13","work":"w","pgo_profile":false}"#,
        r#"{"command":"hc13","work":"w","target":"a,b"}"#,
        r#"{"command":"hc13","work":"w","timeout_secs":30}"#,
        r#"{"command":"hc13","work":"w","blaze":"s"}"#,
        r#"{"command":"hc13","work":"w","unknown":null}"#,
        r#"{"command":"verify","blaze":"s","work":"w","jobs":1}"#,
        r#"{"command":"inspect","binary":"s","stage1":null}"#,
        r#"{"command":"selftest","run_smoke":false}"#,
    ] {
        if parse(bad).is_ok() {
            return Err(format!("accepted invalid input {bad}"));
        }
    }
    Ok(())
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
    if a.bytes.starts_with(b"MZ") || b.bytes.starts_with(b"MZ") {
        // PE images have a checksum, so a change can also affect the header.
        // Report the exact first mismatched byte, including unequal lengths.
        let offset = a.bytes.iter().zip(&b.bytes).position(|(x, y)| x != y)
            .unwrap_or_else(|| a.bytes.len().min(b.bytes.len()));
        let byte = |bytes: &[u8]| bytes.get(offset).map_or_else(|| "EOF".to_owned(), |it| format!("0x{it:02x}"));
        return Err(format!("{message}\nPE file offset 0x{offset:x}: {} vs {} ({} vs {} bytes)",
            byte(&a.bytes), byte(&b.bytes), a.bytes.len(), b.bytes.len()));
    }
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

// Blaze emits ordinary named imports directly into .idata. Compare whole
// filenames, so a path or a look-alike DLL cannot pass the system-library gate.
fn check_pe(bytes: &[u8], cold: bool) -> Result<(), String> {
    const SYSTEM_DLLS: &[&str] = &[
        "advapi32.dll", "api-ms-win-core-memory-l1-1-5.dll", "api-ms-win-core-memory-l1-1-6.dll",
        "api-ms-win-core-synch-l1-2-0.dll", "bcrypt.dll", "bcryptprimitives.dll",
        "crypt32.dll", "kernel32.dll", "mswsock.dll", "ntdll.dll", "shell32.dll", "ucrtbase.dll",
        "userenv.dll", "ws2_32.dll",
    ];
    let mut refused = None;
    let facts = pe::verify_pe32plus_with_imports(bytes, &mut |dll, symbol| {
        if refused.is_some() {
            return;
        }
        if !SYSTEM_DLLS.iter().any(|name| dll.eq_ignore_ascii_case(name.as_bytes())) {
            refused = Some(format!("unexpected dynamic library {}", String::from_utf8_lossy(dll)));
        } else if let Some(name) = symbol {
            let name = String::from_utf8_lossy(name);
            if name.contains("unbuilt_stub") || name.contains("__blaze_trap_stub") {
                refused = Some(format!("stub symbol {name}"));
            }
        }
    }).map_err(|why| format!("invalid PE32+ image {why:?}"))?;
    if facts.is_dll || facts.arch != pe::PeArch::Aarch64 {
        return Err("expected an ARM64 PE32+ executable".to_owned());
    }
    if facts.timestamp != 0 {
        return Err("nonzero PE timestamp".to_owned());
    }
    if facts.has_delay_imports {
        return Err("unexpected PE delay imports".to_owned());
    }
    if let Some(why) = refused {
        return Err(why);
    }
    if cold {
        // PE export currently lays all code in one .text section.
        return Err("missing PGO cold section on PE32+".to_owned());
    }
    Ok(())
}

fn check_release_gates(bytes: &[u8], cold: bool, alloc: Alloc<'_>) -> Result<(), String> {
    if bytes.starts_with(b"MZ") {
        return check_pe(bytes, cold);
    }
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
    #[cfg(windows)]
    let system_root = std::env::var_os("SystemRoot").ok_or("SystemRoot must be set")?;
    let env: &[(&str, &OsStr)] = &[
        #[cfg(windows)]
        ("SystemRoot", system_root.as_os_str()),
    ];
    let ended = child::run_logged(&[path_arg(&path)?], tmp.path(), env, &log, SHIM_TIMEOUT)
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

fn executable(name: &str) -> String {
    let suffix = std::env::consts::EXE_SUFFIX;
    if cfg!(windows) && !name.rsplit_once('.').is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("exe")) {
        format!("{name}{suffix}")
    } else {
        name.to_owned()
    }
}

fn discovered_shim(binary: &Path) -> Result<Option<PathBuf>, String> {
    let path = binary.with_file_name(executable(FACT_SHIM));
    match path.symlink_metadata() {
        Ok(_) => Ok(Some(path)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => path_result(&path, Err(error)),
    }
}

fn verify_companions(binary: &Path) -> Result<(Option<String>, Option<String>), String> {
    let launcher = tag_store::file_digest(&binary.with_file_name(blaze_paths::LAUNCHER_BIN))?;
    let shim = binary.with_file_name(FACT_SHIM);
    let digest = tag_store::file_digest(&shim)?;
    if digest.is_some() {
        check_fact_shim(&shim)?;
        if tag_store::file_digest(&shim)? != digest {
            return Err(format!("{} changed during verification", shim.display()));
        }
    }
    Ok((launcher, digest))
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

    fn build(&self, compiler: &Path, tree: &Path, ask: &Verify) -> Result<PathBuf, String> {
        let mut cmd = Command::new(compiler);
        cmd.current_dir(tree).args(["build", "-p"]).arg(&ask.package)
            .arg("--bin").arg(&ask.bin).arg("--out-dir").arg(&self.out).args(ask.mode.flags());
        if let Some(target) = &ask.target {
            cmd.arg("--target").arg(target);
        }
        #[cfg(not(windows))]
        {
            let label = path_arg(&self.out)?;
            let stats = watch::run_with_stall_watchdog(
                &label, &mut cmd, &self.home, &self.log, ask.timeout, Duration::from_secs(30),
            ).map_err(|error| error.to_string())?;
            if !stats.success {
                return Err(log_error(&self.log, "verification build failed"));
            }
        }
        #[cfg(windows)]
        {
            // The process-group watchdog requires Unix. Use the logged child
            // runner and seed only the verified shelf in each fresh home.
            let home = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME"))
                .ok_or("USERPROFILE or HOME must be set")?;
            let path = std::env::var_os("PATH").filter(|p| !p.is_empty()).ok_or("PATH must be set")?;
            let system = std::env::var_os("SystemRoot").ok_or("SystemRoot must be set")?;
            let source = match std::env::var_os(blaze_paths::env_vars::BLAZE_HOME).filter(|v| !v.is_empty()) {
                Some(base) => PathBuf::from(base).join(blaze_paths::home::names::TOOLCHAIN),
                None => Path::new(&home).join(blaze_paths::home::TOOLCHAIN),
            };
            let dest = self.home.join(blaze_paths::home::names::TOOLCHAIN);
            if !pinned_toolchain::seed_pinned_toolchain_shelf(tree, &source, &dest)? {
                return Err(format!("missing or invalid pinned Blaze toolchain in {}", source.display()));
            }
            cmd.args(["--offline", "--workers", "1"]);
            let mut argv = vec![path_arg(compiler)?];
            for arg in cmd.get_args() {
                argv.push(arg.to_str().ok_or("non-UTF-8 build argument")?.to_owned());
            }
            let env = [
                ("SystemRoot", system.as_os_str()), ("USERPROFILE", home.as_os_str()),
                ("TEMP", self.home.as_os_str()), ("TMP", self.home.as_os_str()),
                ("HOME", home.as_os_str()), ("PATH", path.as_os_str()),
                ("TERM", OsStr::new("dumb")), ("LANG", OsStr::new("C.UTF-8")),
                (blaze_paths::env_vars::BLAZE_HOME, self.home.as_os_str()),
            ];
            let ended = child::run_logged(&argv, tree, &env, &self.log, ask.timeout)
                .map_err(|why| log_error(&self.log, &why))?;
            expect_exit(ended, 0, &self.log)?;
        }
        let binary = self.out.join(executable(&ask.bin));
        if !path_result(&binary, binary.symlink_metadata())?.is_file() {
            return Err(format!("{} is not a regular build artifact", binary.display()));
        }
        Ok(binary)
    }
}

fn stage_siblings(bootstrap: &Path, out: &Path) -> Result<(), String> {
    for name in [blaze_paths::LAUNCHER_BIN, FACT_SHIM] {
        let name = executable(name);
        let source = bootstrap.with_file_name(&name);
        let dest = out.join(&name);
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
        ("x86_64", "macos") => Some("x86_64-apple-darwin"),
        ("aarch64", "linux") if cfg!(target_env = "gnu") => Some("aarch64-unknown-linux-gnu"),
        ("x86_64", "linux") if cfg!(target_env = "gnu") => Some("x86_64-unknown-linux-gnu"),
        ("aarch64", "linux") if cfg!(target_env = "musl") => Some("aarch64-unknown-linux-musl"),
        ("x86_64", "linux") if cfg!(target_env = "musl") => Some("x86_64-unknown-linux-musl"),
        ("aarch64", "windows") if cfg!(target_env = "msvc") => Some("aarch64-pc-windows-msvc"),
        ("x86_64", "windows") if cfg!(target_env = "msvc") => Some("x86_64-pc-windows-msvc"),
        (_, _) => None,
    }
}

fn hc13_digest(path: &Path) -> Result<([u8; 32], u64), String> {
    if !path_result(path, path.symlink_metadata())?.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    let mut hash = Hasher::new();
    let mut size = 0u64;
    file_chunks::visit(path, |bytes| {
        let len = u64::try_from(bytes.len()).map_err(|error| error.to_string())?;
        size = size.checked_add(len).ok_or("artifact size overflow")?;
        hash.update(bytes);
        Ok(())
    })?;
    if size == 0 {
        return Err(format!("{} is empty", path.display()));
    }
    Ok((hash.finalize(), size))
}

impl Built {
    fn supplied(path: &Path) -> Result<Self, String> {
        let path = path_result(path, path.canonicalize())?;
        if !path_result(&path, path.metadata())?.is_file() {
            return Err(format!("{} must be a regular file", path.display()));
        }
        Ok(Self { path, profile_captured: false, wall_ms: 0.0, cpu_ms: None, rss_mb: None })
    }

    fn measured(path: PathBuf, stats: &watch::Stats) -> Result<Self, String> {
        if !path_result(&path, path.symlink_metadata())?.is_file() {
            return Err(format!("{} is not a regular build output", path.display()));
        }
        Ok(Self {
            path, profile_captured: false, wall_ms: stats.wall_ms, cpu_ms: stats.cpu_ms, rss_mb: stats.rss_mb,
        })
    }
}


fn profile_in_stage(modified: SystemTime, stage_start: SystemTime, stage_end: SystemTime) -> bool {
    let tolerance = Duration::from_secs(1);
    !stage_start.duration_since(modified).is_ok_and(|age| age > tolerance)
        && stage_end.checked_add(tolerance).is_some_and(|latest| modified <= latest)
}

impl Pipeline<'_> {
    fn bootstrap(&self) -> Result<(Option<Built>, Built), String> {
        let ask = self.ask;
        let supplied = ask.stage0.as_deref().map(Built::supplied).transpose()?;
        if let Some(path) = &ask.stage1 {
            return Ok((supplied, Built::supplied(path)?));
        }
        let zero = if let Some(binary) = supplied {
            binary
        } else {
            let stage = Stage::create(self.work, "stage0", "home-s0")?;
            let binary = stage.out.join("mblaze");
            let driver = stage.out.join("mblaze-bootstrap");
            let mut make = Command::new("make");
            make.current_dir(self.tree).arg("-C").arg(self.tree.join("tools/mblaze"))
                .arg(format!("-j{}", ask.jobs)).args(["mblaze-parallel", "bootstrap"])
                .arg(format!("CC={}", ask.cc)).arg(format!("OUT={}", path_arg(&binary)?))
                .arg(format!("BOOTSTRAP_OUT={}", path_arg(&driver)?)).arg("SANFLAGS=");
            let stats = self.execute("stage0", &mut make, &stage.home)?;
            Built::measured(binary, &stats)?
        };
        let driver = match &ask.stage0_driver {
            Some(path) => path_result(path, path.canonicalize())?,
            None => zero.path.with_file_name("mblaze-bootstrap"),
        };
        let stage = Stage::create(self.work, "stage1", "home-s1")?;
        let mut link = Command::new(driver);
        link.current_dir(self.tree).args(["--stage1-link", "--cc"]).arg(&ask.cc)
            .arg("--jobs").arg(ask.jobs.to_string()).arg("--mblaze-bin").arg(&zero.path)
            .arg("--out-dir").arg(self.work);
        let stats = self.execute("stage1", &mut link, &stage.home)?;
        Ok((Some(zero), Built::measured(stage.out.join("blaze-bootstrap"), &stats)?))
    }

    fn build(&self, number: u8, compiler: &Path) -> Result<(Built, Option<perf::Perf>), String> {
        let label = if number == 1 { "hop1".to_owned() } else { format!("stage{number}") };
        let stage = Stage::create(self.work, &label, &format!("home-s{number}"))?;
        let mut cmd = Command::new(compiler);
        cmd.current_dir(self.tree).args(["build", "-p"]).arg(&self.ask.package)
            .arg("--bin").arg(&self.ask.bin).arg("--out-dir").arg(&stage.out);
        if let Some(target) = self.ask.target.as_deref().filter(|t| *t != "native") {
            cmd.arg("--target").arg(target);
        }
        if number == 2 {
            // blaze-bootstrap has its own disk function cache and no bundle flag.
            cmd.arg("--cache-dir").arg(stage.home.join("functions"));
        } else {
            cmd.arg("--bundle=all");
            if let Some(profile) = &self.ask.pgo_profile {
                cmd.arg("--pgo-profile").arg(profile);
            }
        }
        let source = self.tree.join(blaze_paths::checkout::PROFILE);
        // The CLI profile is shared across runs. Never unlink another build's output.
        let snapshot = || {
            match source.symlink_metadata() {
                Ok(meta) if meta.is_file() => {}
                Ok(_) => return Err(format!("{label}: expected a regular {}", source.display())),
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(error) => return path_result(&source, Err(error)),
            }
            let mut file = path_result(&source, File::open(&source))?;
            let meta = path_result(&source, file.metadata())?;
            let modified = path_result(&source, meta.modified())?;
            let mut bytes = Vec::new();
            path_result(&source, file.read_to_end(&mut bytes))?;
            let stamp = (meta.len(), modified, blaze_blake3::hash(&bytes));
            Ok(Some((stamp, bytes)))
        };
        let before = snapshot()?.map(|(stamp, _)| stamp);
        let stage_start_wall = SystemTime::now();
        let cold = self.execute(&label, &mut cmd, &stage.home)?;
        let stage_end = SystemTime::now();
        let mut binary = Built::measured(stage.out.join(&self.ask.bin), &cold)?;
        // Only a compiler that emitted no bootstrap markers may use the CLI file.
        let profile = match cold.bootstrap_profile.filter(|_| number != 1) {
            Some(markers) => markers,
            None => {
                let (after, bytes) = snapshot()?
                    .ok_or_else(|| format!("{label}: missing profile {}", source.display()))?;
                if before == Some(after) {
                    return Err(format!("{label}: unchanged profile {}", source.display()));
                }
                let modified = after.1;
                if before.is_some_and(|(_, prior, _)| modified < prior)
                    || !profile_in_stage(modified, stage_start_wall, stage_end)
                {
                    return Err(format!("{label}: stale or future profile {} modified {modified:?}, stage {stage_start_wall:?}..={stage_end:?}", source.display()));
                }
                let text = String::from_utf8(bytes)
                    .map_err(|error| format!("{label}: {}: {error}", source.display()))?;
                if text.lines().any(|line| line.trim_start().starts_with("bootstrap phase=")) {
                    return Err(format!("{label}: expected CLI profile in {}, got bootstrap markers", source.display()));
                }
                text
            }
        };
        let archive = self.work.join(format!("{label}.profile.txt"));
        let mut report = perf::analyze(
            &profile, cold.wall_ms, None, None, cold.rss_mb, cold.cpu_ms, self.cores,
        ).map_err(|error| format!("{}: {error}", archive.display()))?;
        path_result(&archive, atomic::write(&archive, profile.as_bytes()))?;
        binary.rss_mb = report.rss_mb;
        binary.profile_captured = true;
        if number == 1 {
            stage_siblings(compiler, &stage.out)?;
            return Ok((binary, Some(report)));
        }
        if number == 4 {
            stage_siblings(compiler, &stage.out)?;
            return Ok((binary, None));
        }
        let digest = hc13_digest(&binary.path)?;
        let warm = self.execute(&format!("{label}-warm"), &mut cmd, &stage.home)?;
        if hc13_digest(&binary.path)? != digest {
            return Err(format!("{label} executable changed on the warm no-op build"));
        }
        if number == 2 {
            if let Some(shim) = &self.ask.gates.fact_shim {
                path_result(shim, fs::copy(shim, stage.out.join(FACT_SHIM)))?;
            }
        }
        stage_siblings(compiler, &stage.out)?;
        if number == 2 {
            // A fresh Stage 1 contains only blaze-bootstrap. Both the JIT runner
            // and bundle assembly open blaze-launcher beside the new CLI.
            for name in ["blaze-launcher", FACT_SHIM] {
                let dest = stage.out.join(name);
                if path_result(&dest, dest.try_exists())? {
                    continue;
                }
                let mut sibling = Command::new(compiler);
                sibling.current_dir(self.tree).args(["build", "-p", name, "--bin", name, "--out-dir"])
                    .arg(&stage.out).arg("--cache-dir").arg(stage.home.join("functions"));
                self.execute(&format!("{label}-{name}"), &mut sibling, &stage.home)?;
                if !path_result(&dest, dest.symlink_metadata())?.is_file() {
                    return Err(format!("{} is not a regular build output", dest.display()));
                }
            }
        }
        report.warm_ms = Some(warm.wall_ms);
        report.probe_edit_ms = Some(self.edit_probe(number, &binary.path, &stage.home)?);
        Ok((binary, Some(report)))
    }

    fn edit_probe(&self, number: u8, compiler: &Path, home: &Path) -> Result<f64, String> {
        let label = format!("edit-probe-s{number}");
        let dir = self.work.join(&label);
        path_result(&dir, fs::create_dir(&dir))?;
        let src = dir.join("src");
        path_result(&src, fs::create_dir(&src))?;
        let manifest = dir.join("Cargo.toml");
        path_result(&manifest, fs::write(&manifest, r#"[package]
name = "edit-probe"
version = "0.1.0"
edition = "2024"
[workspace]
"#))?;
        let main = src.join("main.rs");
        let run = |step: &str, value: u32| -> Result<f64, String> {
            let source = format!(r#"fn value() -> u32 {{ {value} }}
fn main() {{ println!("probe: {{}}", value()); }}
"#);
            path_result(&main, fs::write(&main, source))?;
            let name = format!("{label}-{step}");
            let mut cmd = Command::new(compiler);
            cmd.current_dir(&dir).arg("run");
            let stats = self.execute(&name, &mut cmd, home)?;
            let log = self.work.join(&name);
            let out = log.with_extension("out");
            let stdout = path_result(&out, fs::read_to_string(&out))?;
            let expected = format!("probe: {value}");
            if !stdout.lines().any(|line| line == expected) {
                return Err(log_error(&log, &format!("{name} did not print {expected:?}")));
            }
            Ok(stats.wall_ms)
        };
        run("prime", 41)?;
        run("edit", 42)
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
    let bootstrap = path_result(&ask.blaze, ask.blaze.canonicalize())?;
    #[cfg(windows)]
    let tree = path_result(&ask.tree, std::path::absolute(&ask.tree))?;
    #[cfg(not(windows))]
    let tree = path_result(&ask.tree, ask.tree.canonicalize())?;
    path_result(&ask.work, fs::create_dir_all(&ask.work))?;
    // Windows canonicalize() prefixes a DOS path with `\\?\`, which is not
    // an ordinary drive-root path for the CLI's --out-dir or BLAZE_HOME.
    #[cfg(windows)]
    let work = path_result(&ask.work, std::path::absolute(&ask.work))?;
    #[cfg(not(windows))]
    let work = path_result(&ask.work, ask.work.canonicalize())?;
    let stage2 = Stage::create(&work, "stage2", "home-s2")?;
    let left = stage2.build(&bootstrap, &tree, ask)?;
    let a = read_artifact(&left)?;
    gate_binary(&left, &a.bytes, ask.gates.cold, alloc)?;
    stage_siblings(&bootstrap, &stage2.out)?;
    let stage3 = Stage::create(&work, "stage3", "home-s3")?;
    let right = stage3.build(&left, &tree, ask)?;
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

struct Pipeline<'a> {
    ask: &'a Hc13,
    tree: &'a Path,
    work: &'a Path,
    cores: f64,
}

impl Pipeline<'_> {
    fn execute(&self, label: &str, cmd: &mut Command, home: &Path) -> Result<watch::Stats, String> {
        let log = self.work.join(label);
        let stats = watch::run_with_stall_watchdog(
            label, cmd, home, &log, self.ask.stall, self.ask.progress,
        ).map_err(|error| error.to_string())?;
        if !stats.success {
            return Err(log_error(&log, &format!("{label} failed")));
        }
        Ok(stats)
    }

    fn smoke(&self, binary: &Path, tree_id: &str, home: &Path) -> Result<(), String> {
        let work = self.work.join("smoke-work");
        path_result(&work, fs::create_dir(&work))?;
        let input = json::object([
            ("blaze", json::text(&path_arg(binary)?)),
            ("tree", json::text(&path_arg(self.tree)?)),
            ("work", json::text(&path_arg(&work)?)),
        ]);
        let mut cmd = Command::new(binary);
        cmd.current_dir(self.tree).args(["run", "-q", "-p", "scripts", "--bin", "smoke", "--"])
            .arg(json::to_string(&input));
        self.execute("smoke", &mut cmd, home)?;
        let path = work.join("quote.txt");
        let quote = path_result(&path, fs::read_to_string(&path))?;
        let verify = json::object([("verify", json::object([
            ("quote", json::text(&quote)), ("tree", json::text(tree_id)),
        ]))]);
        let mut verifier = Command::new(binary);
        verifier.current_dir(self.tree).args(["run", "-q", "-p", "scripts", "--bin", "smoke", "--"])
            .arg(json::to_string(&verify));
        self.execute("smoke-verify", &mut verifier, home)?;
        let mut hash = blaze_sha256::Sha256::new();
        file_chunks::visit(binary, |chunk| {
            hash.update(chunk);
            Ok(())
        })?;
        let expected = Hex(&hash.finish()).to_string();
        let mut digests = quote.lines().filter_map(|line| line.strip_prefix("binary "));
        if digests.next() != Some(expected.as_str()) || digests.next().is_some() {
            return Err(format!("{}: expected exactly one binary SHA-256 {expected}", path.display()));
        }
        Ok(())
    }
}

struct Built {
    path: PathBuf,
    profile_captured: bool,
    wall_ms: f64,
    cpu_ms: Option<f64>,
    rss_mb: Option<f64>,
}

impl Built {
    fn record(&self, hash: &[u8; 32], bytes: u64) -> json::Value {
        json::object([
            ("blake3", json::text(&Hex(hash).to_string())),
            ("bytes", json::of(&bytes)),
            ("wall_ms", json::of(&self.wall_ms)),
            ("cpu_ms", json::of(&self.cpu_ms)),
            ("rss_mb", json::of(&self.rss_mb)),
        ])
    }

    fn digest_record(&self) -> Result<json::Value, String> {
        let (digest, size) = hc13_digest(&self.path)?;
        Ok(self.record(&digest, size))
    }

    fn gated_record(&self, cold: bool, alloc: Alloc<'_>) -> Result<([u8; 32], json::Value), String> {
        let artifact = read_artifact(&self.path)?;
        gate_binary(&self.path, &artifact.bytes, cold, alloc)?;
        let bytes = u64::try_from(artifact.bytes.len()).map_err(|e| format!("artifact size: {e}"))?;
        Ok((artifact.hash, self.record(&artifact.hash, bytes)))
    }
}

struct Checkout {
    commit: String,
    tree_id: String,
    tree_digest: String,
    dirty: bool,
}

struct VerifiedBuild {
    binary: PathBuf,
    hash: [u8; 32],
    launcher_digest: Option<String>,
    fact_shim_digest: Option<String>,
    checkout: Checkout,
}

impl Checkout {
    fn recheck(&mut self, tree: &Path) -> Result<(), String> {
        let after = checkout(tree)?;
        if self.commit != after.commit || self.tree_id != after.tree_id || self.tree_digest != after.tree_digest {
            return Err(format!("checkout changed during bootstrap in {}", tree.display()));
        }
        self.dirty |= after.dirty;
        Ok(())
    }
}

fn checkout(tree: &Path) -> Result<Checkout, String> {
    let git = |args: &[&str]| {
        let output = Command::new("git").current_dir(tree).args(args).output()
            .map_err(|e| format!("{}: git {args:?}: {e}", tree.display()))?;
        if !output.status.success() {
            return Err(format!("{}: git {args:?}: {}: {}", tree.display(), output.status,
                String::from_utf8_lossy(&output.stderr)));
        }
        Ok(output.stdout)
    };
    let id = |rev: &str| -> Result<String, String> {
        let raw = String::from_utf8(git(&["rev-parse", "--verify", rev])?).map_err(|e| e.to_string())?;
        let value = raw.trim();
        if !tag_store::git_id(value) {
            return Err(format!("invalid git {rev} digest {value:?}"));
        }
        Ok(value.into())
    };
    let commit = id("HEAD")?;
    let tree_id = id("HEAD^{tree}")?;
    let tree_digest = Hex(&blaze_blake3::hash(&git(&["ls-tree", "-r", "-z", "--full-tree", "HEAD"])?)).to_string();
    let dirty = !git(&["status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none"])?.is_empty();
    Ok(Checkout { commit, tree_id, tree_digest, dirty })
}

const RECEIPT_SCHEMA: &str = "blaze-hc13-promotion-receipt/v1";

struct Promotion {
    tree: String,
    dirty: bool,
    stages: json::Value,
    fixpoint_equal: bool,
    smoke_passed: bool,
    stage2: perf::Perf,
    stage3: perf::Perf,
    baseline: BaselineStatus,
    full_chain_built: bool,
    profile_captured: bool,
    pgo_profile_blake3: Option<String>,
    regressions: Vec<json::Value>,
}

impl Promotion {
    fn regression_passed(&self, ask: &Hc13) -> bool {
        matches!(self.baseline, BaselineStatus::Compared { .. })
            || (ask.allow_missing_baseline && matches!(self.baseline, BaselineStatus::Missing { .. }))
    }

    fn promotable(&self, ask: &Hc13) -> bool {
        self.fixpoint_equal && self.smoke_passed && !self.dirty && self.profile_captured
            && self.regression_passed(ask) && (self.full_chain_built || ask.allow_external_stages)
    }

    fn receipt(&self, ask: &Hc13) -> Result<json::Value, String> {
        let baseline_stratum = match &self.baseline {
            BaselineStatus::Missing { .. } => self.stage2.stratum(),
            BaselineStatus::Compared { stratum, .. } | BaselineStatus::Regressed { stratum, .. } => stratum.clone(),
        };
        let flags = [("stage2", &self.stage2), ("stage3", &self.stage3)].into_iter()
            .flat_map(|(stage, p)| p.flags().into_iter().map(move |flag| json::text(&format!("{stage}: {flag}"))));
        Ok(json::object([
            ("schema", json::text(RECEIPT_SCHEMA)),
            ("generated_utc", json::text(&blaze_script::utc_now())),
            ("git_tree_digest", json::text(&self.tree)),
            ("git_dirty", json::of(&self.dirty)),
            ("package", json::text(&ask.package)),
            ("bin", json::text(&ask.bin)),
            ("pgo_profile", json::of(&ask.pgo_profile.as_deref().map(path_arg).transpose()?)),
            ("pgo_profile_blake3", json::of(&self.pgo_profile_blake3)),
            ("pgo_profile_supplied", json::of(&self.pgo_profile_blake3.is_some())),
            ("pgo_cold_section_verified", json::of(&ask.gates.cold)),
            ("profile_captured", json::of(&self.profile_captured)),
            ("full_chain_built", json::of(&self.full_chain_built)),
            ("external_stage0", json::of(&ask.stage0.as_deref().map(path_arg).transpose()?)),
            ("external_stage0_driver", json::of(&ask.stage0_driver.as_deref().map(path_arg).transpose()?)),
            ("external_stage1", json::of(&ask.stage1.as_deref().map(path_arg).transpose()?)),
            ("allow_external_stages", json::of(&ask.allow_external_stages)),
            ("allow_missing_baseline", json::of(&ask.allow_missing_baseline)),
            ("stages", self.stages.clone()),
            ("fixpoint_equal", json::of(&self.fixpoint_equal)),
            ("run_smoke", json::of(&ask.run_smoke)),
            ("smoke_passed", json::of(&self.smoke_passed)),
            ("regression_passed", json::of(&self.regression_passed(ask))),
            ("promotable", json::of(&self.promotable(ask))),
            ("stage2_perf", self.stage2.json()),
            ("stage3_perf", self.stage3.json()),
            ("baseline_status", self.baseline.json()),
            ("baseline_stratum", json::text(&baseline_stratum)),
            ("baseline_revision", json::of(&self.baseline.revision())),
            ("regressions", json::list(self.regressions.iter().cloned())),
            ("speedup_flags", json::list(flags)),
        ]))
    }
}

// Canonicalize the longest existing prefix, rejecting dangling symlinks and
// unresolved parent traversals before creating anything.
fn resolved(path: &Path) -> Result<PathBuf, String> {
    let absolute = std::env::current_dir().map_err(|e| e.to_string())?.join(path);
    let mut tail = Vec::new();
    for ancestor in absolute.ancestors() {
        match ancestor.symlink_metadata() {
            Ok(_) => {
                let mut result = path_result(ancestor, ancestor.canonicalize())?;
                for name in tail.into_iter().rev() {
                    result.push(name);
                }
                return Ok(result);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                tail.push(ancestor.file_name().ok_or_else(|| format!("cannot resolve {}", path.display()))?);
            }
            Err(e) => return path_result(ancestor, Err(e)),
        }
    }
    Err(format!("cannot resolve {}", path.display()))
}

fn destinations(ask: &Hc13, tree: &Path, kpis: &Path) -> Result<(PathBuf, PathBuf), String> {
    build_destinations(ask, tree, kpis, "hc13-promotion-receipt.json", true)
}

fn build_destinations(ask: &Hc13, tree: &Path, kpis: &Path, receipt: &str, make: bool)
    -> Result<(PathBuf, PathBuf), String>
{
    let work = resolved(&ask.work)?;
    if work.starts_with(tree) {
        return Err(format!("work {} is inside checkout {}", work.display(), tree.display()));
    }
    if path_result(&work, work.try_exists())? && path_result(&work, fs::read_dir(&work))?.next().is_some() {
        return Err(format!("work {} must be empty", work.display()));
    }
    if make && ask.stage0.is_none() && ask.stage1.is_none() {
        for path in [tree, &work] {
            if !path_arg(path)?.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-./+".contains(&b)) {
                return Err(format!("unsafe Make path {}", path.display()));
            }
        }
    }
    let default_receipt = work.join(receipt);
    let out = ask.receipt_out.as_ref().unwrap_or(&default_receipt);
    let name = out.file_name().ok_or("receipt_out needs a filename")?;
    let parent = resolved(out.parent().ok_or("receipt_out needs a parent")?)?;
    let out = parent.join(name);
    if out.starts_with(tree) || out == resolved(kpis)? {
        return Err(format!("receipt_out {} conflicts with checkout or KPIs", out.display()));
    }
    if out.starts_with(&work) && out != default_receipt && !parent.starts_with(work.join("receipts")) {
        return Err(format!("receipt_out {} under work must be {} or inside receipts/", out.display(), default_receipt.display()));
    }
    for input in [&ask.stage0, &ask.stage0_driver, &ask.stage1].into_iter().flatten() {
        if out == resolved(input)? {
            return Err(format!("receipt_out conflicts with {}", input.display()));
        }
    }
    if !parent.starts_with(&work) && !path_result(&parent, parent.metadata())?.is_dir() {
        return Err(format!("receipt_out parent {} is not a directory", parent.display()));
    }
    match out.symlink_metadata() {
        Ok(_) => return Err(format!("receipt_out {} already exists", out.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return path_result(&out, Err(e)),
    }
    Ok((work, out))
}

fn read_ledger(path: &Path) -> Result<String, String> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(String::new()),
        Err(e) => return path_result(path, Err(e)),
    };
    let mut text = String::new();
    let limit = u64::try_from(perf::MAX_KPI_BYTES).map_err(|e| e.to_string())?;
    path_result(path, file.take(limit + 1).read_to_string(&mut text))?;
    if text.len() > perf::MAX_KPI_BYTES {
        return Err(format!("{} exceeds 256 MiB", path.display()));
    }
    Ok(text)
}

fn prepare_pipeline<'a>(ask: &'a Hc13, tree: &'a Path, work: &'a Path, out: &Path)
    -> Result<Pipeline<'a>, String>
{
    path_result(work, fs::create_dir_all(work))?;
    if resolved(work)? != work || path_result(work, fs::read_dir(work))?.next().is_some() {
        return Err(format!("work {} changed during setup", work.display()));
    }
    let parent = out.parent().ok_or("receipt_out needs a parent")?;
    if parent.starts_with(work) && parent != work {
        path_result(parent, fs::create_dir_all(parent))?;
    }
    Ok(Pipeline { ask, tree, work, cores: logical_cores()? })
}

fn logical_cores() -> Result<f64, String> {
    let cores = std::thread::available_parallelism().map_err(|e| format!("logical cores: {e}"))?;
    Ok(f64::from(u32::try_from(cores.get()).map_err(|e| format!("logical cores: {e}"))?))
}

fn workspace_version(tree: &Path) -> Result<String, String> {
    let path = tree.join("crates/blaze-cli/RELEASE");
    let hint = r#"pass --version <ver> or "version": "<ver>" explicitly"#;
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}, {hint}", path.display()))?;
    let version = text.trim();
    tag_store::validate_version(version)
        .map_err(|e| format!("{}: {}, {hint}", path.display(), e.0))?;
    Ok(version.into())
}

const DIRTY_PUBLICATION: &str = "refusing to publish bootstrap binary from dirty git tree";

fn run_bootstrap(request: &BootstrapAsk, alloc: Alloc<'_>) -> Result<(), String> {
    use tag_store::BootstrapProvenance;

    let ask = &request.build;
    // Preserve store components so publication can reject symlink ancestors.
    let store = match &request.store {
        Some(path) => path.clone(),
        None => tag_store::default_store()?,
    };
    let target = host_target().ok_or("unsupported bootstrap host triple")?;
    let version = match &request.version {
        Some(version) => version.clone(),
        None => workspace_version(&ask.tree)?,
    };
    let selector = match &request.mode {
        BootstrapMode::FromScratch => {
            if !ask.allow_missing_baseline {
                let kpis = ask.tree.join(&ask.kpis_path);
                let ledger = read_ledger(&kpis)?;
                let cores = logical_cores()?;
                if !perf::has_baseline(&ledger, &ask.package, cores)? {
                    return Err(format!("no complete cold nominal KPI baseline for {} ({cores} cores) in {}. Supply --kpis-path <path> or --allow-missing-baseline",
                        ask.package, kpis.display()));
                }
            }
            let build = run_hc13(ask, alloc)?;
            let entry = tag_store::publish(&store, &build, &version, target, BootstrapProvenance::FromScratch, true)?;
            return writeln!(io::stdout().lock(), "published Stage-3 {} as latest", entry.binary_digest)
                .map_err(|e| e.to_string());
        }
        BootstrapMode::FromPrior(selector) => selector,
    };
    let prior = tag_store::resolve(&store, selector, target)?;
    let tree = path_result(&ask.tree, ask.tree.canonicalize())?;
    let (work, out) = build_destinations(ask, &tree, &tree.join(&ask.kpis_path), "bootstrap-hop-receipt.json", false)?;
    let mut git = checkout(&tree)?;
    let pipeline = prepare_pipeline(ask, &tree, &work, &out)?;
    let compiler = prior.materialize(&work)?;
    let (built, report) = pipeline.build(1, &compiler)?;
    let perf = report.ok_or("missing hop performance measurements")?;
    let (hash, _) = built.gated_record(ask.gates.cold, alloc)?;
    if let Some(shim) = &ask.gates.fact_shim {
        check_fact_shim(shim)?;
    }
    let (launcher_digest, fact_shim_digest) = verify_companions(&built.path)?;
    let run_smoke = || -> Result<(), String> {
        let home = work.join("home-s1");
        let hello = work.join("hello.rs");
        path_result(&hello, fs::write(&hello, r#"fn main() { println!("hello bootstrap"); }"#))?;
        let mut cmd = Command::new(&built.path);
        cmd.current_dir(&work).arg("run").arg(&hello);
        pipeline.execute("hello", &mut cmd, &home)?;
        let stdout = work.join("hello.out");
        if path_result(&stdout, fs::read_to_string(&stdout))?.trim() != "hello bootstrap" {
            return Err(log_error(&work.join("hello"), "unexpected hello.rs stdout"));
        }
        pipeline.smoke(&built.path, &git.tree_id, &home)
    };
    let smoke = ask.run_smoke.then(run_smoke);
    git.recheck(&tree)?;
    let parent = out.parent().ok_or("receipt_out needs a parent")?;
    if path_result(parent, parent.canonicalize())? != parent {
        return Err(format!("receipt parent {} changed during bootstrap", parent.display()));
    }
    let profile = path_arg(&work.join("hop1.profile.txt"))?;
    let build = VerifiedBuild { binary: built.path, hash, launcher_digest, fact_shim_digest, checkout: git };
    let parent_digest = prior.entry.binary_digest;
    let provenance = BootstrapProvenance::FromPrior { parent_digest: parent_digest.clone() };
    let skipped = if build.checkout.dirty {
        Some(DIRTY_PUBLICATION)
    } else {
        match &smoke {
            None => Some("smoke disabled"),
            Some(Err(_)) => Some("smoke failed"),
            Some(Ok(())) => None,
        }
    };
    let published = match skipped {
        Some(_) => json::Value::Null,
        None => tag_store::publish(&store, &build, &version, target, provenance, true)?.json(),
    };
    let binary_digest = Hex(&build.hash).to_string();
    let receipt = json::object([
        ("schema", json::text("blaze-bootstrap-hop-receipt/v1")), ("mode", json::text("from_prior")),
        ("from_selector", json::text(selector.name())), ("parent_digest", json::text(&parent_digest)),
        ("git_commit", json::text(&build.checkout.commit)), ("tree_digest", json::text(&build.checkout.tree_digest)),
        ("git_dirty", json::of(&build.checkout.dirty)), ("binary_digest", json::text(&binary_digest)),
        ("profile_path", json::text(&profile)), ("perf", perf.json()),
        ("smoke_passed", json::of(&matches!(&smoke, Some(Ok(()))))), ("published", published),
        ("publish_skipped_reason", json::of(&skipped)),
    ]);
    path_result(&out, atomic::publish_with(&out, false, |file| {
        file.write_all(json::to_string_pretty(&receipt).as_bytes())
    }))?;
    if build.checkout.dirty {
        return Err(DIRTY_PUBLICATION.into());
    }
    if let Some(result) = smoke {
        result?;
    }
    let action = if skipped.is_some() { "built without publication" } else { "published" };
    writeln!(io::stdout().lock(), "bootstrap from {} {action} {} smoke_passed={} receipt={}",
        selector.name(), binary_digest, ask.run_smoke, out.display()).map_err(|e| e.to_string())
}

fn run_hc13(ask: &Hc13, alloc: Alloc<'_>) -> Result<VerifiedBuild, String> {
    let tree = path_result(&ask.tree, ask.tree.canonicalize())?;
    let kpis = tree.join(&ask.kpis_path);
    let (work, out) = destinations(ask, &tree, &kpis)?;
    let mut git = checkout(&tree)?;
    let ledger = read_ledger(&kpis)?;
    let pgo_digest = || ask.pgo_profile.as_ref().map(|path| {
        hc13_digest(&tree.join(path)).map(|(digest, _)| Hex(&digest).to_string())
    }).transpose();
    let pgo_profile_blake3 = pgo_digest()?;
    let pipeline = prepare_pipeline(ask, &tree, &work, &out)?;
    let parent = out.parent().ok_or("receipt_out needs a parent")?;
    let (zero, one) = pipeline.bootstrap()?;
    let stage0 = zero.as_ref().map(Built::digest_record).transpose()?.unwrap_or(json::Value::Null);
    let stage1 = one.digest_record()?;
    let (two, perf2) = pipeline.build(2, &one.path)?;
    let stage2 = two.digest_record()?;
    let stage2_perf = perf2.ok_or("missing stage2 performance measurements")?;
    if pgo_digest()? != pgo_profile_blake3 {
        return Err("PGO profile changed before Stage-3".into());
    }
    let (three, perf3) = pipeline.build(3, &two.path)?;
    let stage3_perf = perf3.ok_or("missing stage3 performance measurements")?;
    let (hash3, stage3) = three.gated_record(ask.gates.cold, alloc)?;
    let (launcher3, shim3) = verify_companions(&three.path)?;
    if pgo_digest()? != pgo_profile_blake3 {
        return Err("PGO profile changed before Stage-4".into());
    }
    let (four, _) = pipeline.build(4, &three.path)?;
    let (hash4, stage4) = four.gated_record(ask.gates.cold, alloc)?;
    if let Some(shim) = &ask.gates.fact_shim {
        check_fact_shim(shim)?;
    }
    let (launcher4, shim4) = verify_companions(&four.path)?;
    let stages = json::object([
        ("stage0", stage0), ("stage1", stage1), ("stage2", stage2),
        ("stage3", stage3), ("stage4", stage4),
    ]);
    let (baseline, regressions) = perf::compare(&ledger, &ask.package, &stage2_perf, &stage3_perf)?;
    let smoke = if ask.run_smoke { pipeline.smoke(&three.path, &git.tree_id, &work.join("home-s3")) } else { Ok(()) };
    if pgo_digest()? != pgo_profile_blake3 {
        return Err("PGO profile changed during HC13".into());
    }
    for path in [&three.path, &four.path] {
        if !path_result(path, path.symlink_metadata())?.is_file() {
            return Err(format!("{} is no longer a regular build artifact", path.display()));
        }
    }
    let left = read_artifact(&three.path)?;
    let right = read_artifact(&four.path)?;
    if left.hash != hash3 || right.hash != hash4 {
        return Err("Stage-3 or Stage-4 changed after release verification".into());
    }
    let fixpoint_equal = left.hash == right.hash && left.bytes == right.bytes
        && launcher3 == launcher4 && shim3 == shim4;
    git.recheck(&tree)?;
    let report = Promotion {
        tree: git.tree_id.clone(), dirty: git.dirty, stages, fixpoint_equal,
        smoke_passed: ask.run_smoke && smoke.is_ok(), stage2: stage2_perf, stage3: stage3_perf,
        full_chain_built: ask.stage0.is_none() && ask.stage1.is_none(),
        profile_captured: two.profile_captured && three.profile_captured && four.profile_captured,
        pgo_profile_blake3, baseline, regressions,
    };
    let receipt = json::to_string_pretty(&report.receipt(ask)?);
    if path_result(parent, parent.canonicalize())? != parent {
        return Err(format!("receipt parent {} changed during HC13", parent.display()));
    }
    path_result(&out, atomic::publish_with(&out, false, |file| file.write_all(receipt.as_bytes())))?;
    let regression = json::to_string(&report.baseline.json());
    writeln!(io::stdout().lock(),
        "Perf & Bottleneck Receipt\nstage2 {}\nstage3 {}\n>15% regression: {regression}\nfixpoint_equal={} smoke_passed={} git_dirty={} promotable={}\nreceipt: {}",
        report.stage2.summary(), report.stage3.summary(), report.fixpoint_equal, report.smoke_passed,
        report.dirty, report.promotable(ask), out.display()).map_err(|e| e.to_string())?;
    smoke?;
    if !report.promotable(ask) {
        return Err(format!("HC13 gate failed, see {}", out.display()));
    }
    Ok(VerifiedBuild {
        binary: three.path, hash: hash3, launcher_digest: launcher3, fact_shim_digest: shim3, checkout: git,
    })
}

fn receipt_selftest() -> Result<(), String> {
    let start = SystemTime::UNIX_EPOCH;
    let end = start + Duration::from_secs(10);
    if profile_in_stage(end + Duration::from_secs(2), start, end)
        || !profile_in_stage(end + Duration::from_secs(1), start, end)
    {
        return Err("incorrect future profile tolerance".into());
    }
    let value = input::read(r#"{"command":"hc13","work":"out","jobs":2}"#).map_err(|e| e.0)?;
    let Asked::Hc13(mut ask) = input::of::<Asked>(&value, "").map_err(|e| e.0)? else {
        return Err("expected hc13 receipt fixture".to_owned());
    };
    let built = Built {
        path: PathBuf::new(), profile_captured: true, wall_ms: 10.0, cpu_ms: Some(20.0), rss_mb: Some(4.0),
    };
    let sample = || perf::analyze("phases graph 1000000", 10.0, Some(2.0), Some(3.0), Some(4.0), Some(20.0), 2.0);
    let mut report = Promotion {
        tree: "a".repeat(40), dirty: false,
        stages: json::object([("stage0", json::Value::Null), ("stage3", built.record(&[0xab; 32], 42))]),
        fixpoint_equal: true, smoke_passed: true, stage2: sample()?, stage3: sample()?,
        baseline: BaselineStatus::Missing { reason: "no ledger".into() }, regressions: Vec::new(),
        full_chain_built: true, profile_captured: true, pgo_profile_blake3: None,
    };
    if report.promotable(&ask) || report.regression_passed(&ask) {
        return Err("missing baseline permitted promotion".into());
    }
    ask.allow_missing_baseline = true;
    if !report.promotable(&ask) {
        return Err("explicit missing baseline override failed".into());
    }
    for bits in 0u8..64 {
        report.full_chain_built = bits & 16 == 0;
        report.profile_captured = bits & 32 == 0;
        let baseline_revision = "test".to_owned();
        let stratum = report.stage2.stratum();
        report.baseline = if bits & 8 == 0 {
            BaselineStatus::Compared { baseline_revision, stratum, checked_metrics: 6 }
        } else {
            BaselineStatus::Regressed { baseline_revision, stratum, count: 1 }
        };
        report.dirty = bits & 1 != 0;
        report.fixpoint_equal = bits & 2 == 0;
        report.smoke_passed = bits & 4 == 0;
        report.regressions.clear();
        if bits & 8 != 0 {
            report.regressions.push(json::object([("metric", json::text("warm_ms"))]));
        }
        let object = json::parse(&json::to_string(&report.receipt(&ask)?)).map_err(|e| e.to_string())?;
        let stage = object.get("stages").and_then(|v| v.get("stage3")).ok_or("missing stage3")?;
        if object.get("schema").and_then(|v| v.as_str()) != Some(RECEIPT_SCHEMA)
            || !matches!(object.get("pgo_profile"), Some(json::Value::Null))
            || object.get("pgo_profile_supplied").and_then(|v| v.as_bool()) != Some(false)
            || stage.get("blake3").and_then(|v| v.as_str()) != Some("ab".repeat(32).as_str())
            || stage.get("bytes").and_then(|v| v.as_u64()) != Some(42)
            || object.get("regression_passed").and_then(|v| v.as_bool()) != Some(bits & 8 == 0)
            || object.get("promotable").and_then(|v| v.as_bool()) != Some(bits == 0)
        {
            return Err(format!("invalid serialized promotion receipt, failed gate mask {bits}"));
        }
    }
    report.dirty = false;
    report.fixpoint_equal = true;
    report.smoke_passed = true;
    report.profile_captured = true;
    ask.allow_external_stages = true;
    if report.promotable(&ask) {
        return Err("external override bypassed a measured regression".into());
    }
    report.baseline = BaselineStatus::Missing { reason: "no ledger".into() };
    report.regressions.clear();
    if !report.promotable(&ask) {
        return Err("explicit external stage override failed".into());
    }
    let tmp = TempDir::new("hc13-destinations-").map_err(|e| e.to_string())?;
    let root = resolved(tmp.path())?;
    let tree = root.join("checkout");
    path_result(&tree, fs::create_dir(&tree))?;
    let profile = tree.join("hot.blzpgo");
    path_result(&profile, fs::write(&profile, b""))?;
    if hc13_digest(&profile).is_ok() {
        return Err("accepted empty PGO profile".into());
    }
    path_result(&profile, fs::write(&profile, b"sample"))?;
    ask.pgo_profile = Some(profile.clone());
    report.pgo_profile_blake3 = Some(Hex(&hc13_digest(&profile)?.0).to_string());
    let receipt = report.receipt(&ask)?;
    let expected = Hex(&blaze_blake3::hash(b"sample")).to_string();
    if receipt.get("pgo_profile_blake3").and_then(|v| v.as_str()) != Some(expected.as_str())
        || receipt.get("pgo_profile_supplied").and_then(|v| v.as_bool()) != Some(true)
        || receipt.get("pgo_cold_section_verified").and_then(|v| v.as_bool()) != Some(false)
    {
        return Err("incorrect bundle PGO evidence".into());
    }
    let kpis = root.join("kpis.tab");
    ask.work = root.join("work");
    destinations(&ask, &tree, &kpis)?;
    ask.receipt_out = Some(ask.work.join("receipts/run/promotion.json"));
    destinations(&ask, &tree, &kpis)?;
    let existing = root.join("existing");
    path_result(&existing, fs::write(&existing, "original"))?;
    for collision in [
        tree.join("receipt"), kpis.clone(), existing, ask.work.join("stage3/blaze"),
        ask.work.join("stage0.out"), ask.work.join("stage3.profile.txt"), ask.work.join("home-s1"),
        ask.work.join("smoke-verify.err"), ask.work.join("edit-probe-s2"), ask.work.join("receipts"),
    ] {
        ask.receipt_out = Some(collision);
        if destinations(&ask, &tree, &kpis).is_ok() {
            return Err("accepted unsafe receipt_out".into());
        }
    }
    ask.receipt_out = None;
    ask.work = root.clone();
    if destinations(&ask, &tree, &kpis).is_ok() {
        return Err("accepted nonempty work".into());
    }
    #[cfg(unix)]
    {
        let alias = root.join("alias");
        path_result(&alias, std::os::unix::fs::symlink(&tree, &alias))?;
        ask.work = root.join("work");
        ask.receipt_out = Some(alias.join("receipt"));
        if destinations(&ask, &tree, &kpis).is_ok() {
            return Err("accepted receipt via checkout alias".into());
        }
        ask.receipt_out = None;
    }
    ask.work = tree.join("new");
    if destinations(&ask, &tree, &kpis).is_ok() || path_result(&ask.work, ask.work.try_exists())? {
        return Err("accepted or created work under checkout".into());
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn hc13_promotion_truth_table() -> Result<(), String> {
    receipt_selftest()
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

mod watch {
    use super::{log_error, path_result};
    use std::{
        collections::BTreeMap,
        fs::OpenOptions,
        path::Path,
        process::{Child, Command, Stdio},
        time::{Duration, Instant},
    };

    pub(super) struct Stats {
        pub(super) wall_ms: f64,
        pub(super) cpu_ms: Option<f64>,
        pub(super) rss_mb: Option<f64>,
        pub(super) success: bool,
        pub(super) bootstrap_profile: Option<String>,
    }

    // Darwin prints minutes and hundredths, Linux can prefix whole days.
    fn cpu_seconds(text: &str) -> Option<f64> {
        let (days, clock) = match text.split_once('-') {
            Some((days, clock)) => (days.parse::<u32>().ok()?, clock),
            None => (0, text),
        };
        let mut parts = clock.rsplit(':');
        let seconds = parts.next()?;
        let (whole, fraction) = seconds.split_once('.').unwrap_or((seconds, "0"));
        if !whole.bytes().all(|b| b.is_ascii_digit())
            || whole.is_empty() || fraction.is_empty() || !fraction.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let seconds = seconds.parse::<f64>().ok()?;
        let minutes = parts.next()?.parse::<u32>().ok()?;
        let hours = match parts.next() {
            Some(h) if minutes < 60 => h.parse::<u32>().ok()?,
            None if days == 0 => 0,
            Some(_) | None => return None,
        };
        if parts.next().is_some() || seconds >= 60.0 {
            return None;
        }
        Some(((f64::from(days) * 24.0 + f64::from(hours)) * 60.0 + f64::from(minutes)) * 60.0 + seconds)
    }

    #[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
    struct WorkerStart {
        ps_lstart: String,
        proc_start: Option<u64>,
    }

    #[derive(Clone, Copy, PartialEq)]
    struct Cpu {
        self_cpu: f64,
        activity_cpu: f64,
    }

    #[derive(Default)]
    struct Group {
        cpu: BTreeMap<(u32, WorkerStart), Cpu>,
        rss_mb: f64,
        workers: BTreeMap<u32, WorkerStart>,
    }

    impl Group {
        fn record_live(&mut self, leader: u32, live_workers: &mut BTreeMap<u32, WorkerStart>) -> Result<(), String> {
            if !self.cpu.keys().any(|(pid, _)| *pid == leader) {
                // The leader may have exited mid-poll. Keep both sets for survivor checks.
                live_workers.append(&mut self.workers);
                return Err(format!("ps missed group leader {leader}"));
            }
            *live_workers = std::mem::take(&mut self.workers);
            Ok(())
        }
    }

    enum Workers<'a> {
        Live(&'a BTreeMap<u32, WorkerStart>),
        AfterExit(&'a BTreeMap<u32, WorkerStart>),
    }

    // Resolve parent edges independently of ps row order, including workers
    // which started a new process group and the children of those workers.
    fn parse_group(
        text: &str, leader: u32, workers: Workers<'_>,
        refine: impl Fn(u32, Cpu) -> Result<Option<(Option<u64>, Cpu)>, String>,
    ) -> Result<Group, String> {
        let mut rows = BTreeMap::new();
        let mut children = BTreeMap::<u32, Vec<u32>>::new();
        let known = match workers {
            Workers::Live(known) | Workers::AfterExit(known) => known,
        };
        let mut pending = Vec::new();
        let mut members = Vec::new();
        for line in text.lines() {
            let malformed = || format!("unrecognized ps row {line:?}");
            let mut fields = line.split_whitespace();
            let mut id = || fields.next().ok_or_else(malformed)?.parse::<u32>().map_err(|_| malformed());
            let pid = id()?;
            let parent = id()?;
            let pgid = id()?;
            if fields.next().ok_or_else(malformed)?.starts_with('Z') {
                continue;
            }
            if let Some(expected) = known.get(&pid) {
                // Skip TIME and RSS, comparing the same normalized lstart fields we store.
                if fields.clone().skip(2).eq(expected.ps_lstart.split_whitespace()) {
                    pending.push((pid, Some(expected)));
                }
            }
            if rows.insert(pid, (fields, line)).is_some() {
                return Err(malformed());
            }
            children.entry(parent).or_default().push(pid);
            if pgid == leader || (pid == leader && matches!(workers, Workers::Live(_))) {
                members.push((pid, None));
            }
        }
        if text.is_empty() {
            return Err("ps returned an empty process table".into());
        }
        // A reaped leader's PID and group number can both be recycled.
        let leader_absent = !rows.contains_key(&leader);
        if leader_absent {
            if let Some(direct) = children.get(&leader) {
                members.extend(direct.iter().map(|&child| (child, None)));
            }
        }
        if matches!(workers, Workers::Live(_)) || leader_absent {
            pending.extend(members);
        }
        let mut group = Group::default();
        while let Some((pid, expected)) = pending.pop() {
            if let Some((mut fields, line)) = rows.get(&pid).cloned() {
                let malformed = || format!("unrecognized ps row {line:?}");
                let self_cpu = fields.next().and_then(cpu_seconds).ok_or_else(malformed)?;
                let rss = fields.next().ok_or_else(malformed)?.parse::<f64>().map_err(|_| malformed())?;
                let ps_lstart = fields.collect::<Vec<_>>().join(" ");
                if !rss.is_finite() || rss < 0.0 || ps_lstart.is_empty() || pid == 0 {
                    return Err(malformed());
                }
                let reading = refine(pid, Cpu { self_cpu, activity_cpu: self_cpu })?;
                if let Some(expected) = expected {
                    // A rejected detached root may still be reached via a confirmed parent.
                    if !matches!(reading, Some((born, _)) if born == expected.proc_start) {
                        continue;
                    }
                }
                rows.remove(&pid);
                // Group and parent edges survive an exit between ps and the procfs read.
                if let Some(descendants) = children.get(&pid) {
                    pending.extend(descendants.iter().map(|&child| (child, None)));
                }
                let Some((proc_start, cpu)) = reading else { continue };
                let start = WorkerStart { ps_lstart, proc_start };
                if pid != leader {
                    group.workers.insert(pid, start.clone());
                }
                group.cpu.insert((pid, start), cpu);
                group.rss_mb += rss / 1024.0;
            }
        }
        Ok(group)
    }

    #[cfg(target_os = "linux")]
    fn proc_sample(stat: &[u8]) -> Option<(u64, Cpu)> {
        // comm can contain spaces, ')' and non-UTF8 bytes. The suffix starts
        // at field 3 (state). Fields 14..=17 include waited children.
        let mut parts = stat.rsplitn(2, |byte| *byte == b')');
        let suffix = parts.next()?;
        let _comm = parts.next()?;
        let Ok(text) = std::str::from_utf8(suffix) else { return None };
        let mut fields = text.split_ascii_whitespace().skip(11);
        let mut ticks = || {
            let field = fields.next()?;
            if !field.bytes().all(|byte| byte.is_ascii_digit()) {
                return None;
            }
            let Ok(value) = field.parse::<u64>() else { return None };
            Some(value)
        };
        // Linux USER_HZ is 100 on both supported targets (x86_64 and aarch64).
        let own = ticks()?.saturating_add(ticks()?);
        let activity = own.saturating_add(ticks()?).saturating_add(ticks()?);
        // After cstime (17), skip fields 18..=21 to reach starttime (22).
        let Ok(start) = fields.nth(4)?.parse::<u64>() else { return None };
        let self_cpu = super::perf::u64_to_f64(own) / 100.0;
        let activity_cpu = super::perf::u64_to_f64(activity) / 100.0;
        Some((start, Cpu { self_cpu, activity_cpu }))
    }

    fn processes(leader: u32, workers: Workers<'_>, limit: Duration) -> Result<Group, String> {
        let output = blaze_script::run_within(
            &["/bin/ps", "-A", "-o", "pid=,ppid=,pgid=,state=,time=,rss=,lstart="],
            Path::new("."),
            limit,
        )?.ok_or_else(|| format!("ps timed out after {limit:?}"))?;
        if output.status != 0 {
            return Err(format!("ps {}: {}", output.status, String::from_utf8_lossy(&output.stderr)));
        }
        #[cfg(not(target_os = "linux"))]
        let refine = |_, cpu| Ok(Some((None, cpu)));
        #[cfg(target_os = "linux")]
        let refine = |pid, _| {
            let path = format!("/proc/{pid}/stat");
            match std::fs::read(&path) {
                Ok(stat) => {
                    let (ticks, cpu) = proc_sample(&stat).ok_or_else(|| format!("malformed {path}"))?;
                    Ok(Some((Some(ticks), cpu)))
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(error) => Err(format!("{path}: {error}")),
            }
        };
        parse_group(&String::from_utf8_lossy(&output.stdout), leader, workers, refine)
    }

    #[derive(Default)]
    struct Progress {
        previous: Group,
        last_progress: Option<Duration>,
        sample_gap: bool,
        high_water: BTreeMap<(u32, WorkerStart), f64>,
        cpu: f64,
        peak: f64,
        bytes: [u64; 2],
    }

    impl Progress {
        fn observe(&mut self, now: Duration, reading: Option<(Group, [u64; 2])>) -> Duration {
            let Some((group, length)) = reading else {
                // Preserve the last good reading, but never count a gap as idle time.
                self.sample_gap = true;
                return Duration::ZERO;
            };
            // Keep per-process maxima even across omissions from the live sample.
            // Waited children signal progress but have their own CPU maxima.
            for (id, sample) in &group.cpu {
                let slot = self.high_water.entry(id.clone()).or_default();
                let next = slot.max(sample.self_cpu);
                self.cpu += next - *slot;
                *slot = next;
            }
            self.peak = self.peak.max(group.rss_mb);
            if self.sample_gap || length != self.bytes || group.cpu != self.previous.cpu {
                self.last_progress = Some(now);
            }
            self.sample_gap = false;
            self.bytes = length;
            self.previous = group;
            now.saturating_sub(*self.last_progress.get_or_insert(now))
        }

        fn stats(&self, elapsed: Duration, success: bool) -> Stats {
            let sampled = !self.previous.cpu.is_empty();
            Stats {
                wall_ms: elapsed.as_secs_f64() * 1000.0,
                cpu_ms: sampled.then_some(self.cpu * 1000.0),
                rss_mb: sampled.then_some(self.peak),
                bootstrap_profile: None,
                success,
            }
        }
    }

    #[derive(Debug)]
    enum WatchError {
        Stalled(String),
        MonitoringUnavailable(String),
    }

    impl std::fmt::Display for WatchError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Self::Stalled(message) | Self::MonitoringUnavailable(message) => f.write_str(message),
            }
        }
    }

    impl std::error::Error for WatchError {}

    fn stop_group(pid: u32) -> Result<(), String> {
        let target = format!("-{pid}");
        match Command::new("/bin/kill").args(["-KILL", "--"]).arg(target).output() {
            Ok(output) if output.status.success() => Ok(()),
            Ok(output) => Err(format!("{}: {}", output.status, String::from_utf8_lossy(&output.stderr))),
            Err(error) => Err(error.to_string()),
        }
    }

    fn stop(child: &mut Child, log: &Path, live_workers: &BTreeMap<u32, WorkerStart>, mut cause: String) -> String {
        let pid = child.id();
        // Signal before reaping so the leader PID cannot have been reused.
        if let Err(error) = stop_group(pid) {
            cause.push_str(&format!("; group kill: {error}"));
        }
        if let Err(error) = child.kill() {
            cause.push_str(&format!("; kill: {error}"));
        }
        let sent = Instant::now();
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) if sent.elapsed() < Duration::from_secs(5) => std::thread::sleep(Duration::from_millis(10)),
                Ok(None) => {
                    cause.push_str("; leader still alive five seconds after kill");
                    break;
                }
                Err(error) => {
                    cause.push_str(&format!("; reap: {error}"));
                    break;
                }
            }
        }
        // Reparented descendants may no longer be reachable from the leader.
        match processes(pid, Workers::AfterExit(live_workers), Duration::from_secs(5)) {
            Ok(group) if group.cpu.is_empty() => {}
            Ok(group) => cause.push_str(&format!("; surviving workers (pid: start): {:?}", group.workers)),
            Err(error) => cause.push_str(&format!("; checking survivors: {error}; last workers (pid: start): {live_workers:?}")),
        }
        log_error(log, &cause)
    }

    #[derive(Default)]
    struct BootstrapTrace {
        line: Vec<u8>,
        previous: Option<(String, Duration)>,
        profile: String,
        done: bool,
    }

    impl BootstrapTrace {
        fn poll(&mut self, stderr: &mut impl std::io::Read, start: Instant) -> Result<(), String> {
            let mut buffer = [0u8; 8192];
            loop {
                let n = stderr.read(&mut buffer).map_err(|e| format!("stage2.err: {e}"))?;
                if n == 0 {
                    return Ok(());
                }
                let chunk = buffer.get(..n).ok_or("invalid stderr read size")?;
                for part in chunk.split_inclusive(|byte| *byte == b'\n') {
                    // Only short marker lines matter. Never buffer a whole diagnostic.
                    if self.line.len() <= 128 {
                        self.line.extend_from_slice(part);
                    }
                    if part.ends_with(b"\n") {
                        self.record(start.elapsed())?;
                    }
                }
            }
        }

        fn record(&mut self, now: Duration) -> Result<(), String> {
            if let Some(raw) = self.line.strip_prefix(b"blaze-bootstrap: phase=") {
                let name = std::str::from_utf8(raw).map_err(|e| format!("bootstrap phase: {e}"))?.trim_end();
                if self.done || name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
                    return Err(format!("unexpected bootstrap phase {name:?}"));
                }
                if let Some((phase, since)) = self.previous.take() {
                    self.profile.push_str(&format!("phases {phase} {}\n", now.saturating_sub(since).as_nanos()));
                }
                self.profile.push_str(&format!("bootstrap phase={name} at_ns={}\n", now.as_nanos()));
                self.done = name == "done";
                self.previous = Some((name.to_owned(), now));
            }
            self.line.clear();
            Ok(())
        }

        fn finish(mut self, start: Instant) -> Result<Option<String>, String> {
            if !self.line.is_empty() {
                self.record(start.elapsed())?;
            }
            if self.previous.is_none() {
                return Ok(None);
            }
            if !self.done || !self.profile.contains("phases ") {
                return Err("stage2: incomplete bootstrap trace, expected timed phases ending in phase=done".into());
            }
            Ok(Some(self.profile))
        }
    }

    pub(super) fn run_with_stall_watchdog(
        stage: &str, cmd: &mut Command, home: &Path, log: &Path, stall: Duration, progress: Duration,
    ) -> Result<Stats, Box<dyn std::error::Error>> {
        if !cfg!(unix) {
            return Err(format!("{stage}: process-group monitoring requires Unix").into());
        }
        let mut live_workers: BTreeMap<u32, WorkerStart> = BTreeMap::new();
        processes(std::process::id(), Workers::Live(&live_workers), Duration::from_secs(5))
            .and_then(|mut probe| probe.record_live(std::process::id(), &mut BTreeMap::new()))
            .map_err(|error| format!("{stage}: watchdog preflight failed: {error}"))?;
        let file = |ext: &str| {
            let path = log.with_extension(ext);
            let mut options = OpenOptions::new();
            #[cfg(unix)]
            std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
            path_result(&path, options.create_new(true).write(true).open(&path))
        };
        // Keep the original files open so monitoring survives renamed log paths.
        let stdout = file("out")?;
        let stderr = file("err")?;
        let log_bytes = || -> Result<[u64; 2], String> {
            let out = stdout.metadata().map_err(|e| format!("stdout metadata: {e}"))?;
            let err = stderr.metadata().map_err(|e| format!("stderr metadata: {e}"))?;
            Ok([out.len(), err.len()])
        };
        cmd.env_clear()
            .env("HOME", std::env::var_os("HOME").ok_or("missing HOME")?)
            .env("PATH", std::env::var_os("PATH").ok_or("missing PATH")?)
            .env("LANG", "C.UTF-8").env("TERM", "dumb")
            .env("BLAZE_NO_DAEMON", std::ffi::OsStr::new("1"))
            .env(blaze_paths::env_vars::BLAZE_HOME, home)
            .stdin(Stdio::null()).stdout(stdout.try_clone()?).stderr(stderr.try_clone()?);
        // A separate open keeps the byte offset across polls without sharing the writer's cursor.
        let mut trace = if stage == "stage2" {
            let path = log.with_extension("err");
            Some((path_result(&path, std::fs::File::open(&path))?, BootstrapTrace::default()))
        } else {
            None
        };
        #[cfg(unix)]
        std::os::unix::process::CommandExt::process_group(cmd, 0);
        let start = Instant::now();
        let mut child = cmd.spawn().map_err(|error| format!("{stage}: spawn {:?}: {error}", cmd.get_program()))?;
        let pid = child.id();
        let mut heartbeat = start;
        let mut observed = Progress::default();
        let mut trace_error: Option<String> = None;
        let mut sample_error = None;
        let mut failures = 0u32;
        const MAX_FAILURES: u32 = 20;
        let mut last_sample = start;
        const INTERVAL: Duration = Duration::from_millis(250);
        loop {
            let status = child.try_wait().map_err(|error| format!("{stage}: wait for {pid}: {error}"))?;
            // Poll after try_wait so the final read includes every write before exit.
            if let Some((reader, markers)) = &mut trace {
                if let Err(why) = markers.poll(reader, start) {
                    trace_error.get_or_insert(why);
                    trace = None;
                }
            }
            if let Some(status) = status {
                let mut stats = observed.stats(start.elapsed(), status.success());
                let deadline = Instant::now() + Duration::from_secs(2);
                loop {
                    let remaining = deadline.saturating_duration_since(Instant::now());
                    if remaining.is_zero() {
                        return Err(Box::new(WatchError::MonitoringUnavailable(format!(
                            "{stage}: could not confirm exit of all descendants of pid {pid} within 2s; last workers (pid: start): {live_workers:?}",
                        ))));
                    }
                    let survivors = processes(pid, Workers::AfterExit(&live_workers), remaining)
                        .map_err(|why| WatchError::MonitoringUnavailable(format!(
                            "{stage}: checking descendants of exited pid {pid}: {why}; last workers (pid: start): {live_workers:?}",
                        )))?;
                    if survivors.cpu.is_empty() {
                        break;
                    }
                    // A survivor may leave the group between exit checks.
                    live_workers = survivors.workers;
                    std::thread::sleep(Duration::from_millis(20).min(deadline.saturating_duration_since(Instant::now())));
                }
                if let Some(err) = trace_error {
                    return Err(Box::new(WatchError::MonitoringUnavailable(log_error(log, &err))));
                }
                if let Some((_, markers)) = trace {
                    stats.bootstrap_profile = markers.finish(start).map_err(|why| log_error(log, &why))?;
                }
                return Ok(stats);
            }
            // Faster exit polling for short warm probes avoids a 250 ms timing floor.
            if last_sample.elapsed() >= INTERVAL {
                last_sample = Instant::now();
                // A threshold crossing only triggers confirmation. Both samples
                // must show continuous inactivity, including both log files.
                for confirmation in [false, true] {
                    let reading = processes(pid, Workers::Live(&live_workers), Duration::from_secs(5)).and_then(|mut group| {
                        group.record_live(pid, &mut live_workers)?;
                        log_bytes().map(|bytes| (group, bytes))
                    });
                    let now = start.elapsed();
                    let idle = match reading {
                        Ok(sample) => {
                            failures = 0;
                            sample_error = None;
                            observed.observe(now, Some(sample))
                        }
                        Err(error) => {
                            if sample_error.is_none() {
                                eprintln!("{stage}: stall detection suspended: {error}");
                            }
                            observed.observe(now, None);
                            failures = failures.saturating_add(1);
                            if failures >= MAX_FAILURES {
                                if child.try_wait().map_err(|e| format!("{stage}: wait for {pid}: {e}"))?.is_some() {
                                    break;
                                }
                                let why = format!("{stage}: monitoring unavailable after {failures} consecutive sampling failures ({error}); refusing to kill pid {pid} without confirmed 0% CPU stall");
                                return Err(Box::new(WatchError::MonitoringUnavailable(why)));
                            }
                            sample_error = Some(error);
                            break;
                        }
                    };
                    if idle < stall || idle.is_zero() {
                        break;
                    }
                    if !confirmation {
                        continue;
                    }
                    if child.try_wait().map_err(|e| format!("{stage}: wait for {pid}: {e}"))?.is_some() {
                        break;
                    }
                    // Never signal individual PIDs from a stale snapshot.
                    let context = format!("{stage} pid={pid} elapsed={:?}", start.elapsed());
                    let why = format!("{context} stalled for {idle:?}: no CPU or log growth");
                    return Err(Box::new(WatchError::Stalled(stop(
                        &mut child, log, &live_workers, why,
                    ))));
                }
            }
            if heartbeat.elapsed() >= progress {
                let state = sample_error.as_ref().map_or_else(String::new, |error| format!(" (sampling unavailable: {error})"));
                eprintln!("{stage} elapsed={:.1}s cpu={:.2}s peak={:.1}MiB logs={:?}B{state}",
                    start.elapsed().as_secs_f64(), observed.cpu, observed.peak, observed.bytes);
                heartbeat = Instant::now();
            }
            let poll = if start.elapsed() < Duration::from_secs(1) { Duration::from_millis(2) } else { INTERVAL };
            std::thread::sleep(poll.min(INTERVAL.saturating_sub(last_sample.elapsed())));
        }
    }

    pub(super) fn selftest() -> Result<(), String> {
        let start = Instant::now();
        let mut reader = std::io::Cursor::new(b"diagnostic\nblaze-bootstrap: phase=gra".to_vec());
        let mut trace = BootstrapTrace::default();
        trace.poll(&mut reader, start)?;
        trace.poll(&mut reader, start)?;
        reader.get_mut().extend_from_slice(b"ph\nblaze-bootstrap: phase=done");
        trace.poll(&mut reader, start)?;
        let profile = trace.finish(start)?.ok_or("missing bootstrap trace")?;
        let mut incomplete = BootstrapTrace::default();
        incomplete.poll(&mut b"blaze-bootstrap: phase=graph\n".as_slice(), start)?;
        let mut cli = BootstrapTrace::default();
        cli.poll(&mut b"CLI\n".as_slice(), start)?;
        if !profile.contains("phases graph ") || !profile.contains("phase=done at_ns=")
            || incomplete.finish(start).is_ok() || cli.finish(start)?.is_some() {
            return Err("incorrect bootstrap stderr capture".into());
        }
        for (text, expected) in [("02:03.25", 123.25), ("12:13", 733.0), ("01:02:03", 3723.0), ("2-01:02:03", 176523.0)] {
            if cpu_seconds(text) != Some(expected) {
                return Err(format!("incorrect ps time {text}"));
            }
        }
        for text in ["NaN", "1:60", "1:2:3:4", "0:NaN", "-1:00", "01:00."] {
            if cpu_seconds(text).is_some() {
                return Err(format!("accepted invalid ps time {text}"));
            }
        }
        #[cfg(target_os = "linux")]
        if proc_sample(b"42 (a )\xff b) R 1 2 3 4 5 6 7 8 9 10 111 14 100 200 0 0 0 0 42")
            != Some((42, Cpu { self_cpu: 1.25, activity_cpu: 4.25 }))
            || proc_sample(b"42 (worker) S 0 1").is_some()
        {
            return Err("incorrect procfs CPU tick sample".to_owned());
        }
        let empty = BTreeMap::new();
        let surviving = parse_group(
            "4 1 4 S 00:01 512 leader\n6 4 6 S 00:00 256 parent\n7 6 7 S 00:02 256 child",
            4, Workers::Live(&empty),
            |pid, cpu| if pid == 6 { Ok(None) } else { Ok(Some((None, cpu))) },
        )?;
        if !surviving.workers.keys().copied().eq([7]) || !surviving.cpu.keys().map(|key| key.0).eq([4, 7]) {
            return Err("incorrect group after intermediate parent exited".into());
        }
        let known = BTreeMap::from([(6, WorkerStart { ps_lstart: "start A".into(), proc_start: Some(10) })]);
        for (stamp, born) in [("start A", None), ("start A", Some(11)), ("start B", Some(10))] {
            let rejected = parse_group(
                &format!("6 1 6 S 00:01 256 {stamp}\n7 6 7 S 00:02 256 unrelated"),
                4, Workers::AfterExit(&known),
                |pid, cpu| {
                    if pid != 6 || stamp != "start A" {
                        return Err(format!("unexpected procfs read for PID {pid} after detached PID reuse"));
                    }
                    Ok(born.map(|ticks| (Some(ticks), cpu)))
                },
            )?;
            if !rejected.cpu.is_empty() {
                return Err("retained a reused detached PID or its child".into());
            }
        }
        let parse_group = |text: &str, leader, workers: Workers<'_>| {
            parse_group(text, leader, workers, |_, cpu| Ok(Some((None, cpu))))
        };
        let group = parse_group(
            "7 6 7 S 00:00 256 start A\n6 4 6 S 00:00 256 start A\n4 1 4 S 00:01.25 512 start A\n5 1 4 S 01:00 1024 start A\n8 1 8 S 09:00 4096 start A",
            4, Workers::Live(&empty),
        )?;
        let mut tracked = known.clone();
        let mut missing = parse_group("5 1 4 S 01:00 512 start A", 4, Workers::Live(&tracked))?;
        if missing.record_live(4, &mut tracked).is_ok() || !tracked.keys().copied().eq([5, 6])
            || !parse_group("5 1 5 S 01:01 512 start A", 4, Workers::AfterExit(&tracked))?.workers.contains_key(&5)
            || !parse_group("7 4 7 S 00:01 256 start A", 4, Workers::AfterExit(&empty))?.workers.contains_key(&7)
        {
            return Err("lost workers when the leader exited mid-poll".into());
        }
        if group.rss_mb != 2.0 || group.cpu.values().map(|sample| sample.self_cpu).sum::<f64>() != 61.25
            || !group.workers.keys().copied().eq([5, 6, 7])
            || parse_group("4 1 4 S 00:00 256", 4, Workers::Live(&empty)).is_ok()
            || parse_group("4 1 4 S ? 0 start A", 4, Workers::Live(&empty)).is_ok()
            || parse_group("4 1 4 S 01:00 NaN start A", 4, Workers::Live(&empty)).is_ok()
            || !parse_group("7 1 7 S 00:00 256 start A", 4, Workers::AfterExit(&group.workers))?.workers.contains_key(&7)
        {
            return Err("incorrect process group sample".to_owned());
        }
        let zombies = parse_group(
            "5 1 4 Z 01:00 1024 start A\n7 1 7 Z+ 00:00 256 start A",
            4, Workers::AfterExit(&group.workers),
        )?;
        if !zombies.cpu.is_empty() || !zombies.workers.is_empty() {
            return Err("counted zombie workers as survivors".into());
        }
        let live = parse_group(
            "4 1 4 S 00:02 512 start A\n5 1 5 S 00:01 256 start A\n7 1 7 S 00:01 256 start A",
            4, Workers::Live(&group.workers),
        )?;
        if !live.workers.keys().copied().eq([5, 7]) {
            return Err("lost worker that detached between samples".to_owned());
        }
        let detached = live.workers;
        let next = parse_group("4 1 4 S 00:03 512 start A\n6 1 6 S 00:00 256 start A\n7 1 7 S 00:02 256 start A", 4, Workers::Live(&detached))?;
        if !next.workers.keys().copied().eq([7])
            || !parse_group("4 1 4 S 00:03 512 old\n7 1 7 S 00:02 256 start B", 4, Workers::Live(&detached))?.workers.is_empty()
            || !parse_group("4 1 4 S 00:03 512 new\n7 1 7 S 00:02 256 start B", 4, Workers::AfterExit(&detached))?.cpu.is_empty()
        {
            return Err("lost reparented worker or retained reused PID".to_owned());
        }
        let mut observed = Progress::default();
        let fast = observed.stats(Duration::from_millis(1), true);
        if fast.cpu_ms.is_some() || fast.rss_mb.is_some() {
            return Err("unsampled work reported measurements".to_owned());
        }
        let leader = || parse_group("4 1 4 S 00:02.25 512 start A", 4, Workers::Live(&empty));
        let worker = |clock: &str| parse_group(
            &format!("4 1 4 S 00:02.25 512 start A\n6 4 6 S {clock} 256 start A"), 4, Workers::Live(&empty),
        );
        let at = Duration::from_secs;
        if observed.observe(at(0), Some((worker("00:01.25")?, [0, 0]))) != at(0)
            || observed.observe(at(1), Some((worker("00:01")?, [0, 0]))) != at(0)
            || observed.observe(at(2), Some((leader()?, [0, 0]))) != at(0)
            || observed.observe(at(3), Some((worker("00:01.50")?, [0, 0]))) != at(0)
            || observed.cpu != 3.75
        {
            return Err("worker CPU counted twice after regression or disappearance".into());
        }
        let replacement = parse_group("4 1 4 S 00:02.25 512 start A\n6 4 6 S 00:00.25 256 start B", 4, Workers::Live(&empty))?;
        if observed.observe(at(4), Some((replacement, [0, 0]))) != at(0) || observed.cpu != 4.0 {
            return Err("reused PID inherited old worker CPU maximum".into());
        }
        // The child disappears before the parent waits. Only activity changes at reap.
        let mut reaped = leader()?;
        for sample in reaped.cpu.values_mut() {
            sample.activity_cpu += 0.25;
        }
        if observed.observe(at(5), Some((leader()?, [0, 0]))) != at(0)
            || observed.observe(at(6), Some((leader()?, [0, 0]))) != at(1)
            || observed.observe(at(7), Some((reaped, [0, 0]))) != at(0)
            || observed.cpu != 4.0
        {
            return Err("reaped child CPU must reset idle time without being billed twice".into());
        }
        let mut observed = Progress::default();
        if observed.observe(at(0), Some((group, [1, 0]))) != at(0)
            || observed.observe(at(5), Some((leader()?, [1, 0]))) != at(0)
            || observed.cpu != 62.25 || observed.peak != 2.0
            || observed.observe(at(9), Some((leader()?, [1, 0]))) != at(4)
            || observed.observe(at(10), None) != at(0)
            || observed.last_progress != Some(at(5))
            || observed.observe(at(20), Some((leader()?, [1, 0]))) != at(0)
            || observed.observe(at(21), Some((leader()?, [2, 0]))) != at(0)
            || observed.observe(at(26), Some((leader()?, [2, 0]))) != at(5)
            || observed.observe(at(26), Some((worker("00:00")?, [2, 0]))) != at(0)
            || observed.observe(at(31), Some((worker("00:00")?, [2, 0]))) != at(5)
            || observed.observe(at(31), Some((worker("00:00.01")?, [2, 0]))) != at(0)
            || observed.observe(at(36), Some((worker("00:00.01")?, [2, 0]))) != at(5)
            || observed.observe(at(36), Some((worker("00:00.01")?, [1, 1]))) != at(0)
        {
            return Err("watchdog requires continuous evidence of zero progress".to_owned());
        }
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn ps_clocks_and_group_accounting() -> Result<(), String> {
        selftest()
    }
}

fn main() {
    const USAGE: &str = "usage: bootstrap_fixpoint '<json>' | FILE | - | selftest | --work DIR [--from REF | --from-scratch] [--tree DIR] [--store DIR] [--version VER] [--no-smoke]";
    let args = std::env::args_os().skip(1).map(|arg| arg.into_string()
        .map_err(|_| InputError("arguments must be UTF-8".into()))).collect::<Result<Vec<_>, _>>();
    let asked = match args.and_then(|args| parse_args(&args)) {
        Ok(asked) => asked,
        Err(InputError(message)) => fail(SCRIPT, &format!("{message}\n{USAGE}")),
    };
    let alloc = Heap::process().alloc();
    let result = match asked {
        Asked::Bootstrap(ask) => run_bootstrap(&ask, alloc),
        Asked::Verify(ask) => run_verify(&ask, alloc),
        Asked::Hc13(ask) => run_hc13(&ask, alloc).map(|_| ()),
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

    // Minimal ARM64 console EXE with one .text section and an independent
    // import directory. Build the fixture without relying on the PE writer.
    fn pe_image(dll: &str, symbol: &str, timestamp: u32) -> Vec<u8> {
        let mut bytes = vec![0; 1024];
        put(&mut bytes, 0, b"MZ");
        word(&mut bytes, 0x3c, 0x80);
        put(&mut bytes, 0x80, b"PE\0\0");
        word(&mut bytes, 0x84, 0x0001_aa64); // ARM64, one section
        word(&mut bytes, 0x88, timestamp);
        word(&mut bytes, 0x94, 0x0022_00f0); // executable, PE32+ header
        let opt = 0x98;
        word(&mut bytes, opt, 0x20b);
        word(&mut bytes, opt + 16, 0x1000);
        wide(&mut bytes, opt + 24, 0x1_4000_0000);
        word(&mut bytes, opt + 32, 4096);
        word(&mut bytes, opt + 36, 512);
        word(&mut bytes, opt + 56, 8192);
        word(&mut bytes, opt + 60, 512);
        word(&mut bytes, opt + 68, 3); // console
        word(&mut bytes, opt + 108, 16);
        word(&mut bytes, opt + 120, 0x1010); // import directory
        word(&mut bytes, opt + 124, 40);
        word(&mut bytes, opt + 208, 0x1050); // IAT
        word(&mut bytes, opt + 212, 16);
        let section = opt + 240;
        put(&mut bytes, section, b".text");
        word(&mut bytes, section + 8, 512);
        word(&mut bytes, section + 12, 0x1000);
        word(&mut bytes, section + 16, 512);
        word(&mut bytes, section + 20, 512);
        word(&mut bytes, section + 36, 0x6000_0020);
        word(&mut bytes, TEXT, 0xd65f_03c0); // ret
        word(&mut bytes, TEXT + 0x10, 0x1040);
        word(&mut bytes, TEXT + 0x1c, 0x1060);
        word(&mut bytes, TEXT + 0x20, 0x1050);
        wide(&mut bytes, TEXT + 0x40, 0x10a0); // ILT
        wide(&mut bytes, TEXT + 0x50, 0x10a0); // IAT
        put(&mut bytes, TEXT + 0x60, dll.as_bytes());
        put(&mut bytes, TEXT + 0xa2, symbol.as_bytes());
        let sum = pe::compute_pe_checksum(&bytes, opt + 64).expect("small PE fixture");
        word(&mut bytes, opt + 64, sum);
        bytes
    }

    pub(super) fn windows(alloc: Alloc<'_>) -> Result<(), String> {
        let clean = pe_image("KERNEL32.dll", "ExitProcess", 0);
        check_release_gates(&clean, false, alloc)?;
        require_rejection(check_release_gates(&clean, true, alloc), "missing PGO cold section")?;
        for (dll, name, stamp, why) in [
            ("kernel32.dll", "ExitProcess", 1, "nonzero PE timestamp"),
            ("thirdparty.dll", "ExitProcess", 0, "unexpected dynamic library"),
            ("../kernel32.dll", "ExitProcess", 0, "unexpected dynamic library"),
            ("kernel32.dll", "__blaze_trap_stub", 0, "stub symbol"),
        ] {
            require_rejection(check_release_gates(&pe_image(dll, name, stamp), false, alloc), why)?;
        }
        require_rejection(check_release_gates(&clean[..500], false, alloc), "invalid PE32+")?;
        for (offset, value, why) in [
            (0x84, 0x0001_8664, "expected an ARM64"), // x86-64
            (0x94, 0x2022_00f0, "expected an ARM64"), // DLL
            (0x98 + 216, 0x1010, "unexpected PE delay imports"),
        ] {
            let mut other = clean.clone();
            word(&mut other, offset, value);
            if offset == 0x98 + 216 {
                word(&mut other, offset + 4, 40);
            }
            let sum = pe::compute_pe_checksum(&other, 0x98 + 64).expect("small PE fixture");
            word(&mut other, 0x98 + 64, sum);
            require_rejection(check_release_gates(&other, false, alloc), why)?;
        }
        let a = Artifact { hash: blaze_blake3::hash(&clean), bytes: clean };
        let left = Path::new("stage2.exe");
        let right = Path::new("stage3.exe");
        compare_binaries(left, &a, right, &a, alloc)?;
        let mut changed = a.bytes.clone();
        changed[TEXT] ^= 1;
        require_rejection(check_release_gates(&changed, false, alloc), "BadChecksum")?;
        let b = Artifact { hash: blaze_blake3::hash(&changed), bytes: changed };
        require_rejection(compare_binaries(left, &a, right, &b, alloc), "PE file offset 0x200")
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
        super::bootstrap_input_selftest()?;
        #[cfg(unix)]
        super::tag_store_selftest()?;
        super::hc13_input_selftest()?;
        fixpoint(alloc)?;
        super::watch::selftest()?;
        super::perf::selftest()?;
        super::receipt_selftest()?;
        release_gates(alloc)?;
        windows(alloc)?;
        #[cfg(unix)]
        fact_shim()?;
        writeln!(io::stdout().lock(), "bootstrap fixpoint selftest passed").map_err(|error| error.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::{Asked, input, selftest};

    #[test]
    fn bootstrap_input() -> Result<(), String> {
        super::bootstrap_input_selftest()
    }

    #[test]
    fn windows_release_and_comparison() {
        selftest::windows(blaze_own::testing::heap().alloc()).unwrap();
        assert_eq!(executable("blaze.EXE"), "blaze.EXE");
        assert_eq!(executable("blaze"), if cfg!(windows) { "blaze.exe" } else { "blaze" });
    }

    #[cfg(unix)]
    #[test]
    fn bootstrap_registry() -> Result<(), String> {
        super::tag_store_selftest()
    }

    #[test]
    fn streamed_hash_and_byte_diff() -> Result<(), String> {
        selftest::fixpoint(blaze_own::testing::heap().alloc())
    }

    #[test]
    fn binary_release_gates() -> Result<(), String> {
        selftest::release_gates(blaze_own::testing::heap().alloc())
    }

    #[cfg(unix)]
    #[test]
    fn fact_shim_must_refuse() -> Result<(), String> {
        selftest::fact_shim()
    }

    #[test]
    fn hc13_input() -> Result<(), String> {
        super::hc13_input_selftest()
    }

    #[test]
    fn input_is_command_specific() -> Result<(), String> {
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
        Ok(())
    }
}

/// Cold profile analysis stays independent of the build runner and filesystem.
mod perf {
    use blaze_script::json::{self, Value};
    use std::collections::BTreeMap;

    pub(super) fn u64_to_f64(value: u64) -> f64 {
        let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
        f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
            + f64::from(u32::from_le_bytes([a, b, c, d]))
    }

    struct Phase {
        name: String,
        wall_ms: f64,
        share_pct: f64,
    }

    #[derive(Default)]
    pub(super) struct Perf {
        cold_ms: f64,
        pub(super) warm_ms: Option<f64>,
        pub(super) probe_edit_ms: Option<f64>,
        pub(super) rss_mb: Option<f64>,
        phases: Vec<Phase>,
        entered_total: u64,
        wasted_entries: u64,
        wasted_ratio_pct: f64,
        bodies_max_single_ms: f64,
        bodies_lpt_tail_ratio: f64,
        avg_cores: Option<f64>,
        logical_cores: f64,
        serial_fraction: Option<f64>,
    }

    fn measurement(raw: &str) -> Result<f64, String> {
        let value = raw.parse::<f64>().map_err(|e| format!("measurement {raw:?}: {e}"))?;
        if !value.is_finite() || value < 0.0 {
            return Err(format!("invalid measurement {raw:?}"));
        }
        Ok(value)
    }

    fn resident_mib(raw: &str) -> Result<Option<f64>, String> {
        let mut words = raw.split_whitespace();
        let Some(amount) = words.next() else { return Err("missing most resident value".into()) };
        if amount == "unavailable" {
            return Ok(None);
        }
        let bytes = match words.next().unwrap_or("B").trim_end_matches([',', ')', ';']) {
            "B" => 1.0,
            "KB" | "kB" => 1_000.0,
            "MB" => 1_000_000.0,
            "GB" => 1_000_000_000.0,
            "TB" => 1_000_000_000_000.0,
            "KiB" => 1024.0,
            "MiB" => 1_048_576.0,
            "GiB" => 1_073_741_824.0,
            "TiB" => 1_099_511_627_776.0,
            unit => return Err(format!("unknown most resident unit {unit:?}")),
        };
        Ok(Some(measurement(amount)? * bytes / 1_048_576.0))
    }

    fn task_count(raw: &str) -> Result<u64, String> {
        raw.parse::<u64>().map_err(|e| format!("task count {raw:?}: {e}"))
    }

    pub(super) fn analyze(
        profile: &str, cold_ms: f64, warm_ms: Option<f64>, probe_edit_ms: Option<f64>, rss_mb: Option<f64>, cpu_ms: Option<f64>, cores: f64,
    ) -> Result<Perf, String> {
        if !cold_ms.is_finite() || cold_ms <= 0.0 || !cores.is_finite() || cores < 1.0 {
            return Err("profile requires positive measured wall time and core count".into());
        }
        let mut perf = Perf {
            cold_ms, warm_ms, probe_edit_ms, rss_mb, logical_cores: cores,
            avg_cores: cpu_ms.map(|ms| ms / cold_ms),
            ..Perf::default()
        };
        let mut phases = BTreeMap::<String, f64>::new();
        let mut record = |name: String, ms: f64| {
            if ms > 0.0 && !name.is_empty() {
                let prior = phases.entry(name).or_default();
                *prior = prior.max(ms);
            }
        };
        enum Table {
            Stages,
            Phases,
        }
        let mut recognized = false;
        let mut table = None;
        for raw in profile.lines() {
            let line = raw.trim();
            if line.starts_with("engine stages (entered, of which identical") {
                table = Some(Table::Stages);
            } else if line == "engine phases (stage, wave: planned, entered)" {
                table = Some(Table::Phases);
            } else if !raw.starts_with("  ") {
                table = None;
            } else if let (Some(kind), Some((label, counts))) = (&table, line.split_once(':')) {
                let mut words = counts.split_whitespace();
                let first = task_count(words.next().ok_or("missing first engine count")?)?;
                let second = task_count(words.next().ok_or("missing second engine count")?)?;
                let mut fields = label.split_whitespace();
                fields.next().ok_or("missing engine stage")?;
                match kind {
                    Table::Stages => {
                        perf.entered_total = perf.entered_total.checked_add(first).ok_or("task count overflow")?;
                        perf.wasted_entries = perf.wasted_entries.checked_add(second).ok_or("task count overflow")?;
                    }
                    Table::Phases => {
                        fields.next().ok_or("missing engine wave")?.parse::<u16>()
                            .map_err(|e| format!("engine wave {label:?}: {e}"))?;
                    }
                }
                if fields.next().is_some() || words.next().is_some() {
                    return Err(format!("unexpected engine row {line:?}"));
                }
                recognized = true;
            }
            if let Some(marker) = line.strip_prefix("bootstrap phase=") {
                recognized |= marker.split_whitespace().next() == Some("done");
            }
            if let Some(body) = line.strip_prefix("phases ") {
                for part in body.split('·').map(str::trim) {
                    if let Some(ns) = part.strip_prefix("runtime start to main ") {
                        recognized |= measurement(ns)? > 0.0;
                    } else if !part.starts_with("process start") && !part.starts_with("in main") && !part.contains("avg_cores=") {
                        if let Some((name, ns)) = part.rsplit_once(' ') {
                            record(format!("phase:{}", name.trim().replace(' ', "_")), measurement(ns)? / 1_000_000.0);
                        }
                    }
                }
            }
            if let Some((_, amount)) = line.split_once("most resident ") {
                if let Some(mib) = resident_mib(amount)? {
                    recognized = true;
                    perf.rss_mb = Some(perf.rss_mb.map_or(mib, |peak| peak.max(mib)));
                }
            }
            let mut words = line.split_whitespace();
            let section = words.next().unwrap_or_default().trim_end_matches(':');
            let summary = matches!(section, "pool" | "summary" | "phases" | "build" | "run");
            let breakdown = matches!(section, "build" | "lto" | "link" | "run")
                && words.next().is_some_and(|word| word.trim_end_matches(':') == "phases");
            for token in line.split_whitespace() {
                let Some((key, value)) = token.trim_matches(['(', ')', ',', ';']).split_once('=') else {
                    continue;
                };
                match key {
                    "bodies_max_single_ms" => perf.bodies_max_single_ms = perf.bodies_max_single_ms.max(measurement(value)?),
                    "bodies_lpt_tail_ratio" => perf.bodies_lpt_tail_ratio = perf.bodies_lpt_tail_ratio.max(measurement(value)?),
                    "avg_cores" if summary && cpu_ms.is_none() => perf.avg_cores = Some(measurement(value)?),
                    name if breakdown => {
                        let (label, ms) = if let Some(ms) = value.strip_suffix("ms") {
                            (name, measurement(ms)?)
                        } else if let Some(label) = name.strip_suffix("_ms") {
                            (label, measurement(value)?)
                        } else {
                            continue;
                        };
                        if !label.is_empty() {
                            recognized |= ms > 0.0;
                            if label != "total" {
                                record(format!("{section}:{label}"), ms);
                            }
                        }
                    }
                    _other => {}
                }
            }
        }
        if !recognized && phases.is_empty() {
            return Err("no recognizable Blaze measurements in profile".into());
        }
        // Root descendant sets overlap, and without the stage table there is no denominator.
        perf.wasted_entries = perf.wasted_entries.min(perf.entered_total);
        if perf.entered_total > 0 {
            perf.wasted_ratio_pct = 100.0 * u64_to_f64(perf.wasted_entries) / u64_to_f64(perf.entered_total);
        }
        if cores > 1.0 && cpu_ms.is_some() {
            perf.serial_fraction = perf.avg_cores.map(|avg| {
                let speedup = avg.clamp(1.0, cores);
                ((1.0 / speedup - 1.0 / cores) / (1.0 - 1.0 / cores)).clamp(0.0, 1.0)
            });
        }
        for (name, wall_ms) in phases {
            let share_pct = wall_ms / cold_ms * 100.0;
            if !share_pct.is_finite() {
                return Err(format!("invalid phase share for {name}"));
            }
            perf.phases.push(Phase { name, wall_ms, share_pct });
        }
        perf.phases.sort_by(|a, b| b.wall_ms.total_cmp(&a.wall_ms).then_with(|| a.name.cmp(&b.name)));
        if perf.rss_mb.is_some_and(|n| !n.is_finite()) || perf.avg_cores.is_some_and(|n| !n.is_finite()) {
            return Err("nonfinite profile RSS or CPU measurement".into());
        }
        Ok(perf)
    }

    impl Perf {
        pub(super) fn stratum(&self) -> String {
            format!("cores={} warm_vs_cold=cold thermal=nominal", self.logical_cores)
        }

        pub(super) fn flags(&self) -> Vec<String> {
            let mut flags = Vec::new();
            let mut flag = |label: &str, wall_ms: f64, denom: f64| {
                if 3.0 * wall_ms > denom {
                    let fraction = (wall_ms / denom).clamp(0.0, 0.99);
                    let speedup = 1.0 / (1.0 - fraction);
                    flags.push(format!("{label} {:.1}% ({speedup:.2}x)", fraction * 100.0));
                }
            };
            for phase in &self.phases {
                flag(&phase.name, phase.wall_ms, self.cold_ms);
            }
            if let Some(serial) = self.serial_fraction.filter(|_| self.logical_cores >= 4.0) {
                let serial_wall_share = serial / (serial + (1.0 - serial) / self.logical_cores);
                flag("Amdahl serial wall share", serial_wall_share, 1.0);
            }
            flags
        }

        fn wasted_tasks_alert(&self) -> bool {
            self.wasted_ratio_pct > 100.0 / 3.0
        }

        fn lpt_tail_alert(&self) -> bool {
            self.bodies_lpt_tail_ratio > 1.0 / 3.0
        }

        pub(super) fn summary(&self) -> String {
            let phases = self.phases.iter().take(5)
                .map(|p| format!("{} {:.2}ms ({:.1}%)", p.name, p.wall_ms, p.share_pct))
                .collect::<Vec<_>>().join(", ");
            let display = |value: Option<f64>, digits: usize| {
                value.map_or_else(|| "unavailable".to_owned(), |n| format!("{n:.digits$}"))
            };
            let timing = |ms: Option<f64>| {
                ms.map_or_else(|| "unmeasured".to_owned(), |n| format!("{n:.2}ms"))
            };
            let mut text = format!(
                "🧊 self-build {:.2}ms  🔅 no-op {}  🔅 probe edit {}  peak RSS {} MiB\n  top phases {}\n  wasted {}/{} ({:.1}%)  Amdahl s={} ({}/{} cores)",
                self.cold_ms, timing(self.warm_ms), timing(self.probe_edit_ms), display(self.rss_mb, 1),
                if phases.is_empty() { "unavailable" } else { &phases },
                self.wasted_entries, self.entered_total, self.wasted_ratio_pct,
                display(self.serial_fraction, 3), display(self.avg_cores, 2), self.logical_cores,
            );
            text.push_str(&format!(
                "\n  bottleneck indicators: wasted_tasks_alert={} bodies_lpt_tail_ratio={:.3} lpt_tail_alert={}",
                self.wasted_tasks_alert(), self.bodies_lpt_tail_ratio, self.lpt_tail_alert(),
            ));
            let flags = self.flags();
            if !flags.is_empty() {
                text.push_str(&format!("\n  🚨 >50% speedup: {}", flags.join(", ")));
            }
            text
        }

        pub(super) fn json(&self) -> Value {
            let phases = self.phases.iter().take(5).map(|p| json::object([
                ("name", json::text(&p.name)),
                ("wall_ms", json::of(&p.wall_ms)),
                ("share_pct", json::of(&p.share_pct)),
            ]));
            json::object([
                ("cold_ms", json::of(&self.cold_ms)),
                ("warm_ms", json::of(&self.warm_ms)),
                ("probe_edit_ms", json::of(&self.probe_edit_ms)),
                ("rss_mb", json::of(&self.rss_mb)),
                ("top_phases", json::list(phases)),
                ("entered_total", json::of(&self.entered_total)),
                ("wasted_entries", json::of(&self.wasted_entries)),
                ("wasted_ratio_pct", json::of(&self.wasted_ratio_pct)),
                ("wasted_tasks_alert", json::of(&self.wasted_tasks_alert())),
                ("bodies_max_single_ms", json::of(&self.bodies_max_single_ms)),
                ("bodies_lpt_tail_ratio", json::of(&self.bodies_lpt_tail_ratio)),
                ("lpt_tail_alert", json::of(&self.lpt_tail_alert())),
                ("avg_cores", json::of(&self.avg_cores)),
                ("logical_cores", json::of(&self.logical_cores)),
                ("amdahl_serial_fraction", json::of(&self.serial_fraction)),
            ])
        }

    }

    pub(super) enum BaselineStatus {
        Compared { baseline_revision: String, stratum: String, checked_metrics: usize },
        Missing { reason: String },
        Regressed { baseline_revision: String, stratum: String, count: usize },
    }

    impl BaselineStatus {
        pub(super) fn revision(&self) -> Option<&str> {
            match self {
                Self::Compared { baseline_revision, .. } | Self::Regressed { baseline_revision, .. } => Some(baseline_revision),
                Self::Missing { .. } => None,
            }
        }

        pub(super) fn json(&self) -> Value {
            match self {
                Self::Missing { reason } => json::object([
                    ("status", json::text("missing")), ("reason", json::text(reason)),
                ]),
                Self::Compared { checked_metrics, .. } => json::object([
                    ("status", json::text("compared")), ("checked_metrics", json::of(checked_metrics)),
                ]),
                Self::Regressed { count, .. } => json::object([
                    ("status", json::text("regressed")), ("count", json::of(count)),
                ]),
            }
        }
    }

    pub(super) fn compare(
        ledger: &str, package: &str, stage2: &Perf, stage3: &Perf,
    ) -> Result<(BaselineStatus, Vec<Value>), String> {
        let mut failures = Vec::new();
        let cores = stage2.logical_cores;
        let stratum = stage2.stratum();
        let Some(prior) = latest(ledger, package, cores)? else {
            let reason = format!("no matching KPI baseline for {package} ({stratum})");
            return Ok((BaselineStatus::Missing { reason }, failures));
        };
        if stage3.logical_cores != cores {
            return Err("stage2 and stage3 KPI core counts differ".into());
        }
        let mut checked_metrics = 0;
        let mut missing = Vec::new();
        for (stage, p) in [("stage2", stage2), ("stage3", stage3)] {
            let measurements = [
                ("cold_ms", Some(p.cold_ms)), ("warm_ms", p.warm_ms), ("rss_mb", p.rss_mb),
            ];
            for ((metric, current), baseline) in measurements.into_iter().zip(prior.values) {
                if let Some(current) = current.filter(|n| n.is_finite() && *n > 0.0 && baseline > 0.0) {
                    checked_metrics += 1;
                    let delta_pct = (current - baseline) / baseline * 100.0;
                    if !delta_pct.is_finite() {
                        return Err(format!("invalid KPI delta for {metric}"));
                    }
                    if delta_pct > 15.0 {
                        failures.push(json::object([
                            ("stage", json::text(stage)),
                            ("metric", json::text(metric)),
                            ("baseline", json::of(&baseline)),
                            ("current", json::of(&current)),
                            ("delta_pct", json::of(&delta_pct)),
                            ("baseline_revision", json::text(&prior.revision)),
                        ]));
                    }
                } else {
                    missing.push(format!("{stage}.{metric}"));
                }
            }
        }
        let baseline_revision = prior.revision;
        let status = if !failures.is_empty() {
            BaselineStatus::Regressed { baseline_revision, stratum, count: failures.len() }
        } else if !missing.is_empty() || baseline_revision.trim().is_empty() {
            let reason = format!("incomplete KPI baseline {baseline_revision:?} ({stratum}), unavailable or nonpositive metrics: {}", missing.join(", "));
            BaselineStatus::Missing { reason }
        } else {
            BaselineStatus::Compared { baseline_revision, stratum, checked_metrics }
        };
        Ok((status, failures))
    }

    pub(super) const MAX_KPI_BYTES: usize = 256 << 20;
    const HEADER: &str = "[[revision_id crate cold_ms warm_ms inc_ms rss_mb binary_bytes fsyncs inlines parallelism brier_score cores cpu_load_milli warm_vs_cold thermal ts_epoch_s];";

    struct Baseline {
        revision: String,
        values: [f64; 3],
        timestamp: i64,
    }

    fn space(ch: char) -> bool {
        matches!(ch, ' ' | '\t' | '\n' | '\r')
    }

    fn bare_text(s: &str) -> bool {
        let mut bytes = s.bytes();
        bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && !matches!(s, "null" | "true" | "false" | "inf" | "nan" | "_")
            && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b':'))
    }

    // Consume precisely one field. Quoted text uses JSON escaping. Numeric fields
    // retain their original spelling until the column's type has been checked.
    fn field<'a>(body: &mut &'a str, first: bool) -> Result<&'a str, String> {
        let start = (*body).trim_start_matches(space);
        if !first && body.len() == start.len() {
            return Err("missing KPI field separator".into());
        }
        if let Some(rest) = start.strip_prefix('"') {
            let mut chars = rest.chars();
            loop {
                match chars.next() {
                    Some('"') => break,
                    Some('\\') => { chars.next().ok_or("incomplete KPI escape")?; }
                    Some(_) => {}
                    None => return Err("unterminated KPI string".into()),
                }
            }
            *body = chars.as_str();
        } else {
            *body = start.trim_start_matches(|c: char| {
                !c.is_whitespace() && !matches!(c, '[' | ']' | '"' | ';' | '#')
            });
        }
        start.get(..start.len().saturating_sub(body.len())).filter(|s| !s.is_empty())
            .ok_or_else(|| "missing KPI field".into())
    }

    fn text_field(body: &mut &str, first: bool) -> Result<String, String> {
        let raw = field(body, first)?;
        if bare_text(raw) {
            return Ok(raw.to_owned());
        }
        let parsed = json::parse(raw).map_err(|e| format!("KPI text: {e}"))?;
        parsed.as_str().map(str::to_owned).ok_or_else(|| "expected KPI text".into())
    }

    fn number(body: &mut &str) -> Result<Value, String> {
        let raw = field(body, false)?;
        if raw.len() > 100 || raw.starts_with('"') {
            return Err("expected unquoted KPI number of at most 100 bytes".into());
        }
        json::parse(raw).map_err(|e| format!("KPI number: {e}"))
    }

    fn decimal(body: &mut &str) -> Result<f64, String> {
        number(body)?.as_f64().filter(|n| n.is_finite()).ok_or_else(|| "expected finite KPI number".into())
    }

    fn integer(body: &mut &str) -> Result<i64, String> {
        number(body)?.as_i64().filter(|n| *n >= 0).ok_or_else(|| "expected nonnegative KPI i64".into())
    }

    pub(super) fn has_baseline(ledger: &str, package: &str, cores: f64) -> Result<bool, String> {
        Ok(latest(ledger, package, cores)?.is_some_and(|row| {
            !row.revision.trim().is_empty() && row.values.iter().all(|n| n.is_finite() && *n > 0.0)
        }))
    }

    fn latest(ledger: &str, package: &str, cores: f64) -> Result<Option<Baseline>, String> {
        if ledger.len() > MAX_KPI_BYTES {
            return Err(format!("KPI table exceeds {MAX_KPI_BYTES} bytes"));
        }
        let mut table = ledger.trim_matches(space);
        if table.is_empty() {
            return Ok(None);
        }
        while table.starts_with('#') {
            table = table.split_once('\n').ok_or("missing KPI header")?.1.trim_start_matches(space);
        }
        let mut body = table.strip_prefix(HEADER).ok_or("unexpected KPI header")?
            .strip_suffix(']').ok_or("unclosed KPI table")?.trim_start_matches(space);
        let mut latest: Option<Baseline> = None;
        while !body.is_empty() {
            body = body.strip_prefix('[').ok_or("expected KPI row")?;
            let revision = text_field(&mut body, true)?;
            let name = text_field(&mut body, false)?;
            let cold = decimal(&mut body)?;
            let warm = decimal(&mut body)?;
            let _inc = decimal(&mut body)?;
            let rss = decimal(&mut body)?;
            let _binary_bytes = integer(&mut body)?;
            let _fsyncs = integer(&mut body)?;
            let _inlines = integer(&mut body)?;
            let _parallelism = decimal(&mut body)?;
            let _brier_score = decimal(&mut body)?;
            let row_cores = u32::try_from(integer(&mut body)?).map_err(|e| format!("KPI cores: {e}"))?;
            let _load = u32::try_from(integer(&mut body)?).map_err(|e| format!("KPI load: {e}"))?;
            let mode = text_field(&mut body, false)?;
            let thermal = text_field(&mut body, false)?;
            let timestamp = integer(&mut body)?;
            let rest = body.trim_start_matches(space).strip_prefix(']').ok_or("expected 16 KPI columns")?;
            body = rest.trim_start_matches(space);
            if !body.is_empty() && rest.len() == body.len() {
                return Err("missing KPI row separator".into());
            }
            // Same stratum as perfladder's non-incremental kpi_row.
            if name == package && f64::from(row_cores) == cores && mode == "cold" && thermal == "nominal"
                && latest.as_ref().is_none_or(|prior| prior.timestamp <= timestamp) {
                latest = Some(Baseline { revision, values: [cold, warm, rss], timestamp });
            }
        }
        Ok(latest)
    }

    fn profile_test() -> Result<(), String> {
        let profile = "phases       process start unknown · runtime start to main 40 · shared 62000000 · in main 100000000\n\
            build phases mode=aot shared=20ms (verify=8ms) io=1ms\n\
            lto phases shared=10ms\nlink phases shared=9ms\nrun phases shared_ms=12\n\
            engine stages (entered, of which identical: the same bytes again)\n  Heads: 4 1\n  Bodies: 6 5\n\
            index: read edges 9\nroot: foo (wasted_descendants=6)\nroot: bar (wasted_descendants=6)\n\
            pool avg_cores=8\nbodies: lpt tail: bodies_max_single_ms=13.5 bodies_lpt_tail_ratio=0.51 avg_cores=7\n\
            meter · most resident 1.5 GiB";
        let p = analyze(profile, 100.0, Some(7.0), Some(9.0), None, Some(150.0), 8.0)?;
        let top = p.phases.iter().take(5).map(|v| v.name.as_str()).collect::<Vec<_>>();
        if top != ["phase:shared", "build:shared", "run:shared", "lto:shared", "link:shared"]
            || p.phases.first().is_none_or(|v| v.share_pct != 62.0)
            || p.json().get("top_phases").and_then(Value::as_list).map(|rows| rows.len()) != Some(5)
            || p.entered_total != 10 || p.wasted_entries != 6 || p.wasted_ratio_pct != 60.0
            || p.bodies_max_single_ms != 13.5 || p.bodies_lpt_tail_ratio != 0.51
            || p.rss_mb != Some(1536.0) || p.serial_fraction.is_none_or(|s| (s - 13.0 / 21.0).abs() > 1e-12)
            || !p.wasted_tasks_alert() || !p.lpt_tail_alert()
            || p.flags().len() != 2 || !p.summary().contains("14.00x") {
            return Err(format!("unexpected profile analysis {}", json::to_string(&p.json())));
        }
        for invalid in [
            "", "garbage", "pool avg_cores=2", "most resident unavailable", "build phases nonsense",
            "phases bogus", "phases graph 0", "build phases graph=0ms", "bootstrap phase=graph at_ns=1",
            "engine phases (stage, wave: planned, entered)", "engine stages (entered, of which identical)",
            "engine phases (stage, wave: planned, entered)\n  Bodies bad: 1 1",
        ] {
            if analyze(invalid, 1.0, Some(1.0), Some(1.0), None, None, 8.0).is_ok() {
                return Err(format!("accepted unrecognized profile {invalid:?}"));
            }
        }
        for valid in [
            "most resident 3 MiB", "bootstrap phase=done at_ns=123",
            "engine phases (stage, wave: planned, entered)\n  Bodies    2:       6       5",
        ] {
            let measured = analyze(valid, 1.0, Some(1.0), Some(1.0), None, None, 8.0)?;
            if measured.entered_total != 0 || measured.wasted_entries != 0 {
                return Err(format!("counted stage entries outside stage table {valid:?}"));
            }
        }
        let hop = analyze("build phases graph=1ms", 3.0, None, None, None, None, 4.0)?;
        let receipt = hop.json();
        if !matches!(receipt.get("warm_ms"), Some(Value::Null))
            || !matches!(receipt.get("probe_edit_ms"), Some(Value::Null))
            || hop.summary().matches("unmeasured").count() != 2
        {
            return Err("one-hop timings must remain unmeasured".into());
        }
        let exact = analyze("build phases graph=1ms", 3.0, Some(1.0), Some(1.0), None, None, 4.0)?;
        if !exact.flags().is_empty() || exact.summary().contains(">50% speedup") {
            return Err(format!("flagged exact 1.50x speedup: {}", exact.summary()));
        }
        let fast = analyze("phases graph 42\nroot avg_cores=3\nmost resident unavailable", 1.0, Some(1.0), Some(1.0), None, None, 8.0)?;
        let summary = analyze("run phases pre_front_ms=0\npool avg_cores=2\nmost resident 3 MiB", 1.0, Some(1.0), Some(1.0), None, None, 8.0)?;
        if summary.serial_fraction.is_some() || summary.rss_mb != Some(3.0) {
            return Err("unsampled process CPU or profile RSS fallback incorrect".into());
        }
        if fast.rss_mb.is_some() || fast.avg_cores.is_some() || fast.serial_fraction.is_some() {
            return Err("fabricated fast-build measurements".into());
        }
        for (raw, bytes) in [("1 KB", 1e3), ("1 MB", 1e6), ("1 GB", 1e9),
            ("1 KiB", 1024.0), ("1 MiB", 1_048_576.0), ("1 GiB", 1_073_741_824.0)] {
            if resident_mib(raw)? != Some(bytes / 1_048_576.0) {
                return Err(format!("incorrect memory scale for {raw}"));
            }
        }
        let boundary = "build phases front=40ms small=33ms\nengine stages (entered, of which identical)\n  Bodies: 10 11";
        let p = analyze(boundary, 100.0, Some(1.0), Some(1.0), Some(1.0), None, 4.0)?;
        if p.wasted_entries != 10 || p.wasted_ratio_pct != 100.0 || p.flags().len() != 1
            || !p.summary().contains("build:front 40.0% (1.67x)") {
            return Err("incorrect Amdahl threshold or wasted count".into());
        }
        let local = "engine stages (entered, of which identical)\n  Bodies: 10 10\nbodies_lpt_tail_ratio=1";
        let p = analyze(local, 100.0, Some(1.0), Some(1.0), None, Some(100.0), 2.0)?;
        if !p.flags().is_empty() || !p.wasted_tasks_alert() || !p.lpt_tail_alert() {
            return Err("local bottlenecks or two-core serial estimate flagged as whole-build speedup".into());
        }
        let p = analyze("phases graph 100000000", 100.0, Some(1.0), Some(1.0), None, Some(100.0), 4.0)?;
        if p.flags().len() != 2 || p.flags().iter().any(|flag| !flag.ends_with("(100.00x)")) {
            return Err("full wall shares must produce finite capped estimates".into());
        }
        Ok(())
    }

    fn ledger_test() -> Result<(), String> {
        let row = r#"["rev 2" "blaze-cli" 100 100 1 100 9 0 0 4 0 8 0 cold nominal 20]"#;
        let mut ledger = format!("# KPI table\n{HEADER}\n{row}\n[older blaze-cli 1 1 1 1 9 0 0 4 0 8 0 cold nominal 10]\n");
        let sample = |n| analyze("phases graph 42", n, Some(n), Some(1000.0), Some(n), None, 8.0);
        let p = sample(100.0)?;
        for (from, to) in [("8 0 cold", "4 0 cold"), ("cold", "warm"), ("nominal", "hot"), ("blaze-cli", "util")] {
            let other = row.replace(from, to).replace("20]", "30]");
            if !matches!(compare(&format!("{HEADER}{other}]"), "blaze-cli", &p, &p)?.0, BaselineStatus::Missing { .. }) {
                return Err(format!("compared mismatched KPI row {other}"));
            }
            ledger.push_str(&format!("{other}\n"));
        }
        ledger.push(']');
        for (n, count) in [(114.0, 0), (115.0, 0), (116.0, 6)] {
            let p = sample(n)?;
            let (status, failures) = compare(&ledger, "blaze-cli", &p, &p)?;
            if status.revision() != Some("rev 2") || failures.len() != count
                || failures.iter().any(|v| v.get("delta_pct").and_then(Value::as_f64) != Some(16.0))
                || !matches!((status, count), (BaselineStatus::Compared { checked_metrics: 6, .. }, 0)
                    | (BaselineStatus::Regressed { count: 6, .. }, 6)) {
                return Err(format!("unexpected regression result at {n}"));
            }
        }
        let partial = format!("{HEADER}{}]", row.replace("100 100", "0 100"));
        if !has_baseline(&ledger, "blaze-cli", 8.0)? || has_baseline(&partial, "blaze-cli", 8.0)?
            || has_baseline("", "blaze-cli", 8.0)?
        {
            return Err("incorrect KPI preflight".into());
        }
        if !matches!(compare("", "blaze-cli", &p, &p)?.0, BaselineStatus::Missing { .. })
            || !matches!(compare(&partial, "blaze-cli", &p, &p)?.0, BaselineStatus::Missing { .. })
            || !matches!(compare(&partial, "blaze-cli", &p, &sample(120.0)?)?.0, BaselineStatus::Regressed { count: 2, .. }) {
            return Err("missing or incomplete KPI baseline hid the gate outcome".into());
        }
        for bad in [
            "[truncated]".to_owned(), format!("{row}{row}"), row.replace("\" \"", "\"\""),
            row.replace("100", "\"100\""), row.replace(" 9 ", " 9.5 "),
            row.replace(" 8 ", " 4294967296 "), row.replace(" 8 ", " 8.0 "),
            row.replace("20]", "9223372036854775808]"),
            row.replace("20]", "20 21]"), row.replace("20]", "-1]"),
        ] {
            if latest(&format!("{HEADER}{bad}]"), "blaze-cli", 8.0).is_ok() {
                return Err(format!("accepted malformed KPI row {bad}"));
            }
        }
        Ok(())
    }

    pub(super) fn selftest() -> Result<(), String> {
        profile_test()?;
        ledger_test()
    }

    #[cfg(test)]
    #[test]
    fn cold_profile_bottlenecks() -> Result<(), String> {
        profile_test()
    }

    #[cfg(test)]
    #[test]
    fn most_recent_kpi_regressions() -> Result<(), String> {
        ledger_test()
    }
}