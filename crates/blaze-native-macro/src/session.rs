//! Pure `#![blaze::sans_io]` direct in-process execution & exact read-tracing session
//! ([`NativeMacroSession`]) and O(log N) loaded module dispatch table ([`NativeModuleTable`]).
//!
//! Every owning type stores **zero allocators** (branded [`UnmanagedVec`] + [`Brand`]) and
//! implements [`DropWith`] over `&BrandedAlloc<'id, A>` with panic-safe [`LinearGuard`] teardown.
//!
//! Every host read callback (`ReadInputTokens`, `ReadEnvVar`, `ReadFile`, `StatPath`) is captured
//! into a canonical sorted read-list (`TracedRead`) hashed into [`ExpansionSeal`] so cache keys
//! cover 100% of late inputs (`env!`, `include_str!`, `OUT_DIR`) with zero false hits.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_blake3::Hasher;
use blaze_id::ContentId;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{AllocFailure, Brand, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::abi::{HostOpKind, NativeModuleImage};
use crate::tier::NativeModuleKey;
use crate::unmanaged::{
    ct_eq_32, drop_vec_with, insert_shift, remove_shift, sort_unstable_by_linear, swap_at,
    try_clone_slice, try_push_linear,
};

const DOMAIN_EXPANSION_SEAL: &str = "blaze v2 native macro seal 1";
const DOMAIN_ENV_ANSWER: &str = "blaze v2 native macro env answer 1";
const DOMAIN_FILE_ANSWER: &str = "blaze v2 native macro file answer 1";
const DOMAIN_STAT_ANSWER: &str = "blaze v2 native macro stat answer 1";
const DOMAIN_TOKENS: &str = "blaze v2 native macro tokens 1";
const DOMAIN_OUT_WRITE: &str = "blaze v2 native macro out write 1";

/// Planted-bug seam for `blaze-sim` DST negative controls (Rule #43, D165).
///
/// Shipped entry points pass [`NoPlant`], so every [`Planted::has`] branch compiles away to `false`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SessionPlant {
    /// Clean implementation with no bug planted.
    None,
    /// Drops `ReadEnvVar` records from the traced read-list so env changes escape [`ExpansionSeal`].
    OmitEnvRead,
    /// Skips canonical sorting of traced reads so evaluation order alters [`ExpansionSeal`].
    NonCanonicalReadOrder,
}

impl Plants for SessionPlant {}

/// Kind of host-observed read recorded into a [`NativeMacroSession`]'s deterministic read-list.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum TracedReadKind {
    /// Serialized input token stream read via [`HostOpKind::ReadInputTokens`].
    InputTokens = 0,
    /// Environment variable read via [`HostOpKind::ReadEnvVar`].
    EnvVar = 1,
    /// Workspace-relative file read via [`HostOpKind::ReadFile`].
    FileContent = 2,
    /// Workspace-relative metadata stat via [`HostOpKind::StatPath`].
    StatPath = 3,
}

impl TracedReadKind {
    /// Canonical single-byte wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            TracedReadKind::InputTokens => 0,
            TracedReadKind::EnvVar => 1,
            TracedReadKind::FileContent => 2,
            TracedReadKind::StatPath => 3,
        }
    }

    /// Decodes a canonical single-byte wire tag.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<TracedReadKind> {
        match tag {
            0 => Some(TracedReadKind::InputTokens),
            1 => Some(TracedReadKind::EnvVar),
            2 => Some(TracedReadKind::FileContent),
            3 => Some(TracedReadKind::StatPath),
            _ => None,
        }
    }

    /// Corresponding [`HostOpKind`] callback for this traced read kind.
    #[inline]
    pub const fn host_op(self) -> HostOpKind {
        match self {
            TracedReadKind::InputTokens => HostOpKind::ReadInputTokens,
            TracedReadKind::EnvVar => HostOpKind::ReadEnvVar,
            TracedReadKind::FileContent => HostOpKind::ReadFile,
            TracedReadKind::StatPath => HostOpKind::StatPath,
        }
    }
}

/// Portable deterministic metadata observed by [`HostOpKind::StatPath`] (zero host mtimes,
/// inodes, or uids — Rule #21).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StatAnswer {
    pub is_dir: bool,
    pub byte_len: u64,
    pub content_digest: ContentId,
}

/// Computes the domain-separated BLAKE3 digest of an environment variable lookup answer,
/// strictly separating absent (`None`) from empty (`Some(b"")`).
pub fn digest_env_answer(value: Option<&[u8]>) -> ContentId {
    let mut hasher = Hasher::new_derive_key(DOMAIN_ENV_ANSWER);
    match value {
        None => {
            hasher.update(&[0u8]);
        }
        Some(bytes) => {
            hasher.update(&[1u8]);
            let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            hasher.update(&len.to_le_bytes());
            hasher.update(bytes);
        }
    }
    ContentId(hasher.finalize())
}

/// Computes the domain-separated BLAKE3 digest of a file read answer, strictly separating absent
/// (`None`) from an empty file (`Some(b"")`).
pub fn digest_file_answer(contents: Option<&[u8]>) -> ContentId {
    let mut hasher = Hasher::new_derive_key(DOMAIN_FILE_ANSWER);
    match contents {
        None => {
            hasher.update(&[0u8]);
        }
        Some(bytes) => {
            hasher.update(&[1u8]);
            let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            hasher.update(&len.to_le_bytes());
            hasher.update(bytes);
        }
    }
    ContentId(hasher.finalize())
}

/// Computes the domain-separated BLAKE3 digest of a portable [`StatAnswer`].
pub fn digest_stat_answer(stat: Option<StatAnswer>) -> ContentId {
    let mut hasher = Hasher::new_derive_key(DOMAIN_STAT_ANSWER);
    match stat {
        None => {
            hasher.update(&[0u8]);
        }
        Some(meta) => {
            hasher.update(&[1u8, u8::from(meta.is_dir)]);
            hasher.update(&meta.byte_len.to_le_bytes());
            hasher.update(&meta.content_digest.0);
        }
    }
    ContentId(hasher.finalize())
}

/// Computes the domain-separated BLAKE3 digest of a serialized input or output token buffer.
pub fn digest_tokens(tokens: &[u8]) -> ContentId {
    let mut hasher = Hasher::new_derive_key(DOMAIN_TOKENS);
    let len = u64::try_from(tokens.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(tokens);
    ContentId(hasher.finalize())
}

/// One traced host read recorded during an in-process native macro or build-script execution.
///
/// Allocator-free: owns only a branded [`UnmanagedVec`] key buffer and tears down via [`DropWith`].
#[derive(PartialEq, Eq, Debug)]
pub struct TracedRead<'id> {
    pub kind: TracedReadKind,
    pub key: UnmanagedVec<'id, u8>,
    pub answer_digest: ContentId,
    pub present: bool,
}

impl<'id> TracedRead<'id> {
    /// Returns the observed key bytes (env var name, workspace-relative path, or empty for
    /// `InputTokens`).
    #[inline]
    pub fn key_bytes(&self) -> &[u8] {
        self.key.as_slice()
    }

    /// Canonical total ordering over `(kind, key, present, answer_digest)`.
    pub fn cmp_canonical(&self, other: &TracedRead<'id>) -> Ordering {
        self.kind
            .cmp(&other.kind)
            .then_with(|| self.key.as_slice().cmp(other.key.as_slice()))
            .then_with(|| self.present.cmp(&other.present))
            .then_with(|| self.answer_digest.cmp(&other.answer_digest))
    }

    /// Returns `true` if `self` and `other` observe the same `(kind, key)` target.
    #[inline]
    pub fn same_target(&self, other: &TracedRead<'id>) -> bool {
        self.kind == other.kind && self.key.as_slice() == other.key.as_slice()
    }

    /// Returns `true` if `self` and `other` are completely identical traced reads.
    #[inline]
    pub fn same_observation(&self, other: &TracedRead<'id>) -> bool {
        self.same_target(other)
            && self.present == other.present
            && ct_eq_32(&self.answer_digest.0, &other.answer_digest.0)
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TracedRead<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.key.free(alloc);
    }
}

/// Severity of a structured diagnostic emitted via [`HostOpKind::EmitDiag`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum DiagSeverity {
    Error = 1,
    Warning = 2,
    Note = 3,
    Help = 4,
}

impl DiagSeverity {
    /// Canonical single-byte wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            DiagSeverity::Error => 1,
            DiagSeverity::Warning => 2,
            DiagSeverity::Note => 3,
            DiagSeverity::Help => 4,
        }
    }
}

/// Allocator-free diagnostic emitted during native macro or build-script execution.
#[derive(PartialEq, Eq, Debug)]
pub struct DiagRecord<'id> {
    pub severity: DiagSeverity,
    pub span_start: u32,
    pub span_end: u32,
    pub message: UnmanagedVec<'id, u8>,
}

impl<'id> DiagRecord<'id> {
    /// Returns the raw UTF-8 diagnostic message bytes.
    #[inline]
    pub fn message_bytes(&self) -> &[u8] {
        self.message.as_slice()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DiagRecord<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.message.free(alloc);
    }
}

/// Allocator-free record of a file written strictly inside `OUT_DIR` via
/// [`HostOpKind::WriteFileInOutDir`].
#[derive(PartialEq, Eq, Debug)]
pub struct OutDirWrite<'id> {
    pub rel_path: UnmanagedVec<'id, u8>,
    pub content_digest: ContentId,
    pub byte_len: u64,
}

impl<'id> OutDirWrite<'id> {
    /// Returns the validated `OUT_DIR`-relative path bytes.
    #[inline]
    pub fn rel_path_bytes(&self) -> &[u8] {
        self.rel_path.as_slice()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for OutDirWrite<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.rel_path.free(alloc);
    }
}

/// Allocator-free record of a build-script directive emitted via [`HostOpKind::EmitCargoDirective`].
#[derive(PartialEq, Eq, Debug)]
pub struct CargoDirective<'id> {
    pub line: UnmanagedVec<'id, u8>,
}

impl<'id> CargoDirective<'id> {
    /// Returns the directive line bytes.
    #[inline]
    pub fn line_bytes(&self) -> &[u8] {
        self.line.as_slice()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CargoDirective<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.line.free(alloc);
    }
}

/// Bounded resource caps enforced on a [`NativeMacroSession`] (Rule #18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SessionLimits {
    pub max_host_calls: u32,
    pub max_traced_reads: u32,
    pub max_output_bytes: usize,
    pub max_diagnostics: u32,
    pub max_out_writes: u32,
    pub max_directives: u32,
}

impl SessionLimits {
    /// Standard bounded limits for an in-process macro or pure-Rust build-script call.
    pub const STANDARD: SessionLimits = SessionLimits {
        max_host_calls: 65_536,
        max_traced_reads: 16_384,
        max_output_bytes: 16 * 1024 * 1024,
        max_diagnostics: 1_024,
        max_out_writes: 4_096,
        max_directives: 4_096,
    };
}

/// Lifecycle state of a [`NativeMacroSession`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum SessionState {
    Running = 1,
    Sealed = 2,
    Failed = 3,
}

/// Deterministic content-addressed seal covering a module key, export hash, input digest,
/// canonical sorted traced read-list, output digest, diagnostics, `OUT_DIR` writes, and build
/// directives.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct ExpansionSeal(pub ContentId);

impl ExpansionSeal {
    /// Returns the raw 32-byte seal digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0.0
    }

    /// Returns the underlying portable [`ContentId`].
    #[inline]
    pub const fn content_id(&self) -> ContentId {
        self.0
    }
}

impl fmt::Display for ExpansionSeal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl fmt::LowerHex for ExpansionSeal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::LowerHex::fmt(&self.0, f)
    }
}

/// Typed errors returned by [`NativeMacroSession`] operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SessionError {
    /// Session was already sealed or marked failed and cannot accept further host calls.
    NotRunning { state: SessionState },
    /// Host call budget exceeded [`SessionLimits::max_host_calls`].
    HostCallBudgetExceeded { limit: u32 },
    /// Traced read table reached [`SessionLimits::max_traced_reads`].
    TracedReadLimitExceeded { limit: u32 },
    /// Output token buffer would exceed [`SessionLimits::max_output_bytes`].
    OutputLimitExceeded { limit: usize },
    /// Diagnostic table reached [`SessionLimits::max_diagnostics`].
    DiagnosticLimitExceeded { limit: u32 },
    /// `OUT_DIR` write table reached [`SessionLimits::max_out_writes`].
    OutWriteLimitExceeded { limit: u32 },
    /// Build directive table reached [`SessionLimits::max_directives`].
    DirectiveLimitExceeded { limit: u32 },
    /// Environment variable name was empty or contained NUL/`=` bytes.
    InvalidEnvName,
    /// Relative path was empty, absolute, contained `\`, NUL, `.` or `..` traversal components.
    InvalidRelativePath,
    /// Same `(kind, key)` was observed twice in one hermetic run with conflicting answers.
    ConflictingTracedRead { kind: TracedReadKind },
    /// Caller allocator refused memory.
    AllocFailure,
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SessionError::NotRunning { state } => {
                write!(f, "native macro session is not running (state: {state:?})")
            }
            SessionError::HostCallBudgetExceeded { limit } => {
                write!(f, "native macro session exceeded host call budget ({limit})")
            }
            SessionError::TracedReadLimitExceeded { limit } => {
                write!(f, "native macro session exceeded traced read cap ({limit})")
            }
            SessionError::OutputLimitExceeded { limit } => {
                write!(f, "native macro session exceeded output byte cap ({limit})")
            }
            SessionError::DiagnosticLimitExceeded { limit } => {
                write!(f, "native macro session exceeded diagnostic cap ({limit})")
            }
            SessionError::OutWriteLimitExceeded { limit } => {
                write!(f, "native macro session exceeded OUT_DIR write cap ({limit})")
            }
            SessionError::DirectiveLimitExceeded { limit } => {
                write!(f, "native macro session exceeded cargo directive cap ({limit})")
            }
            SessionError::InvalidEnvName => {
                f.write_str("native macro session rejected invalid environment variable name")
            }
            SessionError::InvalidRelativePath => {
                f.write_str("native macro session rejected non-relative or escaping path")
            }
            SessionError::ConflictingTracedRead { kind } => {
                write!(
                    f,
                    "native macro session observed conflicting answers for the same {kind:?} key"
                )
            }
            SessionError::AllocFailure => {
                f.write_str("native macro session allocator refused memory")
            }
        }
    }
}

impl core::error::Error for SessionError {}

fn validate_env_name(name: &[u8]) -> Result<(), SessionError> {
    if name.is_empty() {
        return Err(SessionError::InvalidEnvName);
    }
    for &byte in name {
        if byte == 0 || byte == b'=' {
            return Err(SessionError::InvalidEnvName);
        }
    }
    Ok(())
}

fn validate_relative_path(path: &[u8]) -> Result<(), SessionError> {
    if path.is_empty() {
        return Err(SessionError::InvalidRelativePath);
    }
    for &byte in path {
        if byte == 0 || byte == b'\\' {
            return Err(SessionError::InvalidRelativePath);
        }
    }
    if path.first() == Some(&b'/') || path.last() == Some(&b'/') {
        return Err(SessionError::InvalidRelativePath);
    }
    for segment in path.split(|&b| b == b'/') {
        if segment.is_empty() || segment == b"." || segment == b".." {
            return Err(SessionError::InvalidRelativePath);
        }
    }
    Ok(())
}

/// Sans-IO direct in-process execution & exact read-tracing session for a single macro expansion
/// or pure-Rust `build.rs` invocation.
///
/// Stores **zero allocators** (`Brand<'id>` + `UnmanagedVec<'id, _>`). Every allocating method
/// takes `alloc: &BrandedAlloc<'id, A>`, and callers tear down the session deterministically via
/// [`DropWith::drop_with`].
#[derive(Debug)]
pub struct NativeMacroSession<'id> {
    brand: Brand<'id>,
    module_key: NativeModuleKey,
    export_hash: u64,
    input_digest: ContentId,
    limits: SessionLimits,
    state: SessionState,
    host_calls: u32,
    traced_reads: UnmanagedVec<'id, TracedRead<'id>>,
    output_tokens: UnmanagedVec<'id, u8>,
    diagnostics: UnmanagedVec<'id, DiagRecord<'id>>,
    out_writes: UnmanagedVec<'id, OutDirWrite<'id>>,
    cargo_directives: UnmanagedVec<'id, CargoDirective<'id>>,
}

impl<'id> NativeMacroSession<'id> {
    /// Creates an empty running session with zero upfront allocations.
    #[inline]
    pub const fn new(
        brand: Brand<'id>,
        module_key: NativeModuleKey,
        export_hash: u64,
        input_digest: ContentId,
        limits: SessionLimits,
    ) -> NativeMacroSession<'id> {
        NativeMacroSession {
            brand,
            module_key,
            export_hash,
            input_digest,
            limits,
            state: SessionState::Running,
            host_calls: 0,
            traced_reads: UnmanagedVec::new(),
            output_tokens: UnmanagedVec::new(),
            diagnostics: UnmanagedVec::new(),
            out_writes: UnmanagedVec::new(),
            cargo_directives: UnmanagedVec::new(),
        }
    }

    /// Returns the session's invariant allocator brand.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Returns the compiled module key executing inside this session.
    #[inline]
    pub const fn module_key(&self) -> NativeModuleKey {
        self.module_key
    }

    /// Returns the invoked export symbol hash.
    #[inline]
    pub const fn export_hash(&self) -> u64 {
        self.export_hash
    }

    /// Returns the input token stream content digest.
    #[inline]
    pub const fn input_digest(&self) -> ContentId {
        self.input_digest
    }

    /// Returns the current lifecycle state.
    #[inline]
    pub const fn state(&self) -> SessionState {
        self.state
    }

    /// Returns the number of host-ABI callbacks executed so far.
    #[inline]
    pub const fn host_calls(&self) -> u32 {
        self.host_calls
    }

    /// Returns the recorded traced reads (strictly sorted & deduplicated after [`Self::seal`]).
    #[inline]
    pub fn traced_reads(&self) -> &[TracedRead<'id>] {
        self.traced_reads.as_slice()
    }

    /// Returns the accumulated output token bytes.
    #[inline]
    pub fn output_tokens(&self) -> &[u8] {
        self.output_tokens.as_slice()
    }

    /// Returns all emitted structured diagnostics.
    #[inline]
    pub fn diagnostics(&self) -> &[DiagRecord<'id>] {
        self.diagnostics.as_slice()
    }

    /// Returns all validated `OUT_DIR` file write records.
    #[inline]
    pub fn out_writes(&self) -> &[OutDirWrite<'id>] {
        self.out_writes.as_slice()
    }

    /// Returns all emitted build-script directives.
    #[inline]
    pub fn cargo_directives(&self) -> &[CargoDirective<'id>] {
        self.cargo_directives.as_slice()
    }

    /// Returns `true` if any [`DiagSeverity::Error`] diagnostic was emitted.
    pub fn has_error_diagnostic(&self) -> bool {
        self.diagnostics
            .as_slice()
            .iter()
            .any(|diag| diag.severity == DiagSeverity::Error)
    }

    /// Transitions the session into [`SessionState::Failed`], refusing subsequent callbacks and
    /// sealing.
    #[inline]
    pub fn mark_failed(&mut self) {
        self.state = SessionState::Failed;
    }

    fn charge_host_call(&mut self) -> Result<(), SessionError> {
        if self.state != SessionState::Running {
            return Err(SessionError::NotRunning { state: self.state });
        }
        let next = self
            .host_calls
            .checked_add(1)
            .ok_or(SessionError::HostCallBudgetExceeded { limit: self.limits.max_host_calls })?;
        if next > self.limits.max_host_calls {
            return Err(SessionError::HostCallBudgetExceeded { limit: self.limits.max_host_calls });
        }
        self.host_calls = next;
        Ok(())
    }

    fn push_traced_read<A: Allocator>(
        &mut self,
        kind: TracedReadKind,
        key: &[u8],
        answer_digest: ContentId,
        present: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SessionError> {
        let max_reads = usize::try_from(self.limits.max_traced_reads).unwrap_or(usize::MAX);
        if self.traced_reads.len() >= max_reads {
            return Err(SessionError::TracedReadLimitExceeded {
                limit: self.limits.max_traced_reads,
            });
        }
        let key_buf = match try_clone_slice(key, alloc) {
            Ok(buf) => buf,
            Err(_) => return Err(SessionError::AllocFailure),
        };
        let record = TracedRead { kind, key: key_buf, answer_digest, present };
        try_push_linear(&mut self.traced_reads, record, alloc)
            .map_err(|_: AllocFailure| SessionError::AllocFailure)
    }

    /// Records a [`HostOpKind::ReadInputTokens`] observation into the traced read-list.
    pub fn record_input_read<A: Allocator>(
        &mut self,
        input_bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, SessionError> {
        self.charge_host_call()?;
        let digest = digest_tokens(input_bytes);
        self.push_traced_read(TracedReadKind::InputTokens, &[], digest, true, alloc)?;
        Ok(digest)
    }

    /// Records a [`HostOpKind::ReadEnvVar`] observation into the traced read-list.
    pub fn record_env_read<A: Allocator>(
        &mut self,
        name: &[u8],
        value: Option<&[u8]>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, SessionError> {
        self.record_env_read_planted(name, value, alloc, NoPlant)
    }

    /// Planted-seam version of [`NativeMacroSession::record_env_read`] for `blaze-sim` controls.
    pub fn record_env_read_planted<A: Allocator, P: Planted<SessionPlant>>(
        &mut self,
        name: &[u8],
        value: Option<&[u8]>,
        alloc: &BrandedAlloc<'id, A>,
        plant: P,
    ) -> Result<ContentId, SessionError> {
        self.charge_host_call()?;
        validate_env_name(name)?;
        let digest = digest_env_answer(value);
        if !plant.has(SessionPlant::OmitEnvRead) {
            self.push_traced_read(TracedReadKind::EnvVar, name, digest, value.is_some(), alloc)?;
        }
        Ok(digest)
    }

    /// Records a [`HostOpKind::ReadFile`] observation for a workspace-relative path.
    pub fn record_file_read<A: Allocator>(
        &mut self,
        rel_path: &[u8],
        contents: Option<&[u8]>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, SessionError> {
        self.charge_host_call()?;
        validate_relative_path(rel_path)?;
        let digest = digest_file_answer(contents);
        self.push_traced_read(
            TracedReadKind::FileContent,
            rel_path,
            digest,
            contents.is_some(),
            alloc,
        )?;
        Ok(digest)
    }

    /// Records a [`HostOpKind::StatPath`] observation for a workspace-relative path.
    pub fn record_stat_read<A: Allocator>(
        &mut self,
        rel_path: &[u8],
        stat: Option<StatAnswer>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, SessionError> {
        self.charge_host_call()?;
        validate_relative_path(rel_path)?;
        let digest = digest_stat_answer(stat);
        self.push_traced_read(TracedReadKind::StatPath, rel_path, digest, stat.is_some(), alloc)?;
        Ok(digest)
    }

    /// Appends serialized output tokens via [`HostOpKind::WriteOutputTokens`].
    pub fn write_output_tokens<A: Allocator>(
        &mut self,
        chunk: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SessionError> {
        self.charge_host_call()?;
        let next_len = self
            .output_tokens
            .len()
            .checked_add(chunk.len())
            .ok_or(SessionError::OutputLimitExceeded { limit: self.limits.max_output_bytes })?;
        if next_len > self.limits.max_output_bytes {
            return Err(SessionError::OutputLimitExceeded { limit: self.limits.max_output_bytes });
        }
        self.output_tokens
            .try_extend_from_slice(alloc, chunk)
            .map_err(|_: AllocFailure| SessionError::AllocFailure)
    }

    /// Emits a structured diagnostic via [`HostOpKind::EmitDiag`].
    pub fn emit_diagnostic<A: Allocator>(
        &mut self,
        severity: DiagSeverity,
        span_start: u32,
        span_end: u32,
        message: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SessionError> {
        self.charge_host_call()?;
        let max_diags = usize::try_from(self.limits.max_diagnostics).unwrap_or(usize::MAX);
        if self.diagnostics.len() >= max_diags {
            return Err(SessionError::DiagnosticLimitExceeded {
                limit: self.limits.max_diagnostics,
            });
        }
        let msg_buf = match try_clone_slice(message, alloc) {
            Ok(buf) => buf,
            Err(_) => return Err(SessionError::AllocFailure),
        };
        let record = DiagRecord { severity, span_start, span_end, message: msg_buf };
        try_push_linear(&mut self.diagnostics, record, alloc)
            .map_err(|_: AllocFailure| SessionError::AllocFailure)
    }

    /// Records a validated relative write inside `OUT_DIR` via [`HostOpKind::WriteFileInOutDir`].
    pub fn record_out_dir_write<A: Allocator>(
        &mut self,
        rel_path: &[u8],
        content: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, SessionError> {
        self.charge_host_call()?;
        validate_relative_path(rel_path)?;
        let max_writes = usize::try_from(self.limits.max_out_writes).unwrap_or(usize::MAX);
        if self.out_writes.len() >= max_writes {
            return Err(SessionError::OutWriteLimitExceeded { limit: self.limits.max_out_writes });
        }
        let byte_len = u64::try_from(content.len()).unwrap_or(u64::MAX);
        let mut hasher = Hasher::new_derive_key(DOMAIN_OUT_WRITE);
        hasher.update(&byte_len.to_le_bytes());
        hasher.update(content);
        let content_digest = ContentId(hasher.finalize());

        let path_buf = match try_clone_slice(rel_path, alloc) {
            Ok(buf) => buf,
            Err(_) => return Err(SessionError::AllocFailure),
        };
        let record = OutDirWrite { rel_path: path_buf, content_digest, byte_len };
        try_push_linear(&mut self.out_writes, record, alloc)
            .map_err(|_: AllocFailure| SessionError::AllocFailure)?;
        Ok(content_digest)
    }

    /// Records a `cargo::` / `cargo:` directive emitted via [`HostOpKind::EmitCargoDirective`].
    pub fn emit_cargo_directive<A: Allocator>(
        &mut self,
        directive: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SessionError> {
        self.charge_host_call()?;
        let max_dirs = usize::try_from(self.limits.max_directives).unwrap_or(usize::MAX);
        if self.cargo_directives.len() >= max_dirs {
            return Err(SessionError::DirectiveLimitExceeded {
                limit: self.limits.max_directives,
            });
        }
        let line_buf = match try_clone_slice(directive, alloc) {
            Ok(buf) => buf,
            Err(_) => return Err(SessionError::AllocFailure),
        };
        let record = CargoDirective { line: line_buf };
        try_push_linear(&mut self.cargo_directives, record, alloc)
            .map_err(|_: AllocFailure| SessionError::AllocFailure)
    }

    /// Canonicalizes the traced read-list, transitions the session to [`SessionState::Sealed`],
    /// and computes the deterministic [`ExpansionSeal`].
    pub fn seal<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExpansionSeal, SessionError> {
        self.seal_planted(alloc, NoPlant)
    }

    /// Planted-seam version of [`NativeMacroSession::seal`] for `blaze-sim` controls.
    pub fn seal_planted<A: Allocator, P: Planted<SessionPlant>>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        plant: P,
    ) -> Result<ExpansionSeal, SessionError> {
        if self.state != SessionState::Running {
            return Err(SessionError::NotRunning { state: self.state });
        }

        if !plant.has(SessionPlant::NonCanonicalReadOrder) {
            self.canonicalize_traced_reads(alloc)?;
        }

        let output_digest = digest_tokens(self.output_tokens.as_slice());
        let output_len = u64::try_from(self.output_tokens.len()).unwrap_or(u64::MAX);

        let mut hasher = Hasher::new_derive_key(DOMAIN_EXPANSION_SEAL);
        hasher.update(self.module_key.as_bytes());
        hasher.update(&self.export_hash.to_le_bytes());
        hasher.update(&self.input_digest.0);

        let read_count = u64::try_from(self.traced_reads.len()).unwrap_or(u64::MAX);
        hasher.update(&read_count.to_le_bytes());
        for read in self.traced_reads.as_slice() {
            hasher.update(&[read.kind.to_u8(), u8::from(read.present)]);
            let key_len = u64::try_from(read.key.len()).unwrap_or(u64::MAX);
            hasher.update(&key_len.to_le_bytes());
            hasher.update(read.key.as_slice());
            hasher.update(&read.answer_digest.0);
        }

        hasher.update(&output_digest.0);
        hasher.update(&output_len.to_le_bytes());

        let diag_count = u64::try_from(self.diagnostics.len()).unwrap_or(u64::MAX);
        hasher.update(&diag_count.to_le_bytes());
        for diag in self.diagnostics.as_slice() {
            hasher.update(&[diag.severity.to_u8()]);
            hasher.update(&diag.span_start.to_le_bytes());
            hasher.update(&diag.span_end.to_le_bytes());
            let msg_len = u64::try_from(diag.message.len()).unwrap_or(u64::MAX);
            hasher.update(&msg_len.to_le_bytes());
            hasher.update(diag.message.as_slice());
        }

        let write_count = u64::try_from(self.out_writes.len()).unwrap_or(u64::MAX);
        hasher.update(&write_count.to_le_bytes());
        for write in self.out_writes.as_slice() {
            let path_len = u64::try_from(write.rel_path.len()).unwrap_or(u64::MAX);
            hasher.update(&path_len.to_le_bytes());
            hasher.update(write.rel_path.as_slice());
            hasher.update(&write.byte_len.to_le_bytes());
            hasher.update(&write.content_digest.0);
        }

        let dir_count = u64::try_from(self.cargo_directives.len()).unwrap_or(u64::MAX);
        hasher.update(&dir_count.to_le_bytes());
        for dir in self.cargo_directives.as_slice() {
            let line_len = u64::try_from(dir.line.len()).unwrap_or(u64::MAX);
            hasher.update(&line_len.to_le_bytes());
            hasher.update(dir.line.as_slice());
        }

        self.state = SessionState::Sealed;
        Ok(ExpansionSeal(ContentId(hasher.finalize())))
    }

    /// Sorts `traced_reads` into canonical order, rejects conflicting observations for the same
    /// `(kind, key)`, and deduplicates identical observations in place while freeing dropped
    /// duplicate key buffers (zero extra allocations, zero leaks).
    fn canonicalize_traced_reads<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SessionError> {
        sort_unstable_by_linear(&mut self.traced_reads, |a, b| a.cmp_canonical(b));

        // First pass: detect conflicting answers for identical `(kind, key)`.
        let len = self.traced_reads.len();
        let mut idx = 1usize;
        while idx < len {
            if let (Some(prev), Some(cur)) =
                (self.traced_reads.as_slice().get(idx - 1), self.traced_reads.as_slice().get(idx))
                && prev.same_target(cur)
                && !prev.same_observation(cur)
            {
                return Err(SessionError::ConflictingTracedRead { kind: cur.kind });
            }
            idx += 1;
        }

        // Second pass: compact unique reads into `0..write` and move duplicates to `write..len`.
        let mut write = 0usize;
        let mut read = 0usize;
        while read < len {
            let is_dup = if write > 0 {
                if let (Some(prev), Some(cur)) = (
                    self.traced_reads.as_slice().get(write - 1),
                    self.traced_reads.as_slice().get(read),
                ) {
                    prev.same_observation(cur)
                } else {
                    false
                }
            } else {
                false
            };
            if !is_dup {
                if write != read && write < len && read < len {
                    swap_at(&mut self.traced_reads, write, read);
                }
                write += 1;
            }
            read += 1;
        }

        // Tear down moved duplicates with their owning branded allocator.
        while self.traced_reads.len() > write {
            if let Some(dup) = self.traced_reads.pop() {
                dup.drop_with(alloc);
            }
        }
        Ok(())
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NativeMacroSession<'id> {
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        let NativeMacroSession {
            brand: _,
            module_key: _,
            export_hash: _,
            input_digest: _,
            limits: _,
            state: _,
            host_calls: _,
            traced_reads,
            output_tokens,
            diagnostics,
            out_writes,
            cargo_directives,
        } = self;

        // Nested LinearGuards ensure every buffer is freed even if an earlier teardown unwinds.
        let _g_dirs = LinearGuard::new(cargo_directives, |v| drop_vec_with(v, alloc));
        let _g_writes = LinearGuard::new(out_writes, |v| drop_vec_with(v, alloc));
        let _g_diags = LinearGuard::new(diagnostics, |v| drop_vec_with(v, alloc));
        let _g_out = LinearGuard::new(output_tokens, |v| v.free(alloc));
        drop_vec_with(traced_reads, alloc);
    }
}

/// Metadata for a verified, mapped in-process native macro module inside [`NativeModuleTable`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoadedSlot {
    pub slot_id: u32,
    pub image_digest: ContentId,
    pub code_len: u32,
    pub export_count: u32,
    pub call_count: u64,
}

/// Typed errors returned by [`NativeModuleTable`] operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableError {
    /// Table has reached its bounded maximum number of loaded modules.
    TableFull { cap: usize },
    /// Two images with the same [`NativeModuleKey`] carried different verified BLAKE3 digests.
    DigestConflict { key: NativeModuleKey, existing: ContentId, found: ContentId },
    /// Requested module key is not currently loaded in the table.
    NotLoaded { key: NativeModuleKey },
    /// Section length or export count did not fit in `u32`.
    CountOverflow,
    /// Caller allocator refused memory.
    AllocFailure,
}

impl fmt::Display for TableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TableError::TableFull { cap } => {
                write!(f, "native module table full (cap {cap})")
            }
            TableError::DigestConflict { key, existing, found } => {
                write!(
                    f,
                    "native module key {key:x} digest conflict: loaded {existing:x}, got {found:x}"
                )
            }
            TableError::NotLoaded { key } => {
                write!(f, "native module key {key:x} is not loaded in dispatch table")
            }
            TableError::CountOverflow => f.write_str("native module metadata overflowed u32"),
            TableError::AllocFailure => f.write_str("native module table allocator refused memory"),
        }
    }
}

impl core::error::Error for TableError {}

/// Allocator-free sorted [`UnmanagedVec`] table mapping [`NativeModuleKey`] -> [`LoadedSlot`]
/// for O(log N) in-process module dispatch across repeated macro calls with zero re-linking.
#[derive(Debug)]
pub struct NativeModuleTable<'id> {
    brand: Brand<'id>,
    max_entries: usize,
    entries: UnmanagedVec<'id, (NativeModuleKey, LoadedSlot)>,
}

impl<'id> NativeModuleTable<'id> {
    /// Creates an empty bounded dispatch table with zero upfront allocations.
    #[inline]
    pub const fn new(brand: Brand<'id>, max_entries: usize) -> NativeModuleTable<'id> {
        NativeModuleTable { brand, max_entries, entries: UnmanagedVec::new() }
    }

    /// Returns the table's invariant allocator brand.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Number of currently loaded native modules.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` if no modules are loaded.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Configured bounded maximum number of entries.
    #[inline]
    pub const fn capacity_limit(&self) -> usize {
        self.max_entries
    }

    /// Returns the strictly sorted slice of loaded `(NativeModuleKey, LoadedSlot)` entries.
    #[inline]
    pub fn entries(&self) -> &[(NativeModuleKey, LoadedSlot)] {
        self.entries.as_slice()
    }

    /// O(log N) binary-search lookup for a loaded module slot by [`NativeModuleKey`].
    #[inline]
    pub fn lookup(&self, key: NativeModuleKey) -> Option<LoadedSlot> {
        let idx = self.entries.as_slice().binary_search_by(|(k, _)| k.cmp(&key)).ok()?;
        self.entries.as_slice().get(idx).map(|(_, slot)| *slot)
    }

    /// Registers a verified [`NativeModuleImage`] (Rule #74) under its [`NativeModuleKey`].
    ///
    /// - If already registered with the same verified `image_digest`, returns the existing
    ///   [`LoadedSlot`] idempotently (zero re-linking).
    /// - If already registered with a different `image_digest`, refuses with
    ///   [`TableError::DigestConflict`].
    pub fn register_verified<A: Allocator>(
        &mut self,
        image: &NativeModuleImage<'_>,
        slot_id: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<LoadedSlot, TableError> {
        let key = image.module_key();
        let digest = image.image_digest();
        match self.entries.as_slice().binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(at) => match self.entries.as_slice().get(at) {
                Some((_, existing)) => {
                    if ct_eq_32(&existing.image_digest.0, &digest.0) {
                        Ok(*existing)
                    } else {
                        Err(TableError::DigestConflict {
                            key,
                            existing: existing.image_digest,
                            found: digest,
                        })
                    }
                }
                None => Err(TableError::NotLoaded { key }),
            },
            Err(at) => {
                if self.entries.len() >= self.max_entries {
                    return Err(TableError::TableFull { cap: self.max_entries });
                }
                let code_len =
                    u32::try_from(image.code().len()).map_err(|_| TableError::CountOverflow)?;
                let export_count =
                    u32::try_from(image.export_count()).map_err(|_| TableError::CountOverflow)?;
                let slot = LoadedSlot {
                    slot_id,
                    image_digest: digest,
                    code_len,
                    export_count,
                    call_count: 0,
                };
                insert_shift(&mut self.entries, at, (key, slot), alloc)
                    .map_err(|_| TableError::AllocFailure)?;
                Ok(slot)
            }
        }
    }

    /// Records an in-process dispatch call against `key` in O(log N) time, returning the updated
    /// [`LoadedSlot`].
    pub fn record_dispatch(&mut self, key: NativeModuleKey) -> Result<LoadedSlot, TableError> {
        let at = self
            .entries
            .as_slice()
            .binary_search_by(|(k, _)| k.cmp(&key))
            .map_err(|_| TableError::NotLoaded { key })?;
        match self.entries.as_mut_slice().get_mut(at) {
            Some((_, slot)) => {
                slot.call_count = slot.call_count.saturating_add(1);
                Ok(*slot)
            }
            None => Err(TableError::NotLoaded { key }),
        }
    }

    /// Removes `key` from the table while maintaining strict sorted order.
    pub fn remove(&mut self, key: NativeModuleKey) -> Option<LoadedSlot> {
        let at = self.entries.as_slice().binary_search_by(|(k, _)| k.cmp(&key)).ok()?;
        remove_shift(&mut self.entries, at).map(|(_, slot)| slot)
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NativeModuleTable<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.entries.free(alloc);
    }
}
