//! Typed digests, platform targets, capability profiles, shell kinds, and structured errors
//! for `blaze-env` (Rules 19, 73, 74). Zero `core::fmt`, zero `as` casts, zero stored allocators.

#![blaze::sans_io]

use blaze_text::{Put, Show, Writes};

/// 32-byte cryptographic digest (BLAKE3 or SHA-256) with strict lowercase hex encoding/decoding.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Digest32([u8; 32]);

impl Digest32 {
    /// All-zero sentinel digest (never valid for an attested artifact or sealed lockfile).
    pub const ZERO: Digest32 = Digest32([0u8; 32]);

    /// Constructs a digest from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> Digest32 {
        Digest32(bytes)
    }

    /// Returns the raw 32-byte array.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Returns `true` if every byte is zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0 == [0u8; 32]
    }

    /// Encodes all 32 bytes as 64 lowercase hex ASCII bytes into `out`.
    #[inline]
    pub fn encode_hex_into<'o>(&self, out: &'o mut [u8; 64]) -> &'o str {
        blaze_hex::encode_array_str(&self.0, out)
    }

    /// Decodes exactly 64 lowercase hex ASCII digits into a [`Digest32`].
    #[inline]
    pub fn decode_hex(text: &str) -> Option<Digest32> {
        match blaze_hex::decode_lower_array::<32>(text.as_bytes()) {
            Ok(bytes) => Some(Digest32(bytes)),
            Err(_) => None,
        }
    }
}

impl Show for Digest32 {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let mut buf = [0u8; 64];
        out.put_str(self.encode_hex_into(&mut buf));
    }
}

/// Canonical BLAKE3 digest of an evaluated `RepoEnv`, `HomeSpec`, or `SystemSpec`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ManifestDigest(pub Digest32);

impl ManifestDigest {
    /// All-zero sentinel digest.
    pub const ZERO: ManifestDigest = ManifestDigest(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ManifestDigest {
        ManifestDigest(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<ManifestDigest> {
        Digest32::decode_hex(text).map(ManifestDigest)
    }
}

impl Show for ManifestDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// Canonical BLAKE3 integrity seal over a `BLZENV01` lockfile body.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LockDigest(pub Digest32);

impl LockDigest {
    /// All-zero sentinel digest.
    pub const ZERO: LockDigest = LockDigest(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> LockDigest {
        LockDigest(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<LockDigest> {
        Digest32::decode_hex(text).map(LockDigest)
    }
}

impl Show for LockDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// BLAKE3 content digest of a `BZBT01` package or Blaze binary artifact.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ArtifactBlake3(pub Digest32);

impl ArtifactBlake3 {
    /// All-zero sentinel digest.
    pub const ZERO: ArtifactBlake3 = ArtifactBlake3(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ArtifactBlake3 {
        ArtifactBlake3(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<ArtifactBlake3> {
        Digest32::decode_hex(text).map(ArtifactBlake3)
    }
}

impl Show for ArtifactBlake3 {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// SHA-256 content digest of a fetched artifact.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ArtifactSha256(pub Digest32);

impl ArtifactSha256 {
    /// All-zero sentinel digest.
    pub const ZERO: ArtifactSha256 = ArtifactSha256(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ArtifactSha256 {
        ArtifactSha256(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<ArtifactSha256> {
        Digest32::decode_hex(text).map(ArtifactSha256)
    }
}

impl Show for ArtifactSha256 {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// BLAKE3 digest of a verified SLSA OIDC provenance attestation bundle.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SlsaAttestationDigest(pub Digest32);

impl SlsaAttestationDigest {
    /// All-zero sentinel digest.
    pub const ZERO: SlsaAttestationDigest = SlsaAttestationDigest(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> SlsaAttestationDigest {
        SlsaAttestationDigest(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<SlsaAttestationDigest> {
        Digest32::decode_hex(text).map(SlsaAttestationDigest)
    }
}

impl Show for SlsaAttestationDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// BLAKE3 digest of a tool's `.blzcap` capability manifest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CapManifestDigest(pub Digest32);

impl CapManifestDigest {
    /// All-zero sentinel digest.
    pub const ZERO: CapManifestDigest = CapManifestDigest(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> CapManifestDigest {
        CapManifestDigest(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<CapManifestDigest> {
        Digest32::decode_hex(text).map(CapManifestDigest)
    }
}

impl Show for CapManifestDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// Content-addressed memoization key for `#[blaze::pure]` config evaluation:
/// `BLAKE3(canonical_source || host_target || read_inputs)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EvalCacheKey(pub Digest32);

impl EvalCacheKey {
    /// All-zero sentinel digest.
    pub const ZERO: EvalCacheKey = EvalCacheKey(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> EvalCacheKey {
        EvalCacheKey(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<EvalCacheKey> {
        Digest32::decode_hex(text).map(EvalCacheKey)
    }
}

impl Show for EvalCacheKey {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// Content-addressed key for sub-ms built-in `direnv` delta short-circuiting:
/// `BLAKE3(global_lock || repo_lock || prev_state)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct EnvCacheKey(pub Digest32);

impl EnvCacheKey {
    /// All-zero sentinel digest.
    pub const ZERO: EnvCacheKey = EnvCacheKey(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> EnvCacheKey {
        EnvCacheKey(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<EnvCacheKey> {
        Digest32::decode_hex(text).map(EnvCacheKey)
    }
}

impl Show for EnvCacheKey {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// Content-addressed BLAKE3 closure digest of a `HomeSpec` or `SystemSpec` generation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SystemDigest(pub Digest32);

impl SystemDigest {
    /// All-zero sentinel digest.
    pub const ZERO: SystemDigest = SystemDigest(Digest32::ZERO);

    /// Constructs from raw 32 bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> SystemDigest {
        SystemDigest(Digest32::from_bytes(bytes))
    }

    /// Returns the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }

    /// Returns `true` if all 32 bytes are zero.
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Decodes 64 lowercase hex characters into this typed digest.
    #[inline]
    pub fn decode_hex(text: &str) -> Option<SystemDigest> {
        Digest32::decode_hex(text).map(SystemDigest)
    }
}

impl Show for SystemDigest {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// Monotonic transactional generation identifier for `blaze home` and `blaze os`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct GenerationId(pub u64);

impl GenerationId {
    /// Returns the next monotonic generation identifier, checking overflow.
    #[inline]
    pub const fn next(self) -> Option<GenerationId> {
        match self.0.checked_add(1) {
            Some(n) => Some(GenerationId(n)),
            None => None,
        }
    }
}

impl Show for GenerationId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.int(self.0);
    }
}

/// POSIX file permission mode bits for declarative dotfiles (e.g. `0o644`, `0o755`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FileMode(u16);

impl FileMode {
    /// Standard readable file (`0o644`).
    pub const FILE_644: FileMode = FileMode(0o644);
    /// Owner-only secret-safe file (`0o600`).
    pub const FILE_600: FileMode = FileMode(0o600);
    /// Executable file (`0o755`).
    pub const EXEC_755: FileMode = FileMode(0o755);

    /// Validates and wraps a POSIX permission bitmask (lower 12 bits `0o7777`).
    #[inline]
    pub const fn new(bits: u16) -> Option<FileMode> {
        if bits <= 0o7777 {
            Some(FileMode(bits))
        } else {
            None
        }
    }

    /// Returns the raw permission bits.
    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }
}

impl Show for FileMode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("0o").oct_fixed(self.0, 4);
    }
}

/// First-class target platforms supported by `blaze-env` and `blazeOS`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum HostPlatform {
    /// Apple Silicon macOS (`aarch64-apple-darwin`; replaces `nix-darwin`).
    DarwinAarch64 = 0,
    /// ARM64 Linux (`aarch64-unknown-linux-gnu`; replaces `NixOS`).
    LinuxAarch64 = 1,
    /// Bare-metal content-addressed `blazeOS` AArch64 unikernel/OS image (`aarch64-blaze-os`).
    BlazeOsBareMetalAarch64 = 2,
}

impl HostPlatform {
    /// Canonical target triple string.
    #[inline]
    pub const fn triple(self) -> &'static str {
        match self {
            HostPlatform::DarwinAarch64 => "aarch64-apple-darwin",
            HostPlatform::LinuxAarch64 => "aarch64-unknown-linux-gnu",
            HostPlatform::BlazeOsBareMetalAarch64 => "aarch64-blaze-os",
        }
    }

    /// Short CLI/DSL label.
    #[inline]
    pub const fn short_name(self) -> &'static str {
        match self {
            HostPlatform::DarwinAarch64 => "darwin",
            HostPlatform::LinuxAarch64 => "linux",
            HostPlatform::BlazeOsBareMetalAarch64 => "blaze-os",
        }
    }

    /// Parses a target triple or short platform label.
    pub fn parse(raw: &str) -> Option<HostPlatform> {
        match raw.trim() {
            "aarch64-apple-darwin" | "darwin" | "macos" | "DarwinAarch64" => {
                Some(HostPlatform::DarwinAarch64)
            }
            // LinuxAarch64 identifies the GNU ABI in pins and cache keys.
            "aarch64-unknown-linux-gnu" | "linux" | "LinuxAarch64" => {
                Some(HostPlatform::LinuxAarch64)
            }
            "aarch64-blaze-os" | "blaze-os" | "bare-metal" | "BlazeOsBareMetalAarch64" => {
                Some(HostPlatform::BlazeOsBareMetalAarch64)
            }
            _ => None,
        }
    }

    /// Stable wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            HostPlatform::DarwinAarch64 => 0,
            HostPlatform::LinuxAarch64 => 1,
            HostPlatform::BlazeOsBareMetalAarch64 => 2,
        }
    }

    /// Decodes a wire tag.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<HostPlatform> {
        match tag {
            0 => Some(HostPlatform::DarwinAarch64),
            1 => Some(HostPlatform::LinuxAarch64),
            2 => Some(HostPlatform::BlazeOsBareMetalAarch64),
            _ => None,
        }
    }

    /// Returns `true` on Apple Silicon macOS.
    #[inline]
    pub const fn is_darwin(self) -> bool {
        matches!(self, HostPlatform::DarwinAarch64)
    }

    /// Returns `true` on ARM64 Linux.
    #[inline]
    pub const fn is_linux(self) -> bool {
        matches!(self, HostPlatform::LinuxAarch64)
    }

    /// Returns `true` on bare-metal `blazeOS`.
    #[inline]
    pub const fn is_bare_metal(self) -> bool {
        matches!(self, HostPlatform::BlazeOsBareMetalAarch64)
    }
}

impl Show for HostPlatform {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.triple());
    }
}

/// First-class target descriptor passed into `#[blaze::pure] pub fn env(host: Target) -> Env`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Target {
    pub platform: HostPlatform,
    pub arch: &'static str,
    pub os: &'static str,
}

impl Target {
    /// Apple Silicon macOS target.
    pub const DARWIN_AARCH64: Target = Target {
        platform: HostPlatform::DarwinAarch64,
        arch: "aarch64",
        os: "macos",
    };

    /// ARM64 Linux target.
    pub const LINUX_AARCH64: Target = Target {
        platform: HostPlatform::LinuxAarch64,
        arch: "aarch64",
        os: "linux",
    };

    /// Bare-metal `blazeOS` AArch64 target.
    pub const BLAZE_OS_BAREMETAL_AARCH64: Target = Target {
        platform: HostPlatform::BlazeOsBareMetalAarch64,
        arch: "aarch64",
        os: "blaze-os",
    };

    /// Builds a [`Target`] from a [`HostPlatform`].
    #[inline]
    pub const fn from_platform(platform: HostPlatform) -> Target {
        match platform {
            HostPlatform::DarwinAarch64 => Target::DARWIN_AARCH64,
            HostPlatform::LinuxAarch64 => Target::LINUX_AARCH64,
            HostPlatform::BlazeOsBareMetalAarch64 => Target::BLAZE_OS_BAREMETAL_AARCH64,
        }
    }

    /// Returns `true` when targeting Apple Silicon macOS.
    #[inline]
    pub const fn is_darwin(self) -> bool {
        self.platform.is_darwin()
    }

    /// Returns `true` when targeting ARM64 Linux.
    #[inline]
    pub const fn is_linux(self) -> bool {
        self.platform.is_linux()
    }

    /// Returns `true` when targeting bare-metal `blazeOS`.
    #[inline]
    pub const fn is_bare_metal(self) -> bool {
        self.platform.is_bare_metal()
    }
}

/// Provenance source class for a declared package.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum PkgSource {
    /// SLSA-attested `BZBT01` binary release (`Pkg::attested`).
    Attested = 0,
    /// Pinned release artifact (`Pkg::release`).
    Release = 1,
    /// Pinned Blaze/Cargo registry package (`Pkg::registry`).
    Registry = 2,
    /// Content-pinned repository source (`Pkg::repo`).
    Repo = 3,
}

impl PkgSource {
    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            PkgSource::Attested => "attested",
            PkgSource::Release => "release",
            PkgSource::Registry => "registry",
            PkgSource::Repo => "repo",
        }
    }

    /// Parses a canonical source label.
    pub fn parse(raw: &str) -> Option<PkgSource> {
        match raw.trim() {
            "attested" => Some(PkgSource::Attested),
            "release" => Some(PkgSource::Release),
            "registry" => Some(PkgSource::Registry),
            "repo" => Some(PkgSource::Repo),
            _ => None,
        }
    }

    /// Wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            PkgSource::Attested => 0,
            PkgSource::Release => 1,
            PkgSource::Registry => 2,
            PkgSource::Repo => 3,
        }
    }
}

impl Show for PkgSource {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

/// Declarative per-tool `.blzcap` capability profile (least-privilege by default).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CapProfile {
    /// Pure read-only filesystem inside the active workspace, zero network.
    ReadOnly = 0,
    /// Read/write inside the active workspace, zero ambient network.
    Workspace = 1,
    /// Workspace read/write plus outbound attested HTTPS.
    Net = 2,
    /// Explicit host-level capability grant (for system services/admin tools).
    Full = 3,
    /// Custom `.blzcap` profile verified by its [`CapManifestDigest`].
    Custom = 4,
}

impl CapProfile {
    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            CapProfile::ReadOnly => "read-only",
            CapProfile::Workspace => "workspace",
            CapProfile::Net => "net",
            CapProfile::Full => "full",
            CapProfile::Custom => "custom",
        }
    }

    /// Parses a capability profile label.
    pub fn parse(raw: &str) -> Option<CapProfile> {
        match raw.trim() {
            "read-only" | "ro" | "ReadOnly" => Some(CapProfile::ReadOnly),
            "workspace" | "rw" | "Workspace" => Some(CapProfile::Workspace),
            "net" | "Net" => Some(CapProfile::Net),
            "full" | "all" | "Full" => Some(CapProfile::Full),
            "custom" | "Custom" => Some(CapProfile::Custom),
            _ => None,
        }
    }

    /// Deterministic BLAKE3 digest for built-ins. Custom profiles have no
    /// default and require an explicit manifest digest at verification.
    pub fn default_manifest_digest(self) -> CapManifestDigest {
        match self {
            CapProfile::Custom => return CapManifestDigest::ZERO,
            CapProfile::ReadOnly | CapProfile::Workspace | CapProfile::Net | CapProfile::Full => {}
        }
        let mut h = blaze_blake3::Hasher::new_derive_key("blaze-env cap-profile v1");
        h.update(self.as_str().as_bytes());
        CapManifestDigest::from_bytes(h.finalize())
    }
}

impl Show for CapProfile {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

/// Supported interactive shells for built-in sub-ms `direnv` hooks and delta emission.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ShellKind {
    Bash = 0,
    Zsh = 1,
    Fish = 2,
}

impl ShellKind {
    /// Canonical lowercase name.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            ShellKind::Bash => "bash",
            ShellKind::Zsh => "zsh",
            ShellKind::Fish => "fish",
        }
    }

    /// Parses a shell name (`bash`, `zsh`, `fish`).
    pub fn parse(raw: &str) -> Option<ShellKind> {
        match raw.trim() {
            "bash" | "Bash" => Some(ShellKind::Bash),
            "zsh" | "Zsh" => Some(ShellKind::Zsh),
            "fish" | "Fish" => Some(ShellKind::Fish),
            _ => None,
        }
    }
}

impl Show for ShellKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

/// Which layer of the unified 3-layer `blazeOS` state model a lockfile or generation belongs to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum LayerKind {
    /// `<repo>/blaze.rs` + `<repo>/blaze.lock` (per-repo `direnv` + tool pins).
    Repo = 0,
    /// `~/.blaze/home.rs` + `~/.blaze/home.lock` (standalone Home Manager or embedded in `SystemSpec`).
    Home = 1,
    /// `system.rs` + `system.lock` (`DarwinAarch64` / `LinuxAarch64` / `BlazeOsBareMetalAarch64`).
    System = 2,
}

impl LayerKind {
    /// Canonical lowercase label.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            LayerKind::Repo => "repo",
            LayerKind::Home => "home",
            LayerKind::System => "system",
        }
    }

    /// Parses a layer name.
    pub fn parse(raw: &str) -> Option<LayerKind> {
        match raw.trim() {
            "repo" => Some(LayerKind::Repo),
            "home" => Some(LayerKind::Home),
            "system" => Some(LayerKind::System),
            _ => None,
        }
    }
}

impl Show for LayerKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

/// Structured error for all `blaze-env` and `blazeOS` operations (Rule 19: always names what and why).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EnvError {
    /// Git repository has `blaze.rs` but no `blaze.lock` (Rule 3: zero silent floating resolution).
    MissingRepoLockfile,
    /// Git repository's `blaze.lock` does not match the canonical digest of `blaze.rs`.
    StaleRepoLockfile {
        expected: ManifestDigest,
        found: ManifestDigest,
    },
    /// Lockfile does not begin with canonical `BLZENV01` magic header.
    InvalidLockMagic,
    /// Lockfile header declares an unsupported schema version.
    UnsupportedLockVersion { found: u32 },
    /// Malformed field or line in a lockfile or generation ledger.
    MalformedWireLine { line: u32, what: &'static str },
    /// Wire encoder produced invalid UTF-8.
    InvalidWireText(core::str::Utf8Error),
    /// Lockfile integrity seal does not match recomputed BLAKE3 of its body (Rule 74).
    TamperedLockDigest {
        expected: LockDigest,
        actual: LockDigest,
    },
    /// Package or Blaze binary digest did not match expected BLAKE3 or SHA-256 (Rule 74).
    DigestMismatch {
        what: &'static str,
        expected: Digest32,
        actual: Digest32,
    },
    /// Required SLSA OIDC attestation or `.blzcap` digest is missing or all-zero (Rule 74).
    MissingAttestation { what: &'static str },
    /// Pure Blaze config (`#[blaze::pure]`) attempted an ambient/impure operation (`EffectSet::EMPTY`).
    PureEvalDisallowedEffect { line: u32, token: &'static str },
    /// Pure Blaze config syntax or DSL structure error.
    PureEvalSyntax { line: u32, what: &'static str },
    /// Pure Blaze config evaluator exhausted its deterministic step budget (Rule 18).
    PureEvalStepBudgetExceeded { max_steps: u32 },
    /// Pure Blaze config referenced an unknown `const`/`let` binding or helper.
    PureEvalUnknownBinding { line: u32 },
    /// Requested generation does not exist in the `GenerationLedger`.
    GenerationNotFound { id: GenerationId },
    /// Attempted to commit or roll back to an unverified generation (Rule 74).
    GenerationUnverified { id: GenerationId },
    /// Generation ledger header or integrity digest is invalid/tampered.
    InvalidLedger { what: &'static str },
    /// Caller-provided or hard safety bound exceeded (Rule 18).
    BoundsExceeded { what: &'static str, limit: usize },
    /// Arena allocation failed cleanly.
    AllocFailed,
}

impl From<blaze_own::AllocFailure> for EnvError {
    fn from(_: blaze_own::AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl Show for EnvError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            EnvError::MissingRepoLockfile => {
                out.str(
                    "Git repository contains `blaze.rs` without required `blaze.lock` (Rule 3: zero silent drift); run `blaze env lock` or `blaze update` and commit `blaze.lock`",
                );
            }
            EnvError::StaleRepoLockfile { expected, found } => {
                out.str("`blaze.lock` is stale relative to `blaze.rs` (expected manifest ")
                    .show(&expected)
                    .str(", lock has ")
                    .show(&found)
                    .str("); run `blaze update` to re-pin and commit `blaze.lock`");
            }
            EnvError::InvalidLockMagic => {
                out.str("invalid lockfile magic: expected `BLZENV01`");
            }
            EnvError::UnsupportedLockVersion { found } => {
                out.str("unsupported `BLZENV01` lockfile version ").int(found);
            }
            EnvError::InvalidWireText(error) => {
                out.str("invalid UTF-8 in encoded wire text at byte ").int(error.valid_up_to());
            }
            EnvError::MalformedWireLine { line, what } => {
                out.str("malformed wire record at line ")
                    .int(line)
                    .str(": ")
                    .str(what);
            }
            EnvError::TamperedLockDigest { expected, actual } => {
                out.str("tampered `BLZENV01` lockfile refused (Rule 74): header digest ")
                    .show(&expected)
                    .str(" does not match computed ")
                    .show(&actual);
            }
            EnvError::DigestMismatch { what, expected, actual } => {
                out.str("cryptographic digest mismatch for ")
                    .str(what)
                    .str(": expected ")
                    .show(&expected)
                    .str(", got ")
                    .show(&actual);
            }
            EnvError::MissingAttestation { what } => {
                out.str("missing required verification proof for ")
                    .str(what)
                    .str(" (Rule 74: SHA-256 + BLAKE3 + SLSA OIDC attestation required)");
            }
            EnvError::PureEvalDisallowedEffect { line, token } => {
                out.str("disallowed impure effect `")
                    .str(token)
                    .str("` at line ")
                    .int(line)
                    .str(" inside `#[blaze::pure]` config (`EffectSet::EMPTY` forbids ambient IO, clock, RNG, env, and unsafe)");
            }
            EnvError::PureEvalSyntax { line, what } => {
                out.str("pure Blaze config syntax error at line ")
                    .int(line)
                    .str(": ")
                    .str(what);
            }
            EnvError::PureEvalStepBudgetExceeded { max_steps } => {
                out.str("pure Blaze config evaluation exceeded deterministic step budget of ")
                    .int(max_steps)
                    .str(" steps (Rule 18)");
            }
            EnvError::PureEvalUnknownBinding { line } => {
                out.str("unknown pure config binding or helper at line ").int(line);
            }
            EnvError::GenerationNotFound { id } => {
                out.str("blazeOS generation ").show(&id).str(" not found in ledger");
            }
            EnvError::GenerationUnverified { id } => {
                out.str("refused unverified blazeOS generation ")
                    .show(&id)
                    .str(" before flipping current pointer (Rule 74)");
            }
            EnvError::InvalidLedger { what } => {
                out.str("invalid blazeOS generation ledger: ").str(what);
            }
            EnvError::BoundsExceeded { what, limit } => {
                out.str("bound exceeded for ")
                    .str(what)
                    .str(" (max ")
                    .int(limit)
                    .str(")");
            }
            EnvError::AllocFailed => {
                out.str("arena allocation failed inside `blaze-env`");
            }
        }
    }
}
