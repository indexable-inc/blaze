//! Sans-IO Cargo registry credential resolution and secret redaction (issue #315).
//!
//! Resolves credentials for private and `auth-required` sparse registries without any ambient
//! environment, filesystem, or process access (rules 14 and 75):
//!
//! 1. `CARGO_REGISTRIES_<UPPER_UNDERSCORE_NAME>_TOKEN` (and `CARGO_REGISTRY_TOKEN` for default
//!    `crates-io`), read through an explicit [`EnvLookup`] capability;
//! 2. `$CARGO_HOME/credentials.toml` (and legacy `$CARGO_HOME/credentials`)
//!    `[registries.<name>] token = "..."` (or `[registry] token = "..."` for `crates-io`), parsed
//!    with bounded `blaze-toml` limits;
//! 3. Explicit `cargo:token-from-stdout <cmd> [args...]` and external Cargo credential-process v1
//!    providers via an explicit [`CredentialProcess`] capability (bounded timeout, non-zero exit
//!    refused loudly);
//! 4. Unported OS keychain providers (`cargo:macos-keychain`, `cargo:libsecret`, `cargo:wincred`)
//!    are refused loudly by name with an actionable error pointing to
//!    `CARGO_REGISTRIES_<NAME>_TOKEN` or `$CARGO_HOME/credentials.toml` (rule 3: no fallback).
//!
//! **Secret redaction:** [`AuthToken`] ALWAYS prints `<redacted>` in [`DebugForm`] and
//! [`Show`] (and test `Debug`), zeroes its bytes on drop, and is never included in store keys,
//! cache paths, or error messages.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use blaze_json::{Event as JsonEvent, Limits as JsonLimits, Reader as JsonReader};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, FixedString, Full, LinearGuard, String, UnmanagedString, UnmanagedVec, Vec,
    with_brand,
};
use blaze_text::{DebugForm, Put, Show, Writes as _};

/// HTTP header name carrying registry credentials (`Authorization`).
pub const AUTHORIZATION_HEADER: &str = "authorization";

/// Cargo's canonical name for the default `crates.io` registry.
pub const DEFAULT_REGISTRY_NAME: &str = "crates-io";

/// Maximum length of a single registry token in bytes (rule 18).
pub const MAX_TOKEN_BYTES: usize = 16 * 1024;

/// Maximum byte length of a Cargo `credentials.toml` or `config.toml` file (rule 18).
pub const MAX_CREDENTIALS_BYTES: usize = 1 << 20;

/// Maximum byte length accepted from an external credential provider's stdout (rule 18).
pub const MAX_PROCESS_OUTPUT_BYTES: usize = 64 * 1024;

/// Default bounded timeout for external credential processes, in milliseconds (rule 18).
pub const DEFAULT_PROCESS_TIMEOUT_MS: u64 = 30_000;

/// Maximum stderr bytes retained for diagnostics when an external provider fails (rule 18).
pub const MAX_STDERR_SNIPPET_BYTES: usize = 512;

/// Maximum argument count accepted in a `credential-provider` array (rule 18).
pub const MAX_PROVIDER_ARGS: usize = 64;

/// Built-in provider name for Cargo's plain-token provider (`CARGO_REGISTRIES_*_TOKEN` /
/// `credentials.toml`).
pub const PROVIDER_TOKEN: &str = "cargo:token";

/// Built-in provider name for `cargo:token-from-stdout`.
pub const PROVIDER_TOKEN_FROM_STDOUT: &str = "cargo:token-from-stdout";

/// Unported OS keychain provider on macOS.
pub const PROVIDER_MACOS_KEYCHAIN: &str = "cargo:macos-keychain";

/// Unported OS keychain provider on Linux.
pub const PROVIDER_LIBSECRET: &str = "cargo:libsecret";

/// Unported OS keychain provider on Windows.
pub const PROVIDER_WINCRED: &str = "cargo:wincred";

/// Unported asymmetric token provider.
pub const PROVIDER_PASETO: &str = "cargo:paseto";

/// Maximum nesting depth allowed in TOML arrays/inline tables (rule 18).
const MAX_TOML_DEPTH: usize = 16;

const PROCESS_JSON_LIMITS: JsonLimits = JsonLimits {
    most_bytes: MAX_PROCESS_OUTPUT_BYTES,
    most_depth: 16,
    most_number_len: 40,
    duplicates: blaze_json::Duplicates::Refuse,
};

/// Redacted secret registry authentication token.
///
/// [`DebugForm`] and [`Show`] ALWAYS print `<redacted>` and never expose token bytes.
/// Bytes are scrubbed in memory when dropped.
pub struct AuthToken {
    text: FixedString<MAX_TOKEN_BYTES>,
}

/// Why a raw token string was refused before becoming an [`AuthToken`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TokenRefused {
    /// The token was empty (or whitespace-only after stdout trimming).
    Empty,
    /// The token exceeded [`MAX_TOKEN_BYTES`].
    TooLong { len: usize, most: usize },
    /// The token contained an ASCII control character (such as `\r`, `\n`, or `\0`), which could
    /// inject HTTP headers.
    ControlChar,
}

impl Show for TokenRefused {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            TokenRefused::Empty => out.str("token is empty"),
            TokenRefused::TooLong { len, most } => {
                out.str("token is ").int(len).str(" bytes, past the limit of ").int(most)
            }
            TokenRefused::ControlChar => {
                out.str("token contains an ASCII control character (such as CR, LF, or NUL)")
            }
        };
    }
}

impl AuthToken {
    /// Validates `raw` and stores it as a redacted [`AuthToken`].
    ///
    /// Refuses empty tokens, tokens past [`MAX_TOKEN_BYTES`], and tokens containing ASCII control
    /// characters (`< 0x20` or `0x7f`) to prevent HTTP header injection by construction (rule 73).
    pub fn new(raw: &str) -> Result<AuthToken, TokenRefused> {
        if raw.is_empty() {
            return Err(TokenRefused::Empty);
        }
        if raw.len() > MAX_TOKEN_BYTES {
            return Err(TokenRefused::TooLong { len: raw.len(), most: MAX_TOKEN_BYTES });
        }
        if raw.bytes().any(|b| b < 0x20 || b == 0x7f) {
            return Err(TokenRefused::ControlChar);
        }
        let mut text = FixedString::<MAX_TOKEN_BYTES>::new();
        if text.try_push_str(raw).is_err() {
            return Err(TokenRefused::TooLong { len: raw.len(), most: MAX_TOKEN_BYTES });
        }
        Ok(AuthToken { text })
    }

    /// Validates `raw` and stores it as a redacted [`AuthToken`].
    pub fn new_in(raw: &str, _alloc: Alloc<'_>) -> Result<AuthToken, TokenRefused> {
        Self::new(raw)
    }

    /// Clones this token.
    pub fn clone_in(&self, _alloc: Alloc<'_>) -> AuthToken {
        AuthToken { text: self.text }
    }

    /// Explicit wire-boundary accessor returning the `Authorization` header value verbatim as
    /// Cargo writes it. Callers MUST NOT log, format into errors, or hash this value into keys.
    #[inline]
    pub fn as_header_value(&self) -> &str {
        self.text.as_str()
    }

    /// Byte length of the token (metadata only; never reveals bytes).
    #[inline]
    pub fn len(&self) -> usize {
        self.text.len()
    }

    /// Always `false` for any constructed [`AuthToken`] (non-empty by construction).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }
}

impl Clone for AuthToken {
    fn clone(&self) -> AuthToken {
        AuthToken { text: self.text }
    }
}

impl Drop for AuthToken {
    fn drop(&mut self) {
        const ZEROS: &str = "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0";
        let mut rem = self.text.len();
        self.text.clear();
        while rem > 0 {
            let chunk = rem.min(ZEROS.len());
            let Some(slice) = ZEROS.get(..chunk) else { break };
            match self.text.try_push_str(slice) {
                Ok(()) => {}
                Err(Full { value: _, cap: _ }) => break,
            }
            rem -= chunk;
        }
        self.text.clear();
        core::hint::black_box(&self.text);
    }
}

impl PartialEq for AuthToken {
    fn eq(&self, other: &Self) -> bool {
        let a = self.text.as_bytes();
        let b = other.text.as_bytes();
        if a.len() != b.len() {
            return false;
        }
        let mut diff = 0u8;
        for (&x, &y) in a.iter().zip(b.iter()) {
            diff |= x ^ y;
        }
        diff == 0
    }
}

impl Eq for AuthToken {}

impl Show for AuthToken {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("<redacted>");
    }
}

impl DebugForm for AuthToken {
    fn debug_form(&self, out: &mut dyn Put) {
        out.put_str("<redacted>");
    }
}

/// Which credential source provided an [`AuthToken`], safe for logs and 401 diagnostics.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CredentialSource {
    /// Environment variable (`CARGO_REGISTRIES_<NAME>_TOKEN` or `CARGO_REGISTRY_TOKEN`).
    EnvVar { name: FixedString<128> },
    /// `$CARGO_HOME/credentials.toml`.
    CredentialsToml,
    /// Legacy `$CARGO_HOME/credentials`.
    LegacyCredentials,
    /// `cargo:token-from-stdout <program>`.
    TokenFromStdout { program: FixedString<256> },
    /// External Cargo credential-process v1 provider.
    CredentialProcess { program: FixedString<256> },
}

impl CredentialSource {
    pub fn env_var(name: &str) -> CredentialSource {
        CredentialSource::EnvVar { name: fixed_truncate(name) }
    }

    pub fn token_from_stdout(program: &str) -> CredentialSource {
        CredentialSource::TokenFromStdout { program: fixed_truncate(program) }
    }

    pub fn credential_process(program: &str) -> CredentialSource {
        CredentialSource::CredentialProcess { program: fixed_truncate(program) }
    }
}

impl Show for CredentialSource {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            CredentialSource::EnvVar { name } => out.str("environment variable `").str(name.as_str()).str("`"),
            CredentialSource::CredentialsToml => out.str("`$CARGO_HOME/credentials.toml`"),
            CredentialSource::LegacyCredentials => out.str("`$CARGO_HOME/credentials`"),
            CredentialSource::TokenFromStdout { program } => {
                out.str("`cargo:token-from-stdout` provider `").str(program.as_str()).str("`")
            }
            CredentialSource::CredentialProcess { program } => {
                out.str("credential-process provider `").str(program.as_str()).str("`")
            }
        };
    }
}

impl DebugForm for CredentialSource {
    fn debug_form(&self, out: &mut dyn Put) {
        match self {
            CredentialSource::EnvVar { name } => {
                let _ = out.debug_struct("EnvVar", |s| s.field("name", &name.as_str()));
            }
            CredentialSource::CredentialsToml => out.put_str("CredentialsToml"),
            CredentialSource::LegacyCredentials => out.put_str("LegacyCredentials"),
            CredentialSource::TokenFromStdout { program } => {
                let _ = out.debug_struct("TokenFromStdout", |s| s.field("program", &program.as_str()));
            }
            CredentialSource::CredentialProcess { program } => {
                let _ = out.debug_struct("CredentialProcess", |s| s.field("program", &program.as_str()));
            }
        }
    }
}

/// A resolved registry credential: its registry name, redacted token, and human-readable source.
#[derive(Clone, PartialEq, Eq)]
pub struct ResolvedCredential {
    pub registry: FixedString<128>,
    pub token: AuthToken,
    pub source: CredentialSource,
}

/// Structured, zero-heap, secret-free diagnostic attached to a `401 Unauthorized` response.
///
/// Names the registry and which credential source was sent (or which sources were checked when no
/// credentials were configured), and by construction can never carry token bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnauthorizedInfo {
    /// Registry name or index URL.
    pub registry: FixedString<128>,
    /// Credential source sent, or sources checked when no token was configured.
    pub source: FixedString<192>,
    /// Whether an `Authorization` header was actually sent on the rejected request.
    pub token_sent: bool,
}

impl UnauthorizedInfo {
    /// Builds an [`UnauthorizedInfo`], truncating long names on a UTF-8 character boundary so
    /// constructing an error can never panic (rule 20).
    pub fn new(registry: &str, source: &str, token_sent: bool) -> UnauthorizedInfo {
        UnauthorizedInfo {
            registry: fixed_truncate::<128>(registry),
            source: fixed_truncate::<192>(source),
            token_sent,
        }
    }

    pub fn registry_str(&self) -> &str {
        self.registry.as_str()
    }

    pub fn source_str(&self) -> &str {
        self.source.as_str()
    }
}

impl Show for UnauthorizedInfo {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let registry = self.registry_str();
        let source = self.source_str();
        out.str("401 Unauthorized from registry `").str(registry).str("`: ");
        if self.token_sent {
            out.str("credentials from ")
                .str(source)
                .str(" were rejected (verify that the token is valid and has read access)");
        } else {
            out.str("authentication required, no credentials found (checked ")
                .str(source)
                .str(")");
        }
    }
}

pub(crate) fn fixed_truncate<const N: usize>(text: &str) -> FixedString<N> {
    let mut out = FixedString::<N>::new();
    let mut end = text.len().min(N);
    while end > 0 && !text.is_char_boundary(end) {
        end -= 1;
    }
    if let Some(slice) = text.get(..end) {
        match out.try_push_str(slice) {
            Ok(()) | Err(Full { value: _, cap: _ }) => {}
        }
    }
    out
}

/// Why reading an explicit environment variable failed.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EnvReadError {
    /// The variable name was not a valid environment variable identifier.
    InvalidName,
    /// The narrowed `Env` capability denied reading this variable (never treated as unset).
    NotAllowed,
}

impl Show for EnvReadError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            EnvReadError::InvalidName => out.str("is not a valid environment variable name"),
            EnvReadError::NotAllowed => out.str("is not allowed by the command's environment grant"),
        };
    }
}

/// Explicit environment-variable reader capability (rule 75: zero ambient `std::env::var`).
pub trait EnvLookup {
    fn get(&self, name: &str) -> Result<Option<&str>, EnvReadError>;
}

/// Empty environment lookup: every variable is unset.
#[derive(Clone, Copy, Default)]
pub struct NoEnv;

impl EnvLookup for NoEnv {
    fn get(&self, _name: &str) -> Result<Option<&str>, EnvReadError> {
        Ok(None)
    }
}

impl EnvLookup for &[(&str, &str)] {
    fn get(&self, name: &str) -> Result<Option<&str>, EnvReadError> {
        Ok(self.iter().rev().find(|(k, _)| *k == name).map(|(_, v)| *v))
    }
}

/// Output returned by an external credential provider process.
///
/// [`DebugForm`] redacts `stdout` so tokens written by `cargo:token-from-stdout` or
/// credential-process helpers are never exposed in logs or assertion messages.
pub struct ProcessOutput<'id> {
    pub exit_code: i32,
    pub stdout: UnmanagedVec<'id, u8>,
    pub stderr: FixedString<MAX_STDERR_SNIPPET_BYTES>,
}

impl<'id, A: core::alloc::Allocator> DropWith<&BrandedAlloc<'id, A>> for ProcessOutput<'id> {
    fn drop_with(mut self, alloc: &BrandedAlloc<'id, A>) {
        self.stdout.as_mut_slice().fill(0);
        core::hint::black_box(self.stdout.as_slice());
        self.stdout.free(alloc);
    }
}

impl DebugForm for ProcessOutput<'_> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug_struct("ProcessOutput", |s| {
            s.field("exit_code", &self.exit_code)
                .field("stdout", &"<redacted>")
                .field("stderr", &self.stderr.as_str())
        });
    }
}

/// Why invoking an external credential provider failed at the driver layer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProcessFailure {
    /// The driver has no external process capability (e.g., simulated or offline-only context).
    Unsupported,
    /// The OS refused to spawn the configured program (missing binary, permissions, etc.).
    SpawnFailed,
    /// The process exceeded its bounded timeout and was killed (rule 18).
    TimedOut { timeout_ms: u64 },
    /// The process wrote more bytes to stdout than `max_output_bytes` (rule 18).
    OutputTooLarge { most_bytes: usize },
    /// The process was terminated by a signal instead of exiting normally.
    Signaled { signal: Option<i32> },
}

impl Show for ProcessFailure {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ProcessFailure::Unsupported => out.str("external credential processes are unavailable in this context"),
            ProcessFailure::SpawnFailed => out.str("could not spawn credential provider process"),
            ProcessFailure::TimedOut { timeout_ms } => {
                out.str("credential provider timed out after ").int(timeout_ms).str(" ms")
            }
            ProcessFailure::OutputTooLarge { most_bytes } => {
                out.str("credential provider stdout exceeded ").int(most_bytes).str(" bytes")
            }
            ProcessFailure::Signaled { signal: Some(sig) } => {
                out.str("credential provider terminated by signal ").int(sig)
            }
            ProcessFailure::Signaled { signal: None } => out.str("credential provider terminated by a signal"),
        };
    }
}

/// Explicit driver seam for running external credential providers with a bounded timeout
/// (rules 14, 18, and 75).
pub trait CredentialProcess {
    #[expect(clippy::too_many_arguments, reason = "explicit process invocation boundary with bounded timeout and byte cap")]
    fn run<'id>(
        &mut self,
        program: &str,
        args: &[&str],
        stdin: &[u8],
        extra_env: &[(&str, &str)],
        timeout_ms: u64,
        max_output_bytes: usize,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProcessOutput<'id>, ProcessFailure>;
}

/// Process runner that refuses external process execution cleanly (`ProcessFailure::Unsupported`).
#[derive(Clone, Copy, Default)]
pub struct NoCredentialProcess;

impl CredentialProcess for NoCredentialProcess {
    fn run<'id>(
        &mut self,
        _program: &str,
        _args: &[&str],
        _stdin: &[u8],
        _extra_env: &[(&str, &str)],
        _timeout_ms: u64,
        _max_output_bytes: usize,
        _alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProcessOutput<'id>, ProcessFailure> {
        Err(ProcessFailure::Unsupported)
    }
}

/// Explicit Cargo credential and configuration files supplied by the driver (rule 75).
#[derive(Clone, Copy, Default)]
pub struct CredentialsFiles<'c> {
    /// Contents of `$CARGO_HOME/credentials.toml`, if present.
    pub credentials_toml: Option<&'c str>,
    /// Contents of legacy `$CARGO_HOME/credentials`, read when `credentials.toml` is absent.
    pub legacy_credentials: Option<&'c str>,
    /// Contents of `$CARGO_HOME/config.toml` (or legacy `$CARGO_HOME/config`), if present.
    pub cargo_config_toml: Option<&'c str>,
    /// Contents of project `.cargo/config.toml` (or legacy `.cargo/config`), higher precedence
    /// than `$CARGO_HOME/config.toml`.
    pub project_config_toml: Option<&'c str>,
}

/// Inputs to [`resolve_credential`].
#[derive(Clone, Copy)]
pub struct ResolveInput<'c> {
    /// Cargo registry name (e.g. `"my-private"` or [`DEFAULT_REGISTRY_NAME`]).
    pub registry_name: &'c str,
    /// Sparse index URL (e.g. `"sparse+https://registry.example.com/index/"`).
    pub index_url: &'c str,
    /// Explicit Cargo config/credentials file contents read by the driver.
    pub files: CredentialsFiles<'c>,
    /// Bounded timeout for external credential processes, in milliseconds.
    pub process_timeout_ms: u64,
    /// Maximum stdout bytes accepted from an external credential process.
    pub max_process_output_bytes: usize,
}

impl<'c> ResolveInput<'c> {
    pub const fn new(registry_name: &'c str, index_url: &'c str, files: CredentialsFiles<'c>) -> ResolveInput<'c> {
        ResolveInput {
            registry_name,
            index_url,
            files,
            process_timeout_ms: DEFAULT_PROCESS_TIMEOUT_MS,
            max_process_output_bytes: MAX_PROCESS_OUTPUT_BYTES,
        }
    }
}

/// Result of [`resolve_credential`] when no configuration or provider error occurred.
#[derive(PartialEq, Eq)]
pub enum ResolveOutcome {
    /// A valid credential was found and validated.
    Found(ResolvedCredential),
    /// No credential was configured; `checked_sources` lists the places checked for 401 diagnostics.
    Missing {
        registry: FixedString<128>,
        checked_sources: FixedString<256>,
    },
}

/// Why resolving credentials for a registry failed loudly (rule 3: never silently fall back).
///
/// No variant ever carries raw token bytes or raw provider stdout.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AuthError {
    /// Reading an environment variable was refused by the `Env` capability.
    EnvAccess {
        registry: FixedString<128>,
        var: FixedString<128>,
        why: EnvReadError,
    },
    /// A Cargo `credentials.toml` or `config.toml` file failed TOML parsing.
    MalformedToml {
        file: &'static str,
        line: usize,
        col: usize,
    },
    /// A key inside `credentials.toml` or `config.toml` had the wrong type or invalid syntax.
    InvalidConfig {
        file: &'static str,
        field: &'static str,
        why: &'static str,
    },
    /// A token read from an environment variable, file, or provider failed validation.
    InvalidToken {
        registry: FixedString<128>,
        source: CredentialSource,
        why: TokenRefused,
    },
    /// An unported OS keychain or built-in provider (`cargo:macos-keychain`, `cargo:libsecret`,
    /// `cargo:wincred`, `cargo:paseto`, ...) was configured (rule 3: loud refusal with remedy).
    UnportedProvider {
        registry: FixedString<128>,
        provider: FixedString<128>,
        env_var: FixedString<128>,
    },
    /// Invoking `cargo:token-from-stdout` or an external credential-process provider failed.
    ProcessFailed {
        registry: FixedString<128>,
        program: FixedString<256>,
        failure: ProcessFailure,
    },
    /// An external credential provider exited with a non-zero exit code.
    ProcessExitedNonZero {
        registry: FixedString<128>,
        program: FixedString<256>,
        exit_code: i32,
        stderr: FixedString<MAX_STDERR_SNIPPET_BYTES>,
    },
    /// A `cargo:token-from-stdout` provider wrote non-UTF-8 bytes to stdout.
    ProcessNonUtf8 {
        registry: FixedString<128>,
        program: FixedString<256>,
    },
    /// An external credential-process v1 provider returned invalid protocol JSON or `ok: false`.
    CredentialProcessProtocol {
        registry: FixedString<128>,
        program: FixedString<256>,
        detail: FixedString<MAX_STDERR_SNIPPET_BYTES>,
    },
}

impl Show for AuthError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            AuthError::EnvAccess { registry, var, why } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: environment variable `")
                    .str(var.as_str())
                    .str("` ")
                    .show(why);
            }
            AuthError::MalformedToml { file, line, col } => {
                out.str("failed to parse `")
                    .str(file)
                    .str("` as TOML at line ")
                    .int(*line)
                    .str(", column ")
                    .int(*col);
            }
            AuthError::InvalidConfig { file, field, why } => {
                out.str("invalid `")
                    .str(field)
                    .str("` in `")
                    .str(file)
                    .str("`: ")
                    .str(why);
            }
            AuthError::InvalidToken { registry, source, why } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: invalid token from ")
                    .show(source)
                    .str(": ")
                    .show(why);
            }
            AuthError::UnportedProvider { registry, provider, env_var } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: credential provider `")
                    .str(provider.as_str())
                    .str("` is not yet supported by blaze (no silent fallback); set `")
                    .str(env_var.as_str())
                    .str("` or configure ");
                if registry.as_str() == DEFAULT_REGISTRY_NAME {
                    out.str("`[registry] token = \"...\"`");
                } else {
                    out.str("`[registries.").str(registry.as_str()).str("] token = \"...\"`");
                }
                out.str(" in `$CARGO_HOME/credentials.toml`");
            }
            AuthError::ProcessFailed { registry, program, failure } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: credential provider `")
                    .str(program.as_str())
                    .str("`: ")
                    .show(failure);
            }
            AuthError::ProcessExitedNonZero { registry, program, exit_code, stderr } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: credential provider `")
                    .str(program.as_str())
                    .str("` exited with status ")
                    .int(*exit_code);
                if !stderr.is_empty() {
                    out.str(": ").str(stderr.as_str());
                }
            }
            AuthError::ProcessNonUtf8 { registry, program } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: credential provider `")
                    .str(program.as_str())
                    .str("` wrote non-UTF-8 bytes to stdout");
            }
            AuthError::CredentialProcessProtocol { registry, program, detail } => {
                out.str("registry `")
                    .str(registry.as_str())
                    .str("`: credential-process provider `")
                    .str(program.as_str())
                    .str("`: ")
                    .str(detail.as_str());
            }
        }
    }
}

/// Computes Cargo's normalized environment variable name for a registry.
///
/// - For `crates-io` (`DEFAULT_REGISTRY_NAME`): `CARGO_REGISTRY_<SUFFIX>` (e.g.
///   `CARGO_REGISTRY_TOKEN`).
/// - For a named registry `<name>`: `CARGO_REGISTRIES_<UPPER_UNDERSCORE_NAME>_<SUFFIX>` (e.g.
///   `"my-private"` + `"TOKEN"` -> `"CARGO_REGISTRIES_MY_PRIVATE_TOKEN"`).
pub fn registry_env_var_in<'a>(registry_name: &str, suffix: &str, alloc: Alloc<'a>) -> String<Alloc<'a>> {
    let mut out = String::new_in(alloc);
    if registry_name == DEFAULT_REGISTRY_NAME {
        out.str("CARGO_REGISTRY_").str(suffix);
        return out;
    }
    out.str("CARGO_REGISTRIES_");
    for ch in registry_name.chars() {
        if ch == '-' {
            out.push('_');
        } else {
            out.push(ch.to_ascii_uppercase());
        }
    }
    out.str("_").str(suffix);
    out
}

/// Finds the configured Cargo registry name whose `[registries.<name>] index` matches `index_url`.
///
/// Returns `Ok(Some("crates-io"))` for `crates.io`'s sparse index, checks project
/// `.cargo/config.toml` before `$CARGO_HOME/config.toml`, and normalizes trailing `/` slashes.
pub fn registry_name_for_index<'a>(
    index_url: &str,
    files: &CredentialsFiles<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<String<Alloc<'a>>>, AuthError> {
    let target = normalize_index_url(index_url);
    if target == normalize_index_url(crate::index::request::CRATES_IO_INDEX) {
        return Ok(Some(String::from_str_in(DEFAULT_REGISTRY_NAME, alloc)));
    }
    for (file, maybe_text) in [
        (".cargo/config.toml", files.project_config_toml),
        ("$CARGO_HOME/config.toml", files.cargo_config_toml),
    ] {
        let Some(text) = maybe_text else { continue };
        let found = parse_toml_for_index_name(file, text, target, alloc)?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

fn normalize_index_url(url: &str) -> &str {
    let stripped = url.strip_prefix("sparse+").unwrap_or(url);
    stripped.trim_end_matches('/')
}

fn parse_toml_for_index_name<'a>(
    file: &'static str,
    text: &str,
    target: &str,
    alloc: Alloc<'a>,
) -> Result<Option<String<Alloc<'a>>>, AuthError> {
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let entries = LinearGuard::new(parse_cargo_toml(file, text, &ba)?, |e| e.free_elements_with(&ba));
        for entry in entries.iter() {
            // `[registries.<name>] index = "..."` -> path ["registries", name, "index"]
            if let [a, b, c] = entry.path.as_slice()
                && a.as_str() == "registries"
                && c.as_str() == "index"
                && let TomlVal::Str(idx) = &entry.value
                && normalize_index_url(idx.as_str()) == target
            {
                return Ok(Some(String::from_str_in(b.as_str(), alloc)));
            }
        }
        Ok(None)
    })
}

/// Resolves credentials for a Cargo registry following Cargo's precedence order without ambient IO.
///
/// Precedence:
/// 1. `CARGO_REGISTRIES_<UPPER_UNDERSCORE_NAME>_TOKEN` (or `CARGO_REGISTRY_TOKEN` for `crates-io`),
/// 2. `$CARGO_HOME/credentials.toml` (or legacy `$CARGO_HOME/credentials` when `credentials.toml` is
///    absent) `[registries.<name>] token = "..."` (or `[registry] token = "..."` for `crates-io`),
/// 3. Configured `cargo:token-from-stdout <cmd>` or external credential-process v1 provider,
/// 4. Loud typed refusal for unported OS keychain providers (`cargo:macos-keychain`,
///    `cargo:libsecret`, `cargo:wincred`).
pub fn resolve_credential(
    input: &ResolveInput<'_>,
    env: &impl EnvLookup,
    process: &mut impl CredentialProcess,
    alloc: Alloc<'_>,
) -> Result<ResolveOutcome, AuthError> {
    let registry = fixed_truncate::<128>(input.registry_name);
    let env_token_var = registry_env_var_in(input.registry_name, "TOKEN", alloc);
    let env_token_fixed = fixed_truncate::<128>(env_token_var.as_str());
    let mut checked = String::new_in(alloc);
    checked.str("`").str(env_token_var.as_str()).str("`");

    // 1. Environment variable (`CARGO_REGISTRIES_<NAME>_TOKEN` / `CARGO_REGISTRY_TOKEN`).
    match env.get(env_token_var.as_str()) {
        Ok(Some(raw)) => {
            let source = CredentialSource::EnvVar { name: env_token_fixed };
            let token = AuthToken::new(raw).map_err(|why| AuthError::InvalidToken {
                registry,
                source,
                why,
            })?;
            return Ok(ResolveOutcome::Found(ResolvedCredential { registry, token, source }));
        }
        Ok(None) => {}
        Err(why) => {
            return Err(AuthError::EnvAccess { registry, var: env_token_fixed, why });
        }
    }

    // 2. `$CARGO_HOME/credentials.toml` (or legacy `$CARGO_HOME/credentials` when absent).
    let (cred_file_name, cred_text, cred_source) = match (input.files.credentials_toml, input.files.legacy_credentials) {
        (Some(text), _) => ("$CARGO_HOME/credentials.toml", Some(text), CredentialSource::CredentialsToml),
        (None, Some(text)) => ("$CARGO_HOME/credentials", Some(text), CredentialSource::LegacyCredentials),
        (None, None) => ("$CARGO_HOME/credentials.toml", None, CredentialSource::CredentialsToml),
    };
    checked.str(", `").str(cred_file_name).str("`");

    if let Some(text) = cred_text {
        let maybe_token = extract_toml_token(cred_file_name, text, input.registry_name, alloc)?;
        if let Some(raw_token) = maybe_token {
            let token = AuthToken::new(raw_token.as_str()).map_err(|why| AuthError::InvalidToken {
                registry,
                source: cred_source,
                why,
            })?;
            return Ok(ResolveOutcome::Found(ResolvedCredential { registry, token, source: cred_source }));
        }
    }

    // 3 & 4. Explicit credential providers (per-registry first, then global-credential-providers).
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let providers = LinearGuard::new(collect_providers(input, env, &ba)?, |p| p.free_elements_with(&ba));
        for provider in providers.iter() {
            match provider {
                ProviderSpec::Token => {}
                ProviderSpec::TokenFromStdout { program, args } => {
                    checked.str(", `cargo:token-from-stdout ").str(program.as_str()).str("`");
                    let token = run_token_from_stdout(input, program.as_str(), args.as_slice(), process, alloc)?;
                    return Ok(ResolveOutcome::Found(ResolvedCredential {
                        registry,
                        token,
                        source: CredentialSource::token_from_stdout(program.as_str()),
                    }));
                }
                ProviderSpec::ExternalProcess { program, args } => {
                    checked.str(", credential-process `").str(program.as_str()).str("`");
                    let token = run_credential_process(input, program.as_str(), args.as_slice(), process, alloc)?;
                    return Ok(ResolveOutcome::Found(ResolvedCredential {
                        registry,
                        token,
                        source: CredentialSource::credential_process(program.as_str()),
                    }));
                }
                ProviderSpec::UnportedKeychain { provider } => {
                    return Err(AuthError::UnportedProvider {
                        registry,
                        provider: fixed_truncate(provider),
                        env_var: env_token_fixed,
                    });
                }
                ProviderSpec::UnportedBuiltin { provider } => {
                    return Err(AuthError::UnportedProvider {
                        registry,
                        provider: fixed_truncate(provider.as_str()),
                        env_var: env_token_fixed,
                    });
                }
            }
        }
        Ok(ResolveOutcome::Missing {
            registry,
            checked_sources: fixed_truncate(checked.as_str()),
        })
    })
}

enum ProviderSpec<'id> {
    Token,
    TokenFromStdout {
        program: UnmanagedString<'id>,
        args: UnmanagedVec<'id, UnmanagedString<'id>>,
    },
    ExternalProcess {
        program: UnmanagedString<'id>,
        args: UnmanagedVec<'id, UnmanagedString<'id>>,
    },
    UnportedKeychain {
        provider: &'static str,
    },
    UnportedBuiltin {
        provider: UnmanagedString<'id>,
    },
}

impl<'id, A: core::alloc::Allocator> DropWith<&BrandedAlloc<'id, A>> for ProviderSpec<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            ProviderSpec::Token | ProviderSpec::UnportedKeychain { .. } => {}
            ProviderSpec::TokenFromStdout { program, args } | ProviderSpec::ExternalProcess { program, args } => {
                program.drop_with(alloc);
                args.free_elements_with(alloc);
            }
            ProviderSpec::UnportedBuiltin { provider } => provider.drop_with(alloc),
        }
    }
}

fn matches_registry_key(path: &[UnmanagedString<'_>], registry_name: &str, field: &str) -> bool {
    if registry_name == DEFAULT_REGISTRY_NAME {
        matches!(path, [a, b] if a.as_str() == "registry" && b.as_str() == field)
    } else {
        matches!(path, [a, b, c] if a.as_str() == "registries" && b.as_str() == registry_name && c.as_str() == field)
    }
}

fn extract_toml_token<'a>(
    file: &'static str,
    text: &str,
    registry_name: &str,
    alloc: Alloc<'a>,
) -> Result<Option<String<Alloc<'a>>>, AuthError> {
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let entries = LinearGuard::new(parse_cargo_toml(file, text, &ba)?, |e| e.free_elements_with(&ba));
        let mut found = None;
        for entry in entries.iter() {
            if matches_registry_key(entry.path.as_slice(), registry_name, "token") {
                match &entry.value {
                    TomlVal::Str(s) => found = Some(String::from_str_in(s.as_str(), alloc)),
                    _ => {
                        return Err(AuthError::InvalidConfig {
                            file,
                            field: "token",
                            why: "must be a string",
                        });
                    }
                }
            }
        }
        Ok(found)
    })
}

fn collect_providers<'id>(
    input: &ResolveInput<'_>,
    env: &impl EnvLookup,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<UnmanagedVec<'id, ProviderSpec<'id>>, AuthError> {
    let mut out = LinearGuard::new(UnmanagedVec::new(), |v| v.free_elements_with(alloc));

    // Per-registry env override: `CARGO_REGISTRIES_<NAME>_CREDENTIAL_PROVIDER` (or
    // `CARGO_REGISTRY_CREDENTIAL_PROVIDER` for `crates-io`).
    let env_provider_var = registry_env_var_in(input.registry_name, "CREDENTIAL_PROVIDER", *alloc.alloc());
    match env.get(env_provider_var.as_str()) {
        Ok(Some(raw)) => {
            out.push(alloc, parse_provider_str("environment", "credential-provider", raw, alloc)?);
            return Ok(LinearGuard::dismiss(out));
        }
        Ok(None) => {}
        Err(why) => {
            return Err(AuthError::EnvAccess {
                registry: fixed_truncate(input.registry_name),
                var: fixed_truncate(env_provider_var.as_str()),
                why,
            });
        }
    }

    // Per-registry TOML `credential-provider` (project config > cargo config > credentials file).
    let cred_source = match (input.files.credentials_toml, input.files.legacy_credentials) {
        (Some(t), _) => ("$CARGO_HOME/credentials.toml", Some(t)),
        (None, Some(t)) => ("$CARGO_HOME/credentials", Some(t)),
        (None, None) => ("$CARGO_HOME/credentials.toml", None),
    };
    for (file, maybe_text) in [
        (".cargo/config.toml", input.files.project_config_toml),
        ("$CARGO_HOME/config.toml", input.files.cargo_config_toml),
        cred_source,
    ] {
        let Some(text) = maybe_text else { continue };
        if let Some(spec) = extract_per_registry_provider(file, text, input.registry_name, alloc)? {
            out.push(alloc, spec);
            return Ok(LinearGuard::dismiss(out));
        }
    }

    // Global providers: `CARGO_REGISTRY_GLOBAL_CREDENTIAL_PROVIDERS`, then project config, then
    // `$CARGO_HOME/config.toml`. Cargo evaluates global-credential-providers from last to first.
    match env.get("CARGO_REGISTRY_GLOBAL_CREDENTIAL_PROVIDERS") {
        Ok(Some(raw)) => {
            let trimmed = raw.trim();
            if !trimmed.is_empty() {
                // Cargo allows comma- or whitespace-separated list in env (or single provider).
                let mut entries = Vec::new_in(*alloc.alloc());
                for part in trimmed.split(',') {
                    let p = part.trim();
                    if !p.is_empty() {
                        entries.push(p);
                    }
                }
                for entry in entries.iter().rev() {
                    out.push(alloc, parse_provider_str("environment", "global-credential-providers", entry, alloc)?);
                }
                return Ok(LinearGuard::dismiss(out));
            }
        }
        Ok(None) => {}
        Err(why) => {
            return Err(AuthError::EnvAccess {
                registry: fixed_truncate(input.registry_name),
                var: fixed_truncate("CARGO_REGISTRY_GLOBAL_CREDENTIAL_PROVIDERS"),
                why,
            });
        }
    }

    for (file, maybe_text) in [
        (".cargo/config.toml", input.files.project_config_toml),
        ("$CARGO_HOME/config.toml", input.files.cargo_config_toml),
    ] {
        let Some(text) = maybe_text else { continue };
        let global = extract_global_providers(file, text, alloc)?;
        if !global.is_empty() {
            return Ok(global);
        }
        global.free_elements_with(alloc);
    }

    Ok(LinearGuard::dismiss(out))
}

fn extract_per_registry_provider<'id>(
    file: &'static str,
    text: &str,
    registry_name: &str,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Option<ProviderSpec<'id>>, AuthError> {
    let entries = LinearGuard::new(parse_cargo_toml(file, text, alloc)?, |e| e.free_elements_with(alloc));
    let mut found: Option<ProviderSpec<'id>> = None;
    for entry in entries.iter() {
        if matches_registry_key(entry.path.as_slice(), registry_name, "credential-provider") {
            let next = match parse_provider_toml_val(file, "credential-provider", &entry.value, alloc) {
                Ok(v) => v,
                Err(e) => {
                    if let Some(prev) = found {
                        prev.drop_with(alloc);
                    }
                    return Err(e);
                }
            };
            if let Some(prev) = found {
                prev.drop_with(alloc);
            }
            found = Some(next);
        }
    }
    Ok(found)
}

fn extract_global_providers<'id>(
    file: &'static str,
    text: &str,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<UnmanagedVec<'id, ProviderSpec<'id>>, AuthError> {
    let entries = LinearGuard::new(parse_cargo_toml(file, text, alloc)?, |e| e.free_elements_with(alloc));
    let mut out: LinearGuard<UnmanagedVec<'id, ProviderSpec<'id>>, _> =
        LinearGuard::new(UnmanagedVec::new(), |v| v.free_elements_with(alloc));
    for entry in entries.iter() {
        if let [a, b] = entry.path.as_slice()
            && a.as_str() == "registry"
            && b.as_str() == "global-credential-providers"
        {
            out.clear_elements_with(alloc, |spec, ba| spec.drop_with(ba));
            let TomlVal::StrArray(list) = &entry.value else {
                return Err(AuthError::InvalidConfig {
                    file,
                    field: "global-credential-providers",
                    why: "must be an array of provider strings",
                });
            };
            // Cargo evaluates `global-credential-providers` in reverse order (last wins).
            for s in list.iter().rev() {
                out.push(alloc, parse_provider_str(file, "global-credential-providers", s.as_str(), alloc)?);
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}

fn parse_provider_toml_val<'id>(
    file: &'static str,
    field: &'static str,
    val: &TomlVal<'_>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ProviderSpec<'id>, AuthError> {
    match val {
        TomlVal::Str(s) => parse_provider_str(file, field, s.as_str(), alloc),
        TomlVal::StrArray(list) => {
            if list.len() > MAX_PROVIDER_ARGS {
                return Err(AuthError::InvalidConfig {
                    file,
                    field,
                    why: "too many arguments in credential-provider array",
                });
            }
            let mut parts = Vec::with_capacity_in(list.len(), *alloc.alloc());
            for elem in list.iter() {
                parts.push(elem.as_str());
            }
            classify_provider_parts(file, field, parts.as_slice(), alloc)
        }
        TomlVal::Other => Err(AuthError::InvalidConfig {
            file,
            field,
            why: "must be a string or an array of strings",
        }),
    }
}

fn parse_provider_str<'id>(
    file: &'static str,
    field: &'static str,
    raw: &str,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ProviderSpec<'id>, AuthError> {
    let mut parts = Vec::new_in(*alloc.alloc());
    for token in raw.split_ascii_whitespace() {
        if parts.len() >= MAX_PROVIDER_ARGS {
            return Err(AuthError::InvalidConfig {
                file,
                field,
                why: "too many arguments in credential-provider string",
            });
        }
        parts.push(token);
    }
    classify_provider_parts(file, field, parts.as_slice(), alloc)
}

fn classify_provider_parts<'id>(
    file: &'static str,
    field: &'static str,
    parts: &[&str],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ProviderSpec<'id>, AuthError> {
    let Some(&head) = parts.first() else {
        return Err(AuthError::InvalidConfig { file, field, why: "credential-provider must not be empty" });
    };
    match head {
        PROVIDER_TOKEN => Ok(ProviderSpec::Token),
        PROVIDER_MACOS_KEYCHAIN => Ok(ProviderSpec::UnportedKeychain { provider: PROVIDER_MACOS_KEYCHAIN }),
        PROVIDER_LIBSECRET => Ok(ProviderSpec::UnportedKeychain { provider: PROVIDER_LIBSECRET }),
        PROVIDER_WINCRED => Ok(ProviderSpec::UnportedKeychain { provider: PROVIDER_WINCRED }),
        PROVIDER_TOKEN_FROM_STDOUT => {
            let Some(&prog) = parts.get(1) else {
                return Err(AuthError::InvalidConfig {
                    file,
                    field,
                    why: "`cargo:token-from-stdout` requires a command to execute",
                });
            };
            let program = UnmanagedString::from_str_in(alloc, prog);
            let mut args = UnmanagedVec::with_capacity_in(alloc, parts.len().saturating_sub(2));
            for &arg in parts.iter().skip(2) {
                args.push(alloc, UnmanagedString::from_str_in(alloc, arg));
            }
            Ok(ProviderSpec::TokenFromStdout { program, args })
        }
        other if other.starts_with("cargo:") => Ok(ProviderSpec::UnportedBuiltin {
            provider: UnmanagedString::from_str_in(alloc, other),
        }),
        _ => {
            let program = UnmanagedString::from_str_in(alloc, head);
            let mut args = UnmanagedVec::with_capacity_in(alloc, parts.len().saturating_sub(1));
            for &arg in parts.iter().skip(1) {
                args.push(alloc, UnmanagedString::from_str_in(alloc, arg));
            }
            Ok(ProviderSpec::ExternalProcess { program, args })
        }
    }
}

fn run_token_from_stdout(
    input: &ResolveInput<'_>,
    program: &str,
    args: &[UnmanagedString<'_>],
    process: &mut impl CredentialProcess,
    alloc: Alloc<'_>,
) -> Result<AuthToken, AuthError> {
    let mut arg_refs = Vec::with_capacity_in(args.len(), alloc);
    for a in args {
        arg_refs.push(a.as_str());
    }
    let extra_env = build_provider_env(input);
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let output = process
            .run(
                program,
                arg_refs.as_slice(),
                b"",
                &extra_env,
                input.process_timeout_ms,
                input.max_process_output_bytes,
                &ba,
            )
            .map_err(|failure| AuthError::ProcessFailed {
                registry: fixed_truncate(input.registry_name),
                program: fixed_truncate(program),
                failure,
            })?;
        let output = LinearGuard::new(output, |o| o.drop_with(&ba));
        if output.exit_code != 0 {
            return Err(AuthError::ProcessExitedNonZero {
                registry: fixed_truncate(input.registry_name),
                program: fixed_truncate(program),
                exit_code: output.exit_code,
                stderr: fixed_truncate(output.stderr.as_str().trim()),
            });
        }
        let text = core::str::from_utf8(output.stdout.as_slice()).map_err(|_| AuthError::ProcessNonUtf8 {
            registry: fixed_truncate(input.registry_name),
            program: fixed_truncate(program),
        })?;
        let trimmed = text.trim_end_matches(['\r', '\n']);
        AuthToken::new(trimmed).map_err(|why| AuthError::InvalidToken {
            registry: fixed_truncate(input.registry_name),
            source: CredentialSource::token_from_stdout(program),
            why,
        })
    })
}

fn run_credential_process(
    input: &ResolveInput<'_>,
    program: &str,
    args: &[UnmanagedString<'_>],
    process: &mut impl CredentialProcess,
    alloc: Alloc<'_>,
) -> Result<AuthToken, AuthError> {
    let mut arg_refs = Vec::with_capacity_in(args.len() + 1, alloc);
    for a in args {
        arg_refs.push(a.as_str());
    }
    arg_refs.push("--cargo-plugin");

    let mut stdin = String::new_in(alloc);
    encode_credential_request_in(input.index_url, Some(input.registry_name), &mut stdin);

    let extra_env = build_provider_env(input);
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let output = process
            .run(
                program,
                arg_refs.as_slice(),
                stdin.as_str().as_bytes(),
                &extra_env,
                input.process_timeout_ms,
                input.max_process_output_bytes,
                &ba,
            )
            .map_err(|failure| AuthError::ProcessFailed {
                registry: fixed_truncate(input.registry_name),
                program: fixed_truncate(program),
                failure,
            })?;
        let output = LinearGuard::new(output, |o| o.drop_with(&ba));
        if output.exit_code != 0 {
            return Err(AuthError::ProcessExitedNonZero {
                registry: fixed_truncate(input.registry_name),
                program: fixed_truncate(program),
                exit_code: output.exit_code,
                stderr: fixed_truncate(output.stderr.as_str().trim()),
            });
        }
        parse_credential_response_in(input.registry_name, program, output.stdout.as_slice(), alloc)
    })
}

fn build_provider_env<'c>(input: &ResolveInput<'c>) -> [(&'static str, &'c str); 2] {
    [
        ("CARGO_REGISTRY_INDEX_URL", input.index_url),
        ("CARGO_REGISTRY_NAME_OPT", input.registry_name),
    ]
}

/// Encodes a Cargo credential-process v1 `get` request line as RFC 8259 JSON.
pub fn encode_credential_request_in(
    index_url: &str,
    registry_name: Option<&str>,
    out: &mut String<Alloc<'_>>,
) {
    out.str("{\"v\":1,\"registry\":{\"index-url\":");
    write_json_str(index_url, out);
    if let Some(name) = registry_name {
        out.str(",\"name\":");
        write_json_str(name, out);
    }
    out.str("},\"kind\":\"get\",\"operation\":\"read\"}\n");
}

fn write_json_str(s: &str, out: &mut String<Alloc<'_>>) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => {
                out.str("\\\"");
            }
            '\\' => {
                out.str("\\\\");
            }
            '\n' => {
                out.str("\\n");
            }
            '\r' => {
                out.str("\\r");
            }
            '\t' => {
                out.str("\\t");
            }
            c if u32::from(c) < 0x20 => {
                out.str("\\u").hex_upper_fixed(u32::from(c), 4);
            }
            c => {
                out.push(c);
            }
        }
    }
    out.push('"');
}

/// Parses a Cargo credential-process v1 JSON response from `stdout` without ever echoing raw
/// stdout (which may contain secret tokens) into error messages.
pub fn parse_credential_response_in(
    registry_name: &str,
    program: &str,
    stdout: &[u8],
    alloc: Alloc<'_>,
) -> Result<AuthToken, AuthError> {
    let proto_err = |msg: &str| AuthError::CredentialProcessProtocol {
        registry: fixed_truncate(registry_name),
        program: fixed_truncate(program),
        detail: fixed_truncate(msg),
    };
    let mut reader = JsonReader::new_in(stdout, PROCESS_JSON_LIMITS, alloc)
        .map_err(|_| proto_err("response was not valid UTF-8 or exceeded JSON limits"))?;
    let first = reader
        .next()
        .map_err(|_| proto_err("response was not valid JSON"))?
        .ok_or_else(|| proto_err("response was empty"))?;
    if !matches!(first.event, JsonEvent::StartMap) {
        return Err(proto_err("response must be a JSON object"));
    }

    let mut version: Option<u64> = None;
    let mut ok: Option<bool> = None;
    let mut token: Option<String<Alloc<'_>>> = None;
    let mut errors = String::new_in(alloc);
    let mut key = String::new_in(alloc);

    loop {
        let next = reader
            .next()
            .map_err(|_| proto_err("malformed JSON in credential-process response"))?;
        let Some(item) = next else { break };
        let JsonEvent::Key(raw_key) = item.event else { break };
        key.clear();
        raw_key.decode_into(&mut key);
        let val = reader
            .next()
            .map_err(|_| proto_err("malformed JSON value in credential-process response"))?
            .ok_or_else(|| proto_err("truncated JSON in credential-process response"))?;
        match key.as_str() {
            "v" => {
                let JsonEvent::Int(n) = val.event else {
                    return Err(proto_err("`v` field must be an integer"));
                };
                version = n.as_u64();
            }
            "ok" => {
                let JsonEvent::Bool(flag) = val.event else {
                    return Err(proto_err("`ok` field must be a boolean"));
                };
                ok = Some(flag);
            }
            "token" => match val.event {
                JsonEvent::Text(text) => token = Some(text.to_string_in(alloc)),
                JsonEvent::Null => {}
                _ => return Err(proto_err("`token` field must be a string")),
            },
            "errors" => {
                if matches!(val.event, JsonEvent::StartList) {
                    let base = reader.depth() - 1;
                    while reader.depth() > base {
                        let elem = reader
                            .next()
                            .map_err(|_| proto_err("malformed `errors` array"))?
                            .ok_or_else(|| proto_err("truncated `errors` array"))?;
                        if let JsonEvent::Text(text) = elem.event {
                            if !errors.is_empty() {
                                errors.str("; ");
                            }
                            if errors.len() < MAX_STDERR_SNIPPET_BYTES {
                                text.decode_into(&mut errors);
                            }
                        }
                    }
                } else {
                    skip_json_value(&mut reader, val.event).map_err(|()| proto_err("malformed `errors` value"))?;
                }
            }
            _ => {
                skip_json_value(&mut reader, val.event).map_err(|()| proto_err("malformed JSON field"))?;
            }
        }
    }

    if version != Some(1) {
        return Err(proto_err("unsupported credential-process protocol version (expected `\"v\": 1`)"));
    }
    match ok {
        Some(true) => {
            let Some(raw) = token else {
                return Err(proto_err("response had `\"ok\": true` without a `token` field"));
            };
            AuthToken::new(raw.as_str()).map_err(|why| AuthError::InvalidToken {
                registry: fixed_truncate(registry_name),
                source: CredentialSource::credential_process(program),
                why,
            })
        }
        Some(false) => {
            let mut msg = String::new_in(alloc);
            msg.str("provider returned `\"ok\": false`");
            if !errors.is_empty() {
                msg.str(": ").str(errors.as_str());
            }
            Err(AuthError::CredentialProcessProtocol {
                registry: fixed_truncate(registry_name),
                program: fixed_truncate(program),
                detail: fixed_truncate(msg.as_str()),
            })
        }
        None => Err(proto_err("response missing boolean `ok` field")),
    }
}

fn skip_json_value(reader: &mut JsonReader<'_, Alloc<'_>>, event: JsonEvent<'_>) -> Result<(), ()> {
    if matches!(event, JsonEvent::StartMap | JsonEvent::StartList) {
        let base = reader.depth() - 1;
        while reader.depth() > base {
            match reader.next() {
                Ok(Some(_)) => {}
                _ => return Err(()),
            }
        }
    }
    Ok(())
}

// ---- Bounded `#![no_std]` Cargo TOML credentials/config parser (no `Cargo.lock` changes) ----

const MAX_TOML_ENTRIES: usize = 4096;

enum TomlVal<'id> {
    Str(UnmanagedString<'id>),
    StrArray(UnmanagedVec<'id, UnmanagedString<'id>>),
    Other,
}

impl<'id, A: core::alloc::Allocator> DropWith<&BrandedAlloc<'id, A>> for TomlVal<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            TomlVal::Str(s) => s.drop_with(alloc),
            TomlVal::StrArray(list) => list.free_elements_with(alloc),
            TomlVal::Other => {}
        }
    }
}

struct TomlEntry<'id> {
    path: UnmanagedVec<'id, UnmanagedString<'id>>,
    value: TomlVal<'id>,
}

impl<'id, A: core::alloc::Allocator> DropWith<&BrandedAlloc<'id, A>> for TomlEntry<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.path.free_elements_with(alloc);
        self.value.drop_with(alloc);
    }
}

enum TomlFrame<'id> {
    Array {
        strings: UnmanagedVec<'id, UnmanagedString<'id>>,
        all_strings: bool,
    },
    InlineTable {
        prefix: UnmanagedVec<'id, UnmanagedString<'id>>,
        emit: bool,
        pending_path: Option<UnmanagedVec<'id, UnmanagedString<'id>>>,
    },
}

impl<'id, A: core::alloc::Allocator> DropWith<&BrandedAlloc<'id, A>> for TomlFrame<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            TomlFrame::Array { strings, .. } => strings.free_elements_with(alloc),
            TomlFrame::InlineTable { prefix, pending_path, .. } => {
                prefix.free_elements_with(alloc);
                if let Some(path) = pending_path {
                    path.free_elements_with(alloc);
                }
            }
        }
    }
}

enum ParseValState<'id> {
    WantValue,
    AfterValue(Option<TomlVal<'id>>),
}

fn clone_path_in<'id>(
    prefix: &[UnmanagedString<'id>],
    extra: &[UnmanagedString<'id>],
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> UnmanagedVec<'id, UnmanagedString<'id>> {
    let mut out = UnmanagedVec::with_capacity_in(alloc, prefix.len() + extra.len());
    for p in prefix {
        out.push(alloc, UnmanagedString::from_str_in(alloc, p.as_str()));
    }
    for p in extra {
        out.push(alloc, UnmanagedString::from_str_in(alloc, p.as_str()));
    }
    out
}

struct TomlCursor<'t> {
    file: &'static str,
    text: &'t str,
    bytes: &'t [u8],
    at: usize,
}

impl<'t> TomlCursor<'t> {
    fn new(file: &'static str, text: &'t str) -> Self {
        let stripped = text.strip_prefix('\u{feff}').unwrap_or(text);
        Self { file, text: stripped, bytes: stripped.as_bytes(), at: 0 }
    }

    fn err(&self, at: usize) -> AuthError {
        let before = self.bytes.get(..at.min(self.bytes.len())).unwrap_or(&[]);
        let line = 1 + before.iter().filter(|&&b| b == b'\n').count();
        let line_start = before.iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        let col = 1 + before.get(line_start..).unwrap_or(&[]).iter().filter(|&&b| b & 0xc0 != 0x80).count();
        AuthError::MalformedToml { file: self.file, line, col }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn starts_with(&self, prefix: &[u8]) -> bool {
        self.bytes.get(self.at..).is_some_and(|rest| rest.starts_with(prefix))
    }

    fn skip_hws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.at += 1;
        }
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                self.at += 1;
            }
            if self.peek() == Some(b'#') {
                while let Some(b) = self.peek() {
                    self.at += 1;
                    if b == b'\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn skip_line_tail(&mut self) -> Result<(), AuthError> {
        self.skip_hws();
        match self.peek() {
            None => Ok(()),
            Some(b'#') => {
                while let Some(b) = self.peek() {
                    self.at += 1;
                    if b == b'\n' {
                        break;
                    }
                }
                Ok(())
            }
            Some(b'\n') => {
                self.at += 1;
                Ok(())
            }
            Some(b'\r') => {
                self.at += 1;
                if self.peek() == Some(b'\n') {
                    self.at += 1;
                    Ok(())
                } else {
                    Err(self.err(self.at))
                }
            }
            Some(_) => Err(self.err(self.at)),
        }
    }

    fn parse_key_part<'id>(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnmanagedString<'id>, AuthError> {
        self.skip_hws();
        match self.peek() {
            Some(b'"') => self.parse_basic_string(alloc),
            Some(b'\'') => self.parse_literal_string(alloc),
            Some(_) => {
                let start = self.at;
                while let Some(b) = self.peek() {
                    if b.is_ascii_alphanumeric() || b == b'-' || b == b'_' {
                        self.at += 1;
                    } else {
                        break;
                    }
                }
                if self.at == start {
                    return Err(self.err(start));
                }
                let Some(slice) = self.text.get(start..self.at) else {
                    return Err(self.err(start));
                };
                Ok(UnmanagedString::from_str_in(alloc, slice))
            }
            None => Err(self.err(self.at)),
        }
    }

    fn parse_dotted_key<'id>(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, AuthError> {
        let mut parts = LinearGuard::new(UnmanagedVec::new(), |v| v.free_elements_with(alloc));
        loop {
            if parts.len() >= 32 {
                return Err(self.err(self.at));
            }
            let part = self.parse_key_part(alloc)?;
            parts.push(alloc, part);
            self.skip_hws();
            if self.peek() == Some(b'.') {
                self.at += 1;
            } else {
                break;
            }
        }
        Ok(LinearGuard::dismiss(parts))
    }

    fn parse_basic_string<'id>(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnmanagedString<'id>, AuthError> {
        let start = self.at;
        if self.starts_with(b"\"\"\"") {
            self.at += 3;
            if self.peek() == Some(b'\r') {
                self.at += 1;
            }
            if self.peek() == Some(b'\n') {
                self.at += 1;
            }
            let mut out = LinearGuard::new(UnmanagedString::new(), |s| s.drop_with(alloc));
            while self.at < self.bytes.len() {
                if self.starts_with(b"\"\"\"") {
                    self.at += 3;
                    return Ok(LinearGuard::dismiss(out));
                }
                if self.peek() == Some(b'\\') {
                    self.at += 1;
                    if matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                            self.at += 1;
                        }
                        continue;
                    }
                    self.parse_escape(&mut out, alloc)?;
                } else {
                    let ch = self.next_char()?;
                    out.push(alloc, ch);
                }
            }
            return Err(self.err(start));
        }
        if self.peek() != Some(b'"') {
            return Err(self.err(start));
        }
        self.at += 1;
        let mut out = LinearGuard::new(UnmanagedString::new(), |s| s.drop_with(alloc));
        while self.at < self.bytes.len() {
            match self.peek() {
                Some(b'"') => {
                    self.at += 1;
                    return Ok(LinearGuard::dismiss(out));
                }
                Some(b'\n' | b'\r') | None => return Err(self.err(self.at)),
                Some(b'\\') => {
                    self.at += 1;
                    self.parse_escape(&mut out, alloc)?;
                }
                Some(_) => {
                    let ch = self.next_char()?;
                    out.push(alloc, ch);
                }
            }
        }
        Err(self.err(start))
    }

    fn parse_escape<'id>(
        &mut self,
        out: &mut UnmanagedString<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), AuthError> {
        let pos = self.at;
        let Some(b) = self.peek() else { return Err(self.err(pos)) };
        self.at += 1;
        match b {
            b'"' => out.push(alloc, '"'),
            b'\\' => out.push(alloc, '\\'),
            b'b' => out.push(alloc, '\u{0008}'),
            b'f' => out.push(alloc, '\u{000C}'),
            b'n' => out.push(alloc, '\n'),
            b'r' => out.push(alloc, '\r'),
            b't' => out.push(alloc, '\t'),
            b'u' => {
                let ch = self.parse_unicode_hex(4)?;
                out.push(alloc, ch);
            }
            b'U' => {
                let ch = self.parse_unicode_hex(8)?;
                out.push(alloc, ch);
            }
            _ => return Err(self.err(pos)),
        }
        Ok(())
    }

    fn parse_unicode_hex(&mut self, digits: usize) -> Result<char, AuthError> {
        let start = self.at;
        let Some(slice) = self.text.get(start..start + digits) else {
            return Err(self.err(start));
        };
        let code = u32::from_str_radix(slice, 16).map_err(|_| self.err(start))?;
        let ch = char::from_u32(code).ok_or_else(|| self.err(start))?;
        self.at += digits;
        Ok(ch)
    }

    fn parse_literal_string<'id>(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<UnmanagedString<'id>, AuthError> {
        let start = self.at;
        if self.starts_with(b"'''") {
            self.at += 3;
            if self.peek() == Some(b'\r') {
                self.at += 1;
            }
            if self.peek() == Some(b'\n') {
                self.at += 1;
            }
            let body_start = self.at;
            while self.at < self.bytes.len() {
                if self.starts_with(b"'''") {
                    let Some(slice) = self.text.get(body_start..self.at) else {
                        return Err(self.err(start));
                    };
                    let s = UnmanagedString::from_str_in(alloc, slice);
                    self.at += 3;
                    return Ok(s);
                }
                self.at += 1;
            }
            return Err(self.err(start));
        }
        if self.peek() != Some(b'\'') {
            return Err(self.err(start));
        }
        self.at += 1;
        let body_start = self.at;
        while self.at < self.bytes.len() {
            match self.peek() {
                Some(b'\'') => {
                    let Some(slice) = self.text.get(body_start..self.at) else {
                        return Err(self.err(start));
                    };
                    let s = UnmanagedString::from_str_in(alloc, slice);
                    self.at += 1;
                    return Ok(s);
                }
                Some(b'\n' | b'\r') | None => return Err(self.err(self.at)),
                Some(_) => self.at += 1,
            }
        }
        Err(self.err(start))
    }

    fn next_char(&mut self) -> Result<char, AuthError> {
        let rest = self.text.get(self.at..).ok_or_else(|| self.err(self.at))?;
        let ch = rest.chars().next().ok_or_else(|| self.err(self.at))?;
        self.at += ch.len_utf8();
        Ok(ch)
    }

    /// Parses one TOML value iteratively using an explicit bounded frame stack (no recursion).
    fn parse_value_entry<'id>(
        &mut self,
        root_path: UnmanagedVec<'id, UnmanagedString<'id>>,
        out: &mut UnmanagedVec<'id, TomlEntry<'id>>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), AuthError> {
        let root_path = LinearGuard::new(root_path, |p| p.free_elements_with(alloc));
        let mut frames: LinearGuard<UnmanagedVec<'id, TomlFrame<'id>>, _> =
            LinearGuard::new(UnmanagedVec::new(), |f| f.free_elements_with(alloc));
        let mut state = ParseValState::WantValue;

        loop {
            match state {
                ParseValState::WantValue => {
                    if frames.len() > MAX_TOML_DEPTH {
                        return Err(self.err(self.at));
                    }
                    self.skip_hws();
                    match self.peek() {
                        Some(b'"') => {
                            let s = self.parse_basic_string(alloc)?;
                            state = ParseValState::AfterValue(Some(TomlVal::Str(s)));
                        }
                        Some(b'\'') => {
                            let s = self.parse_literal_string(alloc)?;
                            state = ParseValState::AfterValue(Some(TomlVal::Str(s)));
                        }
                        Some(b'[') => {
                            self.at += 1;
                            self.skip_ws_and_comments();
                            if self.peek() == Some(b']') {
                                self.at += 1;
                                state = ParseValState::AfterValue(Some(TomlVal::StrArray(UnmanagedVec::new())));
                            } else {
                                frames.push(
                                    alloc,
                                    TomlFrame::Array { strings: UnmanagedVec::new(), all_strings: true },
                                );
                                state = ParseValState::WantValue;
                            }
                        }
                        Some(b'{') => {
                            self.at += 1;
                            self.skip_ws_and_comments();
                            if self.peek() == Some(b'}') {
                                self.at += 1;
                                state = ParseValState::AfterValue(None);
                            } else {
                                let (table_prefix, emit) = match frames.last() {
                                    None => (clone_path_in(root_path.as_slice(), &[], alloc), true),
                                    Some(TomlFrame::InlineTable { pending_path: Some(p), emit, .. }) => {
                                        (clone_path_in(p.as_slice(), &[], alloc), *emit)
                                    }
                                    Some(TomlFrame::InlineTable { pending_path: None, emit, .. }) => {
                                        (UnmanagedVec::new(), *emit)
                                    }
                                    Some(TomlFrame::Array { .. }) => (UnmanagedVec::new(), false),
                                };
                                let table_prefix = LinearGuard::new(table_prefix, |p| p.free_elements_with(alloc));
                                let key_parts = LinearGuard::new(self.parse_dotted_key(alloc)?, |k| {
                                    k.free_elements_with(alloc);
                                });
                                self.skip_hws();
                                if self.peek() != Some(b'=') {
                                    return Err(self.err(self.at));
                                }
                                self.at += 1;
                                let full_path = clone_path_in(table_prefix.as_slice(), key_parts.as_slice(), alloc);
                                frames.push(
                                    alloc,
                                    TomlFrame::InlineTable {
                                        prefix: LinearGuard::dismiss(table_prefix),
                                        emit,
                                        pending_path: Some(full_path),
                                    },
                                );
                                state = ParseValState::WantValue;
                            }
                        }
                        Some(_) => {
                            // Bare scalar (boolean, integer, float, datetime): advance to delimiter.
                            let start = self.at;
                            while let Some(b) = self.peek() {
                                if matches!(b, b',' | b']' | b'}' | b'#' | b'\r' | b'\n') {
                                    break;
                                }
                                self.at += 1;
                            }
                            let Some(slice) = self.text.get(start..self.at) else {
                                return Err(self.err(start));
                            };
                            if slice.trim().is_empty() {
                                return Err(self.err(start));
                            }
                            state = ParseValState::AfterValue(Some(TomlVal::Other));
                        }
                        None => return Err(self.err(self.at)),
                    }
                }
                ParseValState::AfterValue(val) => {
                    match frames.pop() {
                        None => {
                            if let Some(v) = val {
                                if out.len() >= MAX_TOML_ENTRIES {
                                    v.drop_with(alloc);
                                    return Err(self.err(self.at));
                                }
                                out.push(alloc, TomlEntry { path: LinearGuard::dismiss(root_path), value: v });
                            }
                            return Ok(());
                        }
                        Some(TomlFrame::Array { mut strings, mut all_strings }) => {
                            match val {
                                Some(TomlVal::Str(s)) => {
                                    if strings.len() <= MAX_PROVIDER_ARGS {
                                        strings.push(alloc, s);
                                    } else {
                                        s.drop_with(alloc);
                                    }
                                }
                                Some(other) => {
                                    other.drop_with(alloc);
                                    all_strings = false;
                                }
                                None => {
                                    all_strings = false;
                                }
                            }
                            self.skip_ws_and_comments();
                            let close_array = match self.peek() {
                                Some(b',') => {
                                    self.at += 1;
                                    self.skip_ws_and_comments();
                                    if self.peek() == Some(b']') {
                                        self.at += 1;
                                        true
                                    } else {
                                        false
                                    }
                                }
                                Some(b']') => {
                                    self.at += 1;
                                    true
                                }
                                _ => {
                                    strings.free_elements_with(alloc);
                                    return Err(self.err(self.at));
                                }
                            };
                            if close_array {
                                let finished = if all_strings {
                                    TomlVal::StrArray(strings)
                                } else {
                                    strings.free_elements_with(alloc);
                                    TomlVal::Other
                                };
                                state = ParseValState::AfterValue(Some(finished));
                            } else {
                                frames.push(alloc, TomlFrame::Array { strings, all_strings });
                                state = ParseValState::WantValue;
                            }
                        }
                        Some(TomlFrame::InlineTable { prefix, emit, pending_path }) => {
                            match (val, pending_path, emit) {
                                (Some(v), Some(path), true) => {
                                    if out.len() >= MAX_TOML_ENTRIES {
                                        v.drop_with(alloc);
                                        path.free_elements_with(alloc);
                                        prefix.free_elements_with(alloc);
                                        return Err(self.err(self.at));
                                    }
                                    out.push(alloc, TomlEntry { path, value: v });
                                }
                                (v, path, _) => {
                                    if let Some(v) = v {
                                        v.drop_with(alloc);
                                    }
                                    if let Some(path) = path {
                                        path.free_elements_with(alloc);
                                    }
                                }
                            }
                            let prefix = LinearGuard::new(prefix, |p| p.free_elements_with(alloc));
                            self.skip_ws_and_comments();
                            match self.peek() {
                                Some(b',') => {
                                    self.at += 1;
                                    self.skip_ws_and_comments();
                                    if self.peek() == Some(b'}') {
                                        self.at += 1;
                                        state = ParseValState::AfterValue(None);
                                    } else {
                                        let key_parts = LinearGuard::new(self.parse_dotted_key(alloc)?, |k| {
                                            k.free_elements_with(alloc);
                                        });
                                        self.skip_hws();
                                        if self.peek() != Some(b'=') {
                                            return Err(self.err(self.at));
                                        }
                                        self.at += 1;
                                        let full_path = clone_path_in(prefix.as_slice(), key_parts.as_slice(), alloc);
                                        frames.push(
                                            alloc,
                                            TomlFrame::InlineTable {
                                                prefix: LinearGuard::dismiss(prefix),
                                                emit,
                                                pending_path: Some(full_path),
                                            },
                                        );
                                        state = ParseValState::WantValue;
                                    }
                                }
                                Some(b'}') => {
                                    self.at += 1;
                                    state = ParseValState::AfterValue(None);
                                }
                                _ => return Err(self.err(self.at)),
                            }
                        }
                    }
                }
            }
        }
    }
}

fn parse_cargo_toml<'id>(
    file: &'static str,
    text: &str,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<UnmanagedVec<'id, TomlEntry<'id>>, AuthError> {
    if text.len() > MAX_CREDENTIALS_BYTES {
        return Err(AuthError::InvalidConfig { file, field: "file", why: "exceeds maximum credentials file size (1 MiB)" });
    }
    let mut cur = TomlCursor::new(file, text);
    let free_path = |s: UnmanagedVec<'id, UnmanagedString<'id>>| s.free_elements_with(alloc);
    let mut section: LinearGuard<UnmanagedVec<'id, UnmanagedString<'id>>, _> =
        LinearGuard::new(UnmanagedVec::new(), free_path);
    let mut entries: LinearGuard<UnmanagedVec<'id, TomlEntry<'id>>, _> =
        LinearGuard::new(UnmanagedVec::new(), |e| e.free_elements_with(alloc));

    loop {
        cur.skip_ws_and_comments();
        let Some(b) = cur.peek() else { break };
        if b == b'[' {
            let is_array_table = cur.starts_with(b"[[");
            cur.at += if is_array_table { 2 } else { 1 };
            let header = LinearGuard::new(cur.parse_dotted_key(alloc)?, |h| h.free_elements_with(alloc));
            cur.skip_hws();
            if is_array_table {
                if !cur.starts_with(b"]]") {
                    return Err(cur.err(cur.at));
                }
                cur.at += 2;
            } else {
                if cur.peek() != Some(b']') {
                    return Err(cur.err(cur.at));
                }
                cur.at += 1;
            }
            cur.skip_line_tail()?;
            LinearGuard::dismiss(section).free_elements_with(alloc);
            section = LinearGuard::new(LinearGuard::dismiss(header), free_path);
            continue;
        }
        let key_parts = LinearGuard::new(cur.parse_dotted_key(alloc)?, |k| k.free_elements_with(alloc));
        cur.skip_hws();
        if cur.peek() != Some(b'=') {
            return Err(cur.err(cur.at));
        }
        cur.at += 1;
        let full_path = clone_path_in(section.as_slice(), key_parts.as_slice(), alloc);
        cur.parse_value_entry(full_path, &mut entries, alloc)?;
        cur.skip_line_tail()?;
    }

    Ok(LinearGuard::dismiss(entries))
}

#[cfg(test)]
mod test_debug {
    use core::fmt;

    use super::*;

    impl fmt::Debug for AuthToken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("<redacted>")
        }
    }

    impl fmt::Debug for TokenRefused {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for CredentialSource {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for ResolvedCredential {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("ResolvedCredential")
                .field("registry", &self.registry.as_str())
                .field("token", &self.token)
                .field("source", &self.source)
                .finish()
        }
    }

    impl fmt::Debug for UnauthorizedInfo {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("UnauthorizedInfo")
                .field("registry", &self.registry.as_str())
                .field("source", &self.source.as_str())
                .field("token_sent", &self.token_sent)
                .finish()
        }
    }

    impl fmt::Debug for EnvReadError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for ProcessOutput<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("ProcessOutput")
                .field("exit_code", &self.exit_code)
                .field("stdout", &"<redacted>")
                .field("stderr", &self.stderr.as_str())
                .finish()
        }
    }

    impl fmt::Debug for ProcessFailure {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }

    impl fmt::Debug for ResolveOutcome {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                ResolveOutcome::Found(cred) => f.debug_tuple("Found").field(cred).finish(),
                ResolveOutcome::Missing { registry, checked_sources } => f
                    .debug_struct("Missing")
                    .field("registry", &registry.as_str())
                    .field("checked_sources", &checked_sources.as_str())
                    .finish(),
            }
        }
    }

    impl fmt::Debug for AuthError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&blaze_text::Shown(self), f)
        }
    }
}
