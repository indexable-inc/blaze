//! Typed capability grant specification (`--grants` JSON and `--grant` shorthands) and
//! deterministic encoder for the `__BLAZE_GRANTS` wire format.
//!
//! This module is the CLI's single home for parsing, validating, merging, and encoding
//! capability grant policies:
//!
//! - [`classify_grants_input`]: classifies a `--grants` argument into inline JSON (`{...}`),
//!   a JSON policy file (`@path.json`), or stdin (`@-`), refusing any other shape by name.
//! - [`parse_grants_json`]: strict, zero-dependency, allocation-bounded RFC 8259 JSON parser
//!   that decodes directly into a typed [`GrantSpec`] and rejects unknown fields, duplicate
//!   keys, wrong value types, trailing tokens, and wire-injection payloads.
//! - [`GrantSpec::parse_shorthand`]: parses concise `--grant` CLI flags (`all`, `fs=ro:<path>`,
//!   `fs=rw:<path>`, `fs-read=<path>`, `fs-write=<path>`, `net=<host>[:<port>]`, `env=<KEY>`,
//!   `env=<PREFIX>*`, `env-write`, `proc=<prog>`, `time`, `time=<u64>`) directly into a spec.
//! - [`GrantSpec::merge`]: combines multiple specs additively (`--grants` plus repeated
//!   `--grant` flags) so adding a grant never revokes a broader one.
//! - [`GrantSpec::encode_wire`]: validates every entry and emits the exact `1:<tokens>` wire
//!   header shared verbatim with `library/std` via [`wire`].
//! - [`load_grants_spec_with`] / [`load_grants_spec`]: sans-IO loader over caller-supplied
//!   readers plus a bounded OS-edge helper for `@path` and `@-`.

#![forbid(unsafe_code)]

use core::fmt::{self, Write as _};

use blaze_own::fixed::FixedString;
use blaze_own::{AString, AVec, Alloc, String as OwnString, Vec as OwnVec};

/// Shared capability-grants wire grammar included verbatim from `library/std` so encoder
/// (`blaze-cli`) and startup decoder (`library/std`) can never disagree.
#[expect(
    dead_code,
    reason = "shared with library/std via #[path]; std-only decode helpers and VAR_EQ live here"
)]
#[path = "../../../library/std/src/sys/provider/grants_wire.rs"]
pub mod wire;

pub use wire::{GrantToken, VAR, VERSION_PREFIX};

/// Maximum byte size of a JSON grants specification read from a file or stdin (1 MiB).
pub const MAX_SPEC_BYTES: usize = 1024 * 1024;
/// Maximum byte length of a single JSON string value or key (64 KiB).
pub const MAX_STRING_BYTES: usize = 64 * 1024;
/// Maximum number of elements in a single grant array (`fs.ro`, `fs.rw`, `net`, `env`, `proc`).
pub const MAX_ARRAY_ITEMS: usize = 4096;
/// Maximum JSON container nesting depth tolerated when skipping an unexpected value for
/// type-error reporting.
pub const MAX_JSON_DEPTH: usize = 16;

/// Clock grant policy inside a [`GrantSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeGrant {
    /// Live host wall and monotonic clocks (`time` / `"time": true`).
    Live,
    /// Fixed deterministic wall clock at Unix epoch seconds (`time=<u64>` / `"time": <u64>`).
    Fixed(u64),
}

/// Unified `--grants` argument classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrantsInput<'a> {
    /// Trimmed input starting with `'{'`: inline JSON object.
    InlineJson(&'a str),
    /// Input starting with `'@'` followed by a non-empty path: JSON policy file on disk.
    FilePath(&'a str),
    /// Input equal to `"@-"`: read JSON policy from standard input.
    Stdin,
}

/// Typed capability grant specification backed by an explicit [`Alloc`].
///
/// A freshly created [`GrantSpec::new_in`] represents deny-all (`"1:"`).
#[derive(Debug, PartialEq, Eq)]
pub struct GrantSpec<'a> {
    /// Unrestricted host capability grant (`"all": true` / `--grant all`).
    pub all: bool,
    /// Policy flag permitting `unsafe` code (`"allow_unsafe": true`).
    pub allow_unsafe: bool,
    /// Explicit package allowlist entries (`pkg` or `pkg@version`) permitted to run `unsafe`
    /// build scripts or proc-macros (`--allow-unsafe-script` / `"allow_unsafe_scripts": [...]`).
    pub allow_unsafe_scripts: AVec<'a, AString<'a>>,
    /// Read any filesystem path (`"fs": "ro"` / `--grant fs=ro` / `--grant fs-read`).
    pub fs_all_ro: bool,
    /// Read and write any filesystem path (`"fs": true` / `"fs": "rw"` / `--grant fs` / `--grant fs=rw`).
    pub fs_all_rw: bool,
    /// Write any filesystem path (`--grant fs-write`).
    pub fs_all_wo: bool,
    /// Read-only filesystem path roots (`"fs": { "ro": [...] }` / `--grant fs=ro:<path>` / `--grant fs-read=<path>`).
    pub fs_ro: AVec<'a, AString<'a>>,
    /// Read-write filesystem path roots (`"fs": { "rw": [...] }` / `--grant fs=rw:<path>` / `--grant fs=<path>`).
    pub fs_rw: AVec<'a, AString<'a>>,
    /// Write-only filesystem path roots (`--grant fs-write=<path>`).
    pub fs_wo: AVec<'a, AString<'a>>,
    /// Unrestricted network access (`"net": true` / `--grant net`).
    pub net_all: bool,
    /// Allowed network targets (`host`, `host:port`, `[ipv6]:port`, or IPv6 literal).
    pub net: AVec<'a, AString<'a>>,
    /// Unrestricted environment variable reads (`"env": true` / `--grant env`).
    pub env_all: bool,
    /// Allowed environment variable keys (`KEY`) or prefix patterns (`PREFIX*`).
    pub env: AVec<'a, AString<'a>>,
    /// Permission to mutate environment variables (`"env_write": true` / `--grant env-write`).
    pub env_write: bool,
    /// Unrestricted subprocess execution (`"proc": true` / `--grant proc`).
    pub proc_all: bool,
    /// Allowed subprocess program names or paths.
    pub proc: AVec<'a, AString<'a>>,
    /// Clock capability (`None` = denied, `Live` = host clock, `Fixed(secs)` = fixed epoch seconds).
    pub time: Option<TimeGrant>,
}

/// Typed failure returned while classifying, loading, parsing, validating, or encoding a grant spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GrantSpecError {
    /// `--grants` argument did not match `{...}`, `@path.json`, or `@-`.
    BadGrantsInput { got: FixedString<64> },
    /// Malformed RFC 8259 JSON at 0-based byte `offset` (1-based `line` and `column`).
    JsonSyntax {
        offset: usize,
        line: usize,
        column: usize,
        detail: &'static str,
    },
    /// Unknown key inside the top-level grants object or a nested object (such as `"fs"`).
    UnknownField {
        container: &'static str,
        field: FixedString<64>,
    },
    /// Duplicate key within the same JSON object.
    DuplicateField {
        container: &'static str,
        field: &'static str,
    },
    /// A JSON field received a valid JSON value of the wrong type.
    WrongType {
        field: &'static str,
        expected: &'static str,
        found: &'static str,
    },
    /// A grant value failed semantic validation or wire-safety checks (empty, comma, control byte, etc.).
    InvalidValue {
        field: &'static str,
        reason: &'static str,
        got: FixedString<64>,
    },
    /// Unknown `--grant` shorthand token.
    UnknownShorthand { got: FixedString<64> },
    /// Input exceeded a static bound (`MAX_SPEC_BYTES`, `MAX_STRING_BYTES`, `MAX_ARRAY_ITEMS`, `MAX_JSON_DEPTH`).
    LimitExceeded { what: &'static str, limit: usize },
    /// Reading a `@path` file or `@-` stdin failed or produced non-UTF-8 bytes.
    Io {
        source: FixedString<48>,
        detail: FixedString<64>,
    },
    /// The caller's allocator refused an allocation.
    Alloc,
}

impl fmt::Display for GrantSpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GrantSpecError::BadGrantsInput { got } => write!(
                f,
                "invalid `--grants` input {got:?}: pass inline JSON `{{...}}`, a file `@path.json`, or `@-` for stdin"
            ),
            GrantSpecError::JsonSyntax {
                offset,
                line,
                column,
                detail,
            } => write!(
                f,
                "invalid grants JSON at line {line}, column {column} (byte {offset}): {detail}"
            ),
            GrantSpecError::UnknownField { container, field } => {
                write!(f, "unknown grants field {field:?} in `{container}`")
            }
            GrantSpecError::DuplicateField { container, field } => {
                write!(f, "duplicate grants field {field:?} in `{container}`")
            }
            GrantSpecError::WrongType {
                field,
                expected,
                found,
            } => write!(
                f,
                "wrong type for grants field `{field}`: expected {expected}, found {found}"
            ),
            GrantSpecError::InvalidValue { field, reason, got } => write!(
                f,
                "invalid value for grants field `{field}` ({got:?}): {reason}"
            ),
            GrantSpecError::UnknownShorthand { got } => write!(
                f,
                "unknown `--grant` shorthand {got:?}: expected one of `all`, `fs`, `fs=ro[:<path>]`, `fs=rw[:<path>]`, `fs=<path>`, `fs-read[=<path>]`, `fs-write[=<path>]`, `net[=<host>[:<port>]]`, `env[=<KEY|PREFIX*>]`, `env-write`, `proc[=<prog>]`, `time[=<u64>]`"
            ),
            GrantSpecError::LimitExceeded { what, limit } => {
                write!(f, "grants specification exceeded {what} limit ({limit})")
            }
            GrantSpecError::Io { source, detail } => {
                write!(f, "failed to read grants specification from {source:?}: {detail}")
            }
            GrantSpecError::Alloc => {
                f.write_str("allocator refused memory while processing grants specification")
            }
        }
    }
}

impl core::error::Error for GrantSpecError {}

/// Failure returned by the sans-IO loader [`load_grants_spec_with`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoadGrantsError<E> {
    /// Classification, JSON syntax, schema, or validation error.
    Spec(GrantSpecError),
    /// The caller-provided file or stdin reader failed.
    Read(E),
}

impl<E: fmt::Display> fmt::Display for LoadGrantsError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadGrantsError::Spec(err) => fmt::Display::fmt(err, f),
            LoadGrantsError::Read(err) => write!(f, "failed to read grants specification: {err}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for LoadGrantsError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            LoadGrantsError::Spec(err) => Some(err),
            LoadGrantsError::Read(err) => Some(err),
        }
    }
}

impl<E> From<GrantSpecError> for LoadGrantsError<E> {
    fn from(err: GrantSpecError) -> Self {
        LoadGrantsError::Spec(err)
    }
}

/// Classifies a `--grants` CLI argument into inline JSON, a `@path` file reference, or `@-` stdin.
///
/// - Trimmed input starting with `'{'` -> [`GrantsInput::InlineJson`]
/// - Trimmed input equal to `"@-"` -> [`GrantsInput::Stdin`]
/// - Trimmed input starting with `'@'` with a non-empty path -> [`GrantsInput::FilePath`]
/// - Anything else -> [`GrantSpecError::BadGrantsInput`]
pub fn classify_grants_input(raw: &str) -> Result<GrantsInput<'_>, GrantSpecError> {
    let trimmed = raw.trim();
    if trimmed.starts_with('{') {
        return Ok(GrantsInput::InlineJson(trimmed));
    }
    if trimmed == "@-" {
        return Ok(GrantsInput::Stdin);
    }
    if let Some(path) = trimmed.strip_prefix('@')
        && !path.is_empty()
    {
        return Ok(GrantsInput::FilePath(path));
    }
    Err(GrantSpecError::BadGrantsInput {
        got: trunc_fixed(raw),
    })
}

/// Parses a strict RFC 8259 JSON grants specification into a typed [`GrantSpec`] allocated in `alloc`.
pub fn parse_grants_json<'a>(json: &str, alloc: Alloc<'a>) -> Result<GrantSpec<'a>, GrantSpecError> {
    if json.len() > MAX_SPEC_BYTES {
        return Err(GrantSpecError::LimitExceeded {
            what: "grants specification size",
            limit: MAX_SPEC_BYTES,
        });
    }
    let mut parser = JsonParser::new(json, alloc);
    parser.skip_ws();
    let spec = match parser.peek() {
        Some(b'{') => parser.parse_root_object()?,
        Some(_) => {
            let found = parser.skip_value(0)?;
            return Err(GrantSpecError::WrongType {
                field: "<root>",
                expected: "object",
                found,
            });
        }
        None => return Err(parser.syntax("unexpected end of input: expected JSON object")),
    };
    parser.skip_ws();
    if !parser.is_eof() {
        return Err(parser.syntax("unexpected trailing characters after JSON object"));
    }
    Ok(spec)
}

/// Sans-IO loader: classifies `raw`, obtains JSON text through `read_file` or `read_stdin`
/// when needed, and parses it into a [`GrantSpec`] in `alloc`.
pub fn load_grants_spec_with<'a, FFile, FStdin, E>(
    raw: &str,
    alloc: Alloc<'a>,
    read_file: FFile,
    read_stdin: FStdin,
) -> Result<GrantSpec<'a>, LoadGrantsError<E>>
where
    FFile: FnOnce(&str, Alloc<'a>) -> Result<AString<'a>, E>,
    FStdin: FnOnce(Alloc<'a>) -> Result<AString<'a>, E>,
{
    match classify_grants_input(raw)? {
        GrantsInput::InlineJson(json) => Ok(parse_grants_json(json, alloc)?),
        GrantsInput::FilePath(path) => {
            let text = read_file(path, alloc).map_err(LoadGrantsError::Read)?;
            Ok(parse_grants_json(text.as_str(), alloc)?)
        }
        GrantsInput::Stdin => {
            let text = read_stdin(alloc).map_err(LoadGrantsError::Read)?;
            Ok(parse_grants_json(text.as_str(), alloc)?)
        }
    }
}

/// Thin OS-edge helper: loads a `--grants` argument from inline JSON, `@path.json`, or `@-` stdin
/// using `alloc` with a strict [`MAX_SPEC_BYTES`] cap.
pub fn load_grants_spec<'a>(raw: &str, alloc: Alloc<'a>) -> Result<GrantSpec<'a>, GrantSpecError> {
    match classify_grants_input(raw)? {
        GrantsInput::InlineJson(json) => parse_grants_json(json, alloc),
        GrantsInput::FilePath(path) => {
            let mut file = std::fs::File::open(path).map_err(|err| io_error(path, &err))?;
            let text = read_bounded(&mut file, path, alloc)?;
            parse_grants_json(text.as_str(), alloc)
        }
        GrantsInput::Stdin => {
            let stdin = std::io::stdin();
            let mut locked = stdin.lock();
            let text = read_bounded(&mut locked, "<stdin>", alloc)?;
            parse_grants_json(text.as_str(), alloc)
        }
    }
}

impl<'a> GrantSpec<'a> {
    /// Creates an empty (deny-all) grant specification in `alloc`.
    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        GrantSpec {
            all: false,
            allow_unsafe: false,
            allow_unsafe_scripts: AVec::new_in(alloc),
            fs_all_ro: false,
            fs_all_rw: false,
            fs_all_wo: false,
            fs_ro: AVec::new_in(alloc),
            fs_rw: AVec::new_in(alloc),
            fs_wo: AVec::new_in(alloc),
            net_all: false,
            net: AVec::new_in(alloc),
            env_all: false,
            env: AVec::new_in(alloc),
            env_write: false,
            proc_all: false,
            proc: AVec::new_in(alloc),
            time: None,
        }
    }

    /// Returns the allocator handle backing this specification's collections.
    #[inline]
    pub const fn allocator(&self) -> Alloc<'a> {
        *self.fs_ro.allocator()
    }

    /// Parses one `--grant <shorthand>` value and merges it additively into `self`.
    ///
    /// Supported shorthands:
    /// - `all`
    /// - `fs`, `fs=rw`, `fs=ro`, `fs=ro:<path>`, `fs=rw:<path>`, `fs=<path>`
    /// - `fs-read`, `fs-read=<path>`, `fs-write`, `fs-write=<path>`
    /// - `net`, `net=<host>[:<port>]`, `net=[<ipv6>]:<port>`
    /// - `env`, `env=<KEY>`, `env=<PREFIX>*`, `env-write`
    /// - `proc`, `proc=<prog>`
    /// - `time`, `time=<u64>`
    pub fn parse_shorthand(&mut self, raw: &str) -> Result<(), GrantSpecError> {
        if raw.is_empty() {
            return Err(GrantSpecError::UnknownShorthand {
                got: FixedString::new(),
            });
        }
        let alloc = self.allocator();
        match raw.split_once('=') {
            None => match raw {
                "all" => self.all = true,
                "fs" => self.fs_all_rw = true,
                "fs-read" => self.fs_all_ro = true,
                "fs-write" => self.fs_all_wo = true,
                "net" => self.net_all = true,
                "env" => self.env_all = true,
                "env-write" => self.env_write = true,
                "proc" => self.proc_all = true,
                "time" => self.time = Some(TimeGrant::Live),
                _ => {
                    return Err(GrantSpecError::UnknownShorthand {
                        got: trunc_fixed(raw),
                    });
                }
            },
            Some((kind, arg)) => match kind {
                "all" => {
                    return Err(GrantSpecError::InvalidValue {
                        field: "all",
                        reason: "`all` takes no value",
                        got: trunc_fixed(raw),
                    });
                }
                "env-write" => {
                    return Err(GrantSpecError::InvalidValue {
                        field: "env-write",
                        reason: "`env-write` takes no value",
                        got: trunc_fixed(raw),
                    });
                }
                "fs" => {
                    if arg == "rw" {
                        self.fs_all_rw = true;
                    } else if arg == "ro" {
                        self.fs_all_ro = true;
                    } else if let Some(path) = arg.strip_prefix("ro:") {
                        validate_fs_path("fs.ro", path)?;
                        push_unique(&mut self.fs_ro, path, alloc)?;
                    } else {
                        let path = arg.strip_prefix("rw:").unwrap_or(arg);
                        validate_fs_path("fs.rw", path)?;
                        push_unique(&mut self.fs_rw, path, alloc)?;
                    }
                }
                "fs-read" => {
                    validate_fs_path("fs.ro", arg)?;
                    push_unique(&mut self.fs_ro, arg, alloc)?;
                }
                "fs-write" => {
                    validate_fs_path("fs.wo", arg)?;
                    push_unique(&mut self.fs_wo, arg, alloc)?;
                }
                "net" => {
                    let _ = parse_net_target_strict(arg)?;
                    push_unique(&mut self.net, arg, alloc)?;
                }
                "env" => {
                    validate_env_pattern(arg)?;
                    push_unique(&mut self.env, arg, alloc)?;
                }
                "proc" => {
                    validate_proc_target(arg)?;
                    push_unique(&mut self.proc, arg, alloc)?;
                }
                "time" => {
                    let secs = parse_time_u64(arg)?;
                    merge_time(&mut self.time, Some(TimeGrant::Fixed(secs)));
                }
                _ => {
                    return Err(GrantSpecError::UnknownShorthand {
                        got: trunc_fixed(raw),
                    });
                }
            },
        }
        Ok(())
    }

    /// Validates and adds one `--allow-unsafe-script=<pkg[@version]>` entry into `self`
    /// (deduplicating repeated entries while preserving order).
    pub fn allow_unsafe_script(&mut self, raw: &str) -> Result<(), GrantSpecError> {
        let _ = parse_unsafe_script_entry(raw)?;
        let alloc = self.allocator();
        push_unique(&mut self.allow_unsafe_scripts, raw, alloc)
    }

    /// Additively merges `other` into `self` (deduplicating repeated entries while preserving order).
    ///
    /// Clock merge is monotone: [`TimeGrant::Live`] dominates [`TimeGrant::Fixed`]; two fixed
    /// timestamps take `other`'s timestamp.
    ///
    /// Panics only if `self`'s allocator refuses memory (see [`GrantSpec::try_merge`] for the
    /// fallible form).
    pub fn merge(&mut self, other: &GrantSpec<'_>) {
        self.all |= other.all;
        self.allow_unsafe |= other.allow_unsafe;
        self.fs_all_ro |= other.fs_all_ro;
        self.fs_all_rw |= other.fs_all_rw;
        self.fs_all_wo |= other.fs_all_wo;
        self.net_all |= other.net_all;
        self.env_all |= other.env_all;
        self.env_write |= other.env_write;
        self.proc_all |= other.proc_all;
        merge_time(&mut self.time, other.time);

        let alloc = self.allocator();
        extend_unique_infallible(&mut self.allow_unsafe_scripts, &other.allow_unsafe_scripts, alloc);
        extend_unique_infallible(&mut self.fs_ro, &other.fs_ro, alloc);
        extend_unique_infallible(&mut self.fs_rw, &other.fs_rw, alloc);
        extend_unique_infallible(&mut self.fs_wo, &other.fs_wo, alloc);
        extend_unique_infallible(&mut self.net, &other.net, alloc);
        extend_unique_infallible(&mut self.env, &other.env, alloc);
        extend_unique_infallible(&mut self.proc, &other.proc, alloc);
    }

    /// Fallible form of [`GrantSpec::merge`] that returns [`GrantSpecError::Alloc`] instead of
    /// panicking if the allocator refuses memory, or [`GrantSpecError::LimitExceeded`] if a list
    /// exceeds [`MAX_ARRAY_ITEMS`].
    pub fn try_merge(&mut self, other: &GrantSpec<'_>) -> Result<(), GrantSpecError> {
        let alloc = self.allocator();
        extend_unique(&mut self.allow_unsafe_scripts, &other.allow_unsafe_scripts, alloc)?;
        extend_unique(&mut self.fs_ro, &other.fs_ro, alloc)?;
        extend_unique(&mut self.fs_rw, &other.fs_rw, alloc)?;
        extend_unique(&mut self.fs_wo, &other.fs_wo, alloc)?;
        extend_unique(&mut self.net, &other.net, alloc)?;
        extend_unique(&mut self.env, &other.env, alloc)?;
        extend_unique(&mut self.proc, &other.proc, alloc)?;

        self.all |= other.all;
        self.allow_unsafe |= other.allow_unsafe;
        self.fs_all_ro |= other.fs_all_ro;
        self.fs_all_rw |= other.fs_all_rw;
        self.fs_all_wo |= other.fs_all_wo;
        self.net_all |= other.net_all;
        self.env_all |= other.env_all;
        self.env_write |= other.env_write;
        self.proc_all |= other.proc_all;
        merge_time(&mut self.time, other.time);
        Ok(())
    }

    /// Validates all entries and encodes `self` into the exact `1:<tokens>` wire string
    /// defined by [`wire`] (`library/std/src/sys/provider/grants_wire.rs`).
    ///
    /// - Deny-all encodes as `"1:"`.
    /// - `self.all == true` encodes as `"1:all"`.
    /// - Otherwise emits validated tokens in deterministic order:
    ///   `fs` (`fs` / `fs-read` / `fs-write` / `fs-read=<p>` / `fs=<p>` / `fs-write=<p>`),
    ///   `net` (`net` / `net=<host>[:<port>]`),
    ///   `env` (`env` / `env=<KEY|PREFIX*>` / `env-write`),
    ///   `proc` (`proc` / `proc=<prog>`),
    ///   `time` (`time` / `time=<secs>`).
    pub fn encode_wire<'b>(&self, alloc: Alloc<'b>) -> Result<AString<'b>, GrantSpecError> {
        // Validate every entry up front — even when a broader flag like `all` or `fs_all_rw`
        // subsumes it — so direct struct mutations can never smuggle wire-injection bytes.
        for path in &self.fs_ro {
            validate_fs_path("fs.ro", path.as_str())?;
        }
        for path in &self.fs_rw {
            validate_fs_path("fs.rw", path.as_str())?;
        }
        for path in &self.fs_wo {
            validate_fs_path("fs.wo", path.as_str())?;
        }
        for target in &self.net {
            let _ = parse_net_target_strict(target.as_str())?;
        }
        for entry in &self.env {
            validate_env_pattern(entry.as_str())?;
        }
        for prog in &self.proc {
            validate_proc_target(prog.as_str())?;
        }
        for entry in &self.allow_unsafe_scripts {
            let _ = parse_unsafe_script_entry(entry.as_str())?;
        }
        let encoded_time = match self.time {
            None => None,
            Some(TimeGrant::Live) => Some(GrantToken::TimeAll),
            Some(TimeGrant::Fixed(secs)) => {
                let Ok(secs_i64) = i64::try_from(secs) else {
                    return Err(GrantSpecError::InvalidValue {
                        field: "time",
                        reason: "epoch seconds out of range (must be <= i64::MAX)",
                        got: format_trunc(format_args!("{secs}")),
                    });
                };
                Some(GrantToken::TimeFixed(secs_i64))
            }
        };

        if self.all {
            return OwnString::try_from_str_in("1:all", alloc).map_err(|_| GrantSpecError::Alloc);
        }

        let mut tokens: AVec<'b, GrantToken<'_>> = AVec::new_in(alloc);

        // Filesystem tokens
        if self.fs_all_rw {
            tokens
                .try_push(GrantToken::FsAll)
                .map_err(|_| GrantSpecError::Alloc)?;
        } else {
            if self.fs_all_ro {
                tokens
                    .try_push(GrantToken::FsReadAll)
                    .map_err(|_| GrantSpecError::Alloc)?;
            } else {
                for path in &self.fs_ro {
                    tokens
                        .try_push(GrantToken::FsRead(path.as_str()))
                        .map_err(|_| GrantSpecError::Alloc)?;
                }
            }
            for path in &self.fs_rw {
                tokens
                    .try_push(GrantToken::Fs(path.as_str()))
                    .map_err(|_| GrantSpecError::Alloc)?;
            }
            if self.fs_all_wo {
                tokens
                    .try_push(GrantToken::FsWriteAll)
                    .map_err(|_| GrantSpecError::Alloc)?;
            } else {
                for path in &self.fs_wo {
                    tokens
                        .try_push(GrantToken::FsWrite(path.as_str()))
                        .map_err(|_| GrantSpecError::Alloc)?;
                }
            }
        }

        // Network tokens
        if self.net_all {
            tokens
                .try_push(GrantToken::NetAll)
                .map_err(|_| GrantSpecError::Alloc)?;
        } else {
            for target in &self.net {
                let (host, port) = parse_net_target_strict(target.as_str())?;
                tokens
                    .try_push(GrantToken::NetHost { host, port })
                    .map_err(|_| GrantSpecError::Alloc)?;
            }
        }

        // Environment tokens
        if self.env_all {
            tokens
                .try_push(GrantToken::EnvAll)
                .map_err(|_| GrantSpecError::Alloc)?;
        } else {
            for entry in &self.env {
                let token = match entry.as_str().strip_suffix('*') {
                    Some(prefix) => GrantToken::EnvPrefix(prefix),
                    None => GrantToken::EnvKey(entry.as_str()),
                };
                tokens
                    .try_push(token)
                    .map_err(|_| GrantSpecError::Alloc)?;
            }
        }
        if self.env_write {
            tokens
                .try_push(GrantToken::EnvWrite)
                .map_err(|_| GrantSpecError::Alloc)?;
        }

        // Subprocess tokens
        if self.proc_all {
            tokens
                .try_push(GrantToken::ProcAll)
                .map_err(|_| GrantSpecError::Alloc)?;
        } else {
            for prog in &self.proc {
                tokens
                    .try_push(GrantToken::Proc(prog.as_str()))
                    .map_err(|_| GrantSpecError::Alloc)?;
            }
        }

        // Time token
        if let Some(token) = encoded_time {
            tokens
                .try_push(token)
                .map_err(|_| GrantSpecError::Alloc)?;
        }

        let mut out = OwnString::new_in(alloc);
        let mut writer = TryStringWriter {
            out: &mut out,
            oom: false,
        };
        if wire::encode_header(&mut writer, tokens.iter().copied()).is_err() || writer.oom {
            return Err(GrantSpecError::Alloc);
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Wire-safety & per-field validation
// ---------------------------------------------------------------------------

fn validate_wire_value(field: &'static str, value: &str) -> Result<(), GrantSpecError> {
    if value.is_empty() {
        return Err(GrantSpecError::InvalidValue {
            field,
            reason: "must not be empty",
            got: FixedString::new(),
        });
    }
    if value.contains(',') {
        return Err(GrantSpecError::InvalidValue {
            field,
            reason: "must not contain `,` (wire token separator)",
            got: trunc_fixed(value),
        });
    }
    if value.as_bytes().contains(&0) {
        return Err(GrantSpecError::InvalidValue {
            field,
            reason: "must not contain NUL byte",
            got: trunc_fixed(value),
        });
    }
    if value.bytes().any(|b| b == b'\n' || b == b'\r') {
        return Err(GrantSpecError::InvalidValue {
            field,
            reason: "must not contain newline or carriage return",
            got: trunc_fixed(value),
        });
    }
    if value.chars().any(char::is_control) {
        return Err(GrantSpecError::InvalidValue {
            field,
            reason: "must not contain control characters",
            got: trunc_fixed(value),
        });
    }
    Ok(())
}

fn validate_fs_path(field: &'static str, path: &str) -> Result<(), GrantSpecError> {
    validate_wire_value(field, path)
}

fn validate_proc_target(prog: &str) -> Result<(), GrantSpecError> {
    validate_wire_value("proc", prog)
}

/// Parses and validates a single `--allow-unsafe-script` / `"allow_unsafe_scripts"` entry of the
/// form `<pkg>` or `<pkg>@<version>`, returning `(package, Option<version>)`.
pub fn parse_unsafe_script_entry(raw: &str) -> Result<(&str, Option<&str>), GrantSpecError> {
    validate_wire_value("allow_unsafe_scripts", raw)?;
    if raw.bytes().any(|b| b.is_ascii_whitespace()) {
        return Err(GrantSpecError::InvalidValue {
            field: "allow_unsafe_scripts",
            reason: "package allowlist entry must not contain whitespace",
            got: trunc_fixed(raw),
        });
    }
    let (pkg, version) = match raw.split_once('@') {
        Some((pkg, ver)) => (pkg, Some(ver)),
        None => (raw, None),
    };
    if blaze_manifest::names::package_name(pkg).is_err() {
        return Err(GrantSpecError::InvalidValue {
            field: "allow_unsafe_scripts",
            reason: "invalid Cargo package name before optional `@version`",
            got: trunc_fixed(raw),
        });
    }
    if let Some(ver) = version {
        if ver.is_empty()
            || ver.contains('@')
            || !ver.as_bytes().first().is_some_and(u8::is_ascii_digit)
            || !ver
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'+'))
        {
            return Err(GrantSpecError::InvalidValue {
                field: "allow_unsafe_scripts",
                reason: "invalid package version after `@` (expected `pkg@version`)",
                got: trunc_fixed(raw),
            });
        }
    }
    Ok((pkg, version))
}

fn validate_env_pattern(entry: &str) -> Result<(), GrantSpecError> {
    validate_wire_value("env", entry)?;
    if entry.bytes().any(|b| b.is_ascii_whitespace()) {
        return Err(GrantSpecError::InvalidValue {
            field: "env",
            reason: "environment variable name must not contain whitespace",
            got: trunc_fixed(entry),
        });
    }
    if entry.contains('=') {
        return Err(GrantSpecError::InvalidValue {
            field: "env",
            reason: "environment variable name must not contain `=`",
            got: trunc_fixed(entry),
        });
    }
    let stem = match entry.strip_suffix('*') {
        Some("") => {
            return Err(GrantSpecError::InvalidValue {
                field: "env",
                reason: "wildcard prefix must not be empty (use `\"env\": true` or `--grant env` for all variables)",
                got: trunc_fixed(entry),
            });
        }
        Some(prefix) => prefix,
        None => entry,
    };
    if stem.contains('*') {
        return Err(GrantSpecError::InvalidValue {
            field: "env",
            reason: "`*` wildcard is only permitted as a single trailing suffix",
            got: trunc_fixed(entry),
        });
    }
    Ok(())
}

fn parse_net_target_strict(target: &str) -> Result<(&str, Option<u16>), GrantSpecError> {
    validate_wire_value("net", target)?;
    if target.bytes().any(|b| b.is_ascii_whitespace()) {
        return Err(GrantSpecError::InvalidValue {
            field: "net",
            reason: "network target must not contain whitespace",
            got: trunc_fixed(target),
        });
    }

    if let Some(after_open) = target.strip_prefix('[') {
        let Some((host, rest)) = after_open.split_once(']') else {
            return Err(GrantSpecError::InvalidValue {
                field: "net",
                reason: "unterminated `[ipv6]` bracket",
                got: trunc_fixed(target),
            });
        };
        if !is_valid_ipv6_literal(host) {
            return Err(GrantSpecError::InvalidValue {
                field: "net",
                reason: "invalid IPv6 literal inside brackets",
                got: trunc_fixed(target),
            });
        }
        if rest.is_empty() {
            return Ok((host, None));
        }
        let Some(port_s) = rest.strip_prefix(':') else {
            return Err(GrantSpecError::InvalidValue {
                field: "net",
                reason: "expected `:port` after closing `]`",
                got: trunc_fixed(target),
            });
        };
        let port = parse_port_u16(port_s, target)?;
        return Ok((host, Some(port)));
    }

    if target.contains('[') || target.contains(']') {
        return Err(GrantSpecError::InvalidValue {
            field: "net",
            reason: "unexpected bracket in network target",
            got: trunc_fixed(target),
        });
    }

    match target.find(':') {
        None => {
            if !is_valid_host(target) {
                return Err(GrantSpecError::InvalidValue {
                    field: "net",
                    reason: "expected `host`, `host:port`, or `[ipv6]:port`",
                    got: trunc_fixed(target),
                });
            }
            Ok((target, None))
        }
        Some(first) => {
            if target.rfind(':') == Some(first) {
                let host = &target[..first];
                let port_s = &target[first + 1..];
                if !is_valid_host(host) {
                    return Err(GrantSpecError::InvalidValue {
                        field: "net",
                        reason: "invalid host before `:port`",
                        got: trunc_fixed(target),
                    });
                }
                let port = parse_port_u16(port_s, target)?;
                Ok((host, Some(port)))
            } else {
                // Multiple colons without brackets: bare IPv6 literal with no port.
                if !is_valid_ipv6_literal(target) {
                    return Err(GrantSpecError::InvalidValue {
                        field: "net",
                        reason: "invalid IPv6 literal",
                        got: trunc_fixed(target),
                    });
                }
                Ok((target, None))
            }
        }
    }
}

fn is_valid_host(host: &str) -> bool {
    !host.is_empty()
        && host.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_' | b'*')
        })
        && host.bytes().any(|b| b.is_ascii_alphanumeric())
}

fn is_valid_ipv6_literal(host: &str) -> bool {
    !host.is_empty()
        && host.contains(':')
        && host
            .bytes()
            .all(|b| b.is_ascii_hexdigit() || b == b':' || b == b'.')
}

fn parse_port_u16(port_s: &str, full: &str) -> Result<u16, GrantSpecError> {
    if port_s.is_empty() {
        return Err(GrantSpecError::InvalidValue {
            field: "net",
            reason: "port must not be empty",
            got: trunc_fixed(full),
        });
    }
    let mut acc: u16 = 0;
    for b in port_s.bytes() {
        if !b.is_ascii_digit() {
            return Err(GrantSpecError::InvalidValue {
                field: "net",
                reason: "port must be a decimal integer in 0..=65535",
                got: trunc_fixed(full),
            });
        }
        let Some(next) = acc.checked_mul(10).and_then(|v| v.checked_add((b - b'0') as u16)) else {
            return Err(GrantSpecError::InvalidValue {
                field: "net",
                reason: "port out of range (must be 0..=65535)",
                got: trunc_fixed(full),
            });
        };
        acc = next;
    }
    Ok(acc)
}

fn parse_time_u64(raw: &str) -> Result<u64, GrantSpecError> {
    if raw.is_empty() {
        return Err(GrantSpecError::InvalidValue {
            field: "time",
            reason: "epoch seconds must not be empty",
            got: FixedString::new(),
        });
    }
    let mut acc: u64 = 0;
    for b in raw.bytes() {
        if !b.is_ascii_digit() {
            return Err(GrantSpecError::InvalidValue {
                field: "time",
                reason: "must be a non-negative integer epoch timestamp",
                got: trunc_fixed(raw),
            });
        }
        let Some(next) = acc.checked_mul(10).and_then(|v| v.checked_add((b - b'0') as u64)) else {
            return Err(GrantSpecError::InvalidValue {
                field: "time",
                reason: "epoch seconds out of range (must be <= i64::MAX)",
                got: trunc_fixed(raw),
            });
        };
        acc = next;
    }
    if acc > i64::MAX as u64 {
        return Err(GrantSpecError::InvalidValue {
            field: "time",
            reason: "epoch seconds out of range (must be <= i64::MAX)",
            got: trunc_fixed(raw),
        });
    }
    Ok(acc)
}

fn merge_time(dst: &mut Option<TimeGrant>, src: Option<TimeGrant>) {
    match (*dst, src) {
        (_, None) | (Some(TimeGrant::Live), Some(_)) => {}
        (_, Some(next)) => *dst = Some(next),
    }
}

fn push_unique<'a>(
    list: &mut AVec<'a, AString<'a>>,
    value: &str,
    alloc: Alloc<'a>,
) -> Result<(), GrantSpecError> {
    if list.iter().any(|existing| existing.as_str() == value) {
        return Ok(());
    }
    if list.len() >= MAX_ARRAY_ITEMS {
        return Err(GrantSpecError::LimitExceeded {
            what: "grant array items",
            limit: MAX_ARRAY_ITEMS,
        });
    }
    let owned = OwnString::try_from_str_in(value, alloc).map_err(|_| GrantSpecError::Alloc)?;
    list.try_push(owned).map_err(|_| GrantSpecError::Alloc)
}

fn extend_unique<'a>(
    dst: &mut AVec<'a, AString<'a>>,
    src: &AVec<'_, AString<'_>>,
    alloc: Alloc<'a>,
) -> Result<(), GrantSpecError> {
    for item in src {
        push_unique(dst, item.as_str(), alloc)?;
    }
    Ok(())
}

fn extend_unique_infallible<'a>(
    dst: &mut AVec<'a, AString<'a>>,
    src: &AVec<'_, AString<'_>>,
    alloc: Alloc<'a>,
) {
    for item in src {
        if !dst.iter().any(|existing| existing.as_str() == item.as_str()) {
            dst.push(OwnString::from_str_in(item.as_str(), alloc));
        }
    }
}

// ---------------------------------------------------------------------------
// Strict RFC 8259 JSON parser (zero external deps, allocation-bounded)
// ---------------------------------------------------------------------------

struct JsonParser<'src, 'a> {
    src: &'src str,
    bytes: &'src [u8],
    pos: usize,
    alloc: Alloc<'a>,
}

impl<'src, 'a> JsonParser<'src, 'a> {
    fn new(src: &'src str, alloc: Alloc<'a>) -> Self {
        JsonParser {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            alloc,
        }
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn rest(&self) -> &'src str {
        &self.src[self.pos..]
    }

    /// RFC 8259 §2 whitespace: space, tab, LF, CR only.
    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn syntax(&self, detail: &'static str) -> GrantSpecError {
        let (line, column) = line_col(self.src, self.pos);
        GrantSpecError::JsonSyntax {
            offset: self.pos,
            line,
            column,
            detail,
        }
    }

    fn syntax_at(&self, offset: usize, detail: &'static str) -> GrantSpecError {
        let (line, column) = line_col(self.src, offset);
        GrantSpecError::JsonSyntax {
            offset,
            line,
            column,
            detail,
        }
    }

    fn expect_byte(&mut self, expected: u8, detail: &'static str) -> Result<(), GrantSpecError> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(self.syntax(detail))
        }
    }

    fn parse_root_object(&mut self) -> Result<GrantSpec<'a>, GrantSpecError> {
        self.expect_byte(b'{', "expected `{`")?;
        let mut spec = GrantSpec::new_in(self.alloc);
        let mut seen_mask: u16 = 0;

        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(spec);
        }

        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':', "expected `:` after object key")?;
            self.skip_ws();

            match key.as_str() {
                "all" => {
                    mark_seen(&mut seen_mask, 1 << 0, "grants", "all")?;
                    spec.all = self.parse_bool_for("all")?;
                }
                "allow_unsafe" => {
                    mark_seen(&mut seen_mask, 1 << 1, "grants", "allow_unsafe")?;
                    spec.allow_unsafe = self.parse_bool_for("allow_unsafe")?;
                }
                "allow_unsafe_scripts" => {
                    mark_seen(&mut seen_mask, 1 << 8, "grants", "allow_unsafe_scripts")?;
                    self.parse_string_array(
                        "allow_unsafe_scripts",
                        &mut spec.allow_unsafe_scripts,
                        |s| parse_unsafe_script_entry(s).map(|_| ()),
                    )?;
                }
                "fs" => {
                    mark_seen(&mut seen_mask, 1 << 2, "grants", "fs")?;
                    self.parse_fs_field(&mut spec)?;
                }
                "net" => {
                    mark_seen(&mut seen_mask, 1 << 3, "grants", "net")?;
                    self.parse_bool_or_string_list(
                        "net",
                        &mut spec.net_all,
                        &mut spec.net,
                        |s| parse_net_target_strict(s).map(|_| ()),
                    )?;
                }
                "env" => {
                    mark_seen(&mut seen_mask, 1 << 4, "grants", "env")?;
                    self.parse_bool_or_string_list(
                        "env",
                        &mut spec.env_all,
                        &mut spec.env,
                        validate_env_pattern,
                    )?;
                }
                "env_write" => {
                    mark_seen(&mut seen_mask, 1 << 5, "grants", "env_write")?;
                    spec.env_write = self.parse_bool_for("env_write")?;
                }
                "proc" => {
                    mark_seen(&mut seen_mask, 1 << 6, "grants", "proc")?;
                    self.parse_bool_or_string_list(
                        "proc",
                        &mut spec.proc_all,
                        &mut spec.proc,
                        validate_proc_target,
                    )?;
                }
                "time" => {
                    mark_seen(&mut seen_mask, 1 << 7, "grants", "time")?;
                    spec.time = self.parse_time_field()?;
                }
                other => {
                    return Err(GrantSpecError::UnknownField {
                        container: "grants",
                        field: trunc_fixed(other),
                    });
                }
            }

            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(spec);
                }
                _ => {
                    return Err(self.syntax("expected `,` or `}` in grants object"));
                }
            }
        }
    }

    fn parse_fs_field(&mut self, spec: &mut GrantSpec<'a>) -> Result<(), GrantSpecError> {
        match self.peek() {
            Some(b't' | b'f') => {
                if self.parse_bool()? {
                    spec.fs_all_rw = true;
                }
                Ok(())
            }
            Some(b'"') => {
                let s = self.parse_string()?;
                match s.as_str() {
                    "ro" => {
                        spec.fs_all_ro = true;
                        Ok(())
                    }
                    "rw" => {
                        spec.fs_all_rw = true;
                        Ok(())
                    }
                    other => Err(GrantSpecError::InvalidValue {
                        field: "fs",
                        reason: "string value for `fs` must be `\"ro\"` or `\"rw\"`",
                        got: trunc_fixed(other),
                    }),
                }
            }
            Some(b'{') => self.parse_fs_object(spec),
            Some(_) => {
                let found = self.skip_value(1)?;
                Err(GrantSpecError::WrongType {
                    field: "fs",
                    expected: "boolean, \"ro\", \"rw\", or object `{ ro, rw }`",
                    found,
                })
            }
            None => Err(self.syntax("unexpected end of input while reading `fs`")),
        }
    }

    fn parse_fs_object(&mut self, spec: &mut GrantSpec<'a>) -> Result<(), GrantSpecError> {
        self.expect_byte(b'{', "expected `{` for `fs` object")?;
        let mut seen_mask: u16 = 0;

        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(());
        }

        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':', "expected `:` after `fs` key")?;
            self.skip_ws();

            match key.as_str() {
                "ro" => {
                    mark_seen(&mut seen_mask, 1 << 0, "fs", "ro")?;
                    self.parse_string_array("fs.ro", &mut spec.fs_ro, |s| {
                        validate_fs_path("fs.ro", s)
                    })?;
                }
                "rw" => {
                    mark_seen(&mut seen_mask, 1 << 1, "fs", "rw")?;
                    self.parse_string_array("fs.rw", &mut spec.fs_rw, |s| {
                        validate_fs_path("fs.rw", s)
                    })?;
                }
                other => {
                    return Err(GrantSpecError::UnknownField {
                        container: "fs",
                        field: trunc_fixed(other),
                    });
                }
            }

            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(self.syntax("expected `,` or `}` in `fs` object")),
            }
        }
    }

    fn parse_bool_or_string_list<F>(
        &mut self,
        field: &'static str,
        all_flag: &mut bool,
        list: &mut AVec<'a, AString<'a>>,
        validate: F,
    ) -> Result<(), GrantSpecError>
    where
        F: Fn(&str) -> Result<(), GrantSpecError>,
    {
        match self.peek() {
            Some(b't' | b'f') => {
                *all_flag = self.parse_bool()?;
                Ok(())
            }
            Some(b'[') => self.parse_string_array(field, list, validate),
            Some(_) => {
                let found = self.skip_value(1)?;
                Err(GrantSpecError::WrongType {
                    field,
                    expected: "boolean or array of strings",
                    found,
                })
            }
            None => Err(self.syntax("unexpected end of input while reading field value")),
        }
    }

    fn parse_string_array<F>(
        &mut self,
        field: &'static str,
        list: &mut AVec<'a, AString<'a>>,
        validate: F,
    ) -> Result<(), GrantSpecError>
    where
        F: Fn(&str) -> Result<(), GrantSpecError>,
    {
        if self.peek() != Some(b'[') {
            if self.is_eof() {
                return Err(self.syntax("unexpected end of input: expected JSON array"));
            }
            let found = self.skip_value(1)?;
            return Err(GrantSpecError::WrongType {
                field,
                expected: "array of strings",
                found,
            });
        }
        self.pos += 1;
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(());
        }

        let mut count: usize = 0;
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                if self.is_eof() {
                    return Err(self.syntax("unexpected end of input inside JSON array"));
                }
                let found = self.skip_value(2)?;
                return Err(GrantSpecError::WrongType {
                    field,
                    expected: "string",
                    found,
                });
            }
            count += 1;
            if count > MAX_ARRAY_ITEMS {
                return Err(GrantSpecError::LimitExceeded {
                    what: "grant array items",
                    limit: MAX_ARRAY_ITEMS,
                });
            }
            let item = self.parse_string()?;
            validate(item.as_str())?;
            push_unique(list, item.as_str(), self.alloc)?;

            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(self.syntax("expected `,` or `]` in JSON array")),
            }
        }
    }

    fn parse_time_field(&mut self) -> Result<Option<TimeGrant>, GrantSpecError> {
        match self.peek() {
            Some(b't' | b'f') => {
                if self.parse_bool()? {
                    Ok(Some(TimeGrant::Live))
                } else {
                    Ok(None)
                }
            }
            Some(b'-' | b'0'..=b'9') => {
                let (slice, is_negative, has_frac_or_exp) = self.scan_number()?;
                if is_negative {
                    return Err(GrantSpecError::InvalidValue {
                        field: "time",
                        reason: "must be a non-negative integer epoch timestamp",
                        got: trunc_fixed(slice),
                    });
                }
                if has_frac_or_exp {
                    return Err(GrantSpecError::WrongType {
                        field: "time",
                        expected: "boolean or non-negative integer",
                        found: "number",
                    });
                }
                let secs = parse_time_u64(slice)?;
                Ok(Some(TimeGrant::Fixed(secs)))
            }
            Some(_) => {
                let found = self.skip_value(1)?;
                Err(GrantSpecError::WrongType {
                    field: "time",
                    expected: "boolean or non-negative integer",
                    found,
                })
            }
            None => Err(self.syntax("unexpected end of input while reading `time`")),
        }
    }

    fn parse_bool_for(&mut self, field: &'static str) -> Result<bool, GrantSpecError> {
        match self.peek() {
            Some(b't' | b'f') => self.parse_bool(),
            Some(_) => {
                let found = self.skip_value(1)?;
                Err(GrantSpecError::WrongType {
                    field,
                    expected: "boolean",
                    found,
                })
            }
            None => Err(self.syntax("unexpected end of input while reading boolean field")),
        }
    }

    fn parse_bool(&mut self) -> Result<bool, GrantSpecError> {
        if self.rest().starts_with("true") {
            self.pos += 4;
            Ok(true)
        } else if self.rest().starts_with("false") {
            self.pos += 5;
            Ok(false)
        } else {
            Err(self.syntax("invalid boolean literal"))
        }
    }

    fn parse_null(&mut self) -> Result<(), GrantSpecError> {
        if self.rest().starts_with("null") {
            self.pos += 4;
            Ok(())
        } else {
            Err(self.syntax("invalid `null` literal"))
        }
    }

    fn parse_string(&mut self) -> Result<AString<'a>, GrantSpecError> {
        self.expect_byte(b'"', "expected `\"` to start JSON string")?;
        let mut out = OwnString::new_in(self.alloc);
        let mut chunk_start = self.pos;

        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    let tail = &self.src[chunk_start..self.pos];
                    if out.len().saturating_add(tail.len()) > MAX_STRING_BYTES {
                        return Err(GrantSpecError::LimitExceeded {
                            what: "JSON string length",
                            limit: MAX_STRING_BYTES,
                        });
                    }
                    out.try_push_str(tail).map_err(|_| GrantSpecError::Alloc)?;
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    let prefix = &self.src[chunk_start..self.pos];
                    if out.len().saturating_add(prefix.len()) > MAX_STRING_BYTES {
                        return Err(GrantSpecError::LimitExceeded {
                            what: "JSON string length",
                            limit: MAX_STRING_BYTES,
                        });
                    }
                    out.try_push_str(prefix).map_err(|_| GrantSpecError::Alloc)?;
                    self.pos += 1;
                    let ch = self.parse_escape()?;
                    if out.len().saturating_add(ch.len_utf8()) > MAX_STRING_BYTES {
                        return Err(GrantSpecError::LimitExceeded {
                            what: "JSON string length",
                            limit: MAX_STRING_BYTES,
                        });
                    }
                    out.try_push(ch).map_err(|_| GrantSpecError::Alloc)?;
                    chunk_start = self.pos;
                }
                0x00..=0x1f => {
                    return Err(self.syntax("unescaped control character in JSON string"));
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err(self.syntax("unterminated JSON string"))
    }

    fn parse_escape(&mut self) -> Result<char, GrantSpecError> {
        let Some(esc) = self.peek() else {
            return Err(self.syntax("unexpected end of input after `\\` in JSON string"));
        };
        self.pos += 1;
        match esc {
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'/' => Ok('/'),
            b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'u' => {
                let first_offset = self.pos;
                let hi = self.parse_hex4()?;
                if (0xD800..=0xDBFF).contains(&hi) {
                    if !self.rest().starts_with("\\u") {
                        return Err(self.syntax_at(
                            first_offset,
                            "unpaired UTF-16 high surrogate in JSON string",
                        ));
                    }
                    self.pos += 2;
                    let lo_offset = self.pos;
                    let lo = self.parse_hex4()?;
                    if !(0xDC00..=0xDFFF).contains(&lo) {
                        return Err(self.syntax_at(
                            lo_offset,
                            "invalid UTF-16 low surrogate in JSON string",
                        ));
                    }
                    let code = 0x10000 + (((u32::from(hi) - 0xD800) << 10) | (u32::from(lo) - 0xDC00));
                    char::from_u32(code).ok_or_else(|| {
                        self.syntax_at(first_offset, "invalid Unicode scalar value")
                    })
                } else if (0xDC00..=0xDFFF).contains(&hi) {
                    Err(self.syntax_at(
                        first_offset,
                        "unpaired UTF-16 low surrogate in JSON string",
                    ))
                } else {
                    char::from_u32(u32::from(hi)).ok_or_else(|| {
                        self.syntax_at(first_offset, "invalid Unicode scalar value")
                    })
                }
            }
            _ => Err(self.syntax_at(self.pos - 1, "invalid escape sequence in JSON string")),
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, GrantSpecError> {
        let mut value: u16 = 0;
        for _ in 0..4 {
            let Some(b) = self.peek() else {
                return Err(self.syntax("truncated `\\uXXXX` escape in JSON string"));
            };
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return Err(self.syntax("non-hex digit in `\\uXXXX` escape")),
            };
            value = (value << 4) | digit;
            self.pos += 1;
        }
        Ok(value)
    }

    fn skip_string(&mut self) -> Result<(), GrantSpecError> {
        self.expect_byte(b'"', "expected `\"` to start JSON string")?;
        let start = self.pos;
        while let Some(b) = self.peek() {
            if self.pos - start > MAX_STRING_BYTES {
                return Err(GrantSpecError::LimitExceeded {
                    what: "JSON string length",
                    limit: MAX_STRING_BYTES,
                });
            }
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(());
                }
                b'\\' => {
                    self.pos += 1;
                    let _ = self.parse_escape()?;
                }
                0x00..=0x1f => {
                    return Err(self.syntax("unescaped control character in JSON string"));
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err(self.syntax("unterminated JSON string"))
    }

    /// Scans a strict RFC 8259 number and returns `(raw_slice, is_negative, has_frac_or_exp)`.
    fn scan_number(&mut self) -> Result<(&'src str, bool, bool), GrantSpecError> {
        let start = self.pos;
        let is_negative = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };

        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(self.syntax("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.syntax("expected digit in JSON number")),
        }

        let mut has_frac_or_exp = false;
        if self.peek() == Some(b'.') {
            has_frac_or_exp = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.syntax("expected digit after decimal point in JSON number"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }

        if matches!(self.peek(), Some(b'e' | b'E')) {
            has_frac_or_exp = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(self.syntax("expected digit in JSON number exponent"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }

        Ok((&self.src[start..self.pos], is_negative, has_frac_or_exp))
    }

    /// Validates an arbitrary JSON value without allocating and returns its JSON type name
    /// so type mismatches never mask JSON syntax errors.
    fn skip_value(&mut self, depth: usize) -> Result<&'static str, GrantSpecError> {
        if depth >= MAX_JSON_DEPTH {
            return Err(GrantSpecError::LimitExceeded {
                what: "JSON nesting depth",
                limit: MAX_JSON_DEPTH,
            });
        }
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                self.skip_string()?;
                Ok("string")
            }
            Some(b't' | b'f') => {
                let _ = self.parse_bool()?;
                Ok("boolean")
            }
            Some(b'n') => {
                self.parse_null()?;
                Ok("null")
            }
            Some(b'-' | b'0'..=b'9') => {
                let _ = self.scan_number()?;
                Ok("number")
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok("array");
                }
                let mut count: usize = 0;
                loop {
                    count += 1;
                    if count > MAX_ARRAY_ITEMS {
                        return Err(GrantSpecError::LimitExceeded {
                            what: "grant array items",
                            limit: MAX_ARRAY_ITEMS,
                        });
                    }
                    let _ = self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok("array");
                        }
                        _ => return Err(self.syntax("expected `,` or `]` in JSON array")),
                    }
                }
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok("object");
                }
                loop {
                    self.skip_ws();
                    self.skip_string()?;
                    self.skip_ws();
                    self.expect_byte(b':', "expected `:` after object key")?;
                    let _ = self.skip_value(depth + 1)?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok("object");
                        }
                        _ => return Err(self.syntax("expected `,` or `}` in JSON object")),
                    }
                }
            }
            Some(_) => Err(self.syntax("unexpected token where JSON value was expected")),
            None => Err(self.syntax("unexpected end of input where JSON value was expected")),
        }
    }
}

fn mark_seen(
    mask: &mut u16,
    bit: u16,
    container: &'static str,
    field: &'static str,
) -> Result<(), GrantSpecError> {
    if (*mask & bit) != 0 {
        return Err(GrantSpecError::DuplicateField { container, field });
    }
    *mask |= bit;
    Ok(())
}

fn line_col(src: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(src.len());
    let mut line: usize = 1;
    let mut column: usize = 1;
    for &b in &src.as_bytes()[..clamped] {
        if b == b'\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    (line, column)
}

// ---------------------------------------------------------------------------
// Bounded helpers (zero std::String / std::Vec allocation)
// ---------------------------------------------------------------------------

struct TryStringWriter<'w, 'a> {
    out: &'w mut AString<'a>,
    oom: bool,
}

impl fmt::Write for TryStringWriter<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.out.try_push_str(s).is_err() {
            self.oom = true;
            return Err(fmt::Error);
        }
        Ok(())
    }

    fn write_char(&mut self, c: char) -> fmt::Result {
        if self.out.try_push(c).is_err() {
            self.oom = true;
            return Err(fmt::Error);
        }
        Ok(())
    }
}

struct TruncWriter<'w, const N: usize>(&'w mut FixedString<N>);

impl<const N: usize> fmt::Write for TruncWriter<'_, N> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for ch in s.chars() {
            if self.0.try_push(ch).is_err() {
                break;
            }
        }
        Ok(())
    }
}

fn trunc_fixed<const N: usize>(s: &str) -> FixedString<N> {
    let mut out = FixedString::<N>::new();
    for ch in s.chars() {
        if out.try_push(ch).is_err() {
            break;
        }
    }
    out
}

fn format_trunc<const N: usize>(args: fmt::Arguments<'_>) -> FixedString<N> {
    let mut out = FixedString::<N>::new();
    let mut writer = TruncWriter(&mut out);
    let _result: fmt::Result = writer.write_fmt(args);
    out
}

fn io_error(source: &str, err: &std::io::Error) -> GrantSpecError {
    GrantSpecError::Io {
        source: trunc_fixed(source),
        detail: format_trunc(format_args!("{err}")),
    }
}

fn read_bounded<'a>(
    reader: &mut impl std::io::Read,
    source: &str,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, GrantSpecError> {
    let mut buf: OwnVec<u8, Alloc<'a>> = OwnVec::new_in(alloc);
    let mut chunk = [0u8; 4096];
    loop {
        let n = reader.read(&mut chunk).map_err(|err| io_error(source, &err))?;
        if n == 0 {
            break;
        }
        if buf.len().saturating_add(n) > MAX_SPEC_BYTES {
            return Err(GrantSpecError::LimitExceeded {
                what: "grants specification size",
                limit: MAX_SPEC_BYTES,
            });
        }
        buf.try_extend_from_slice(&chunk[..n])
            .map_err(|_| GrantSpecError::Alloc)?;
    }
    OwnString::from_utf8(buf).map_err(|_| GrantSpecError::Io {
        source: trunc_fixed(source),
        detail: trunc_fixed("grants specification is not valid UTF-8"),
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::{AString, Alloc, String as OwnString};

    use super::{
        GrantSpec, GrantSpecError, GrantToken, GrantsInput, LoadGrantsError, TimeGrant,
        classify_grants_input, load_grants_spec_with, parse_grants_json, parse_unsafe_script_entry,
        wire,
    };

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn str_slices<'a>(items: &'a [AString<'_>]) -> std::vec::Vec<&'a str> {
        items.iter().map(OwnString::as_str).collect()
    }

    #[test]
    fn parse_full_json_object_and_encode_wire_roundtrip() {
        let json = r#"{
            "all": false,
            "allow_unsafe": true,
            "fs": {
                "ro": [".", "/etc/ssl:certs"],
                "rw": ["./out", "dir/a=b\"quoted\""]
            },
            "net": ["api.github.com", "127.0.0.1:8080", "[::1]:9000"],
            "env": ["CI", "GITHUB_*"],
            "env_write": true,
            "proc": ["git", "/usr/bin/env"],
            "time": 1700000000
        }"#;

        let spec = parse_grants_json(json, alloc()).expect("full JSON spec parses");
        assert!(!spec.all);
        assert!(spec.allow_unsafe);
        assert!(!spec.fs_all_ro);
        assert!(!spec.fs_all_rw);
        assert_eq!(str_slices(&spec.fs_ro), vec![".", "/etc/ssl:certs"]);
        assert_eq!(str_slices(&spec.fs_rw), vec!["./out", "dir/a=b\"quoted\""]);
        assert_eq!(
            str_slices(&spec.net),
            vec!["api.github.com", "127.0.0.1:8080", "[::1]:9000"]
        );
        assert_eq!(str_slices(&spec.env), vec!["CI", "GITHUB_*"]);
        assert!(spec.env_write);
        assert_eq!(str_slices(&spec.proc), vec!["git", "/usr/bin/env"]);
        assert_eq!(spec.time, Some(TimeGrant::Fixed(1_700_000_000)));

        let encoded = spec.encode_wire(alloc()).expect("encodes wire");
        assert_eq!(
            encoded.as_str(),
            "1:fs-read=.,fs-read=/etc/ssl:certs,fs=./out,fs=dir/a=b\"quoted\",net=api.github.com,net=127.0.0.1:8080,net=[::1]:9000,env=CI,env=GITHUB_*,env-write,proc=git,proc=/usr/bin/env,time=1700000000"
        );

        let decoded: std::vec::Vec<GrantToken<'_>> = wire::decode_tokens(encoded.as_bytes())
            .expect("wire header decodes cleanly in grants_wire")
            .collect();
        assert_eq!(
            decoded,
            vec![
                GrantToken::FsRead("."),
                GrantToken::FsRead("/etc/ssl:certs"),
                GrantToken::Fs("./out"),
                GrantToken::Fs("dir/a=b\"quoted\""),
                GrantToken::NetHost {
                    host: "api.github.com",
                    port: None,
                },
                GrantToken::NetHost {
                    host: "127.0.0.1",
                    port: Some(8080),
                },
                GrantToken::NetHost {
                    host: "::1",
                    port: Some(9000),
                },
                GrantToken::EnvKey("CI"),
                GrantToken::EnvPrefix("GITHUB_"),
                GrantToken::EnvWrite,
                GrantToken::Proc("git"),
                GrantToken::Proc("/usr/bin/env"),
                GrantToken::TimeFixed(1_700_000_000),
            ]
        );
    }

    #[test]
    fn parse_json_boolean_and_string_variants() {
        let deny = parse_grants_json("{}", alloc()).expect("empty object");
        assert_eq!(deny.encode_wire(alloc()).expect("encode").as_str(), "1:");

        let all = parse_grants_json(r#"{"all": true}"#, alloc()).expect("all true");
        assert!(all.all);
        assert_eq!(all.encode_wire(alloc()).expect("encode").as_str(), "1:all");

        let fs_true = parse_grants_json(r#"{"fs": true, "time": true}"#, alloc()).expect("fs true");
        assert!(fs_true.fs_all_rw);
        assert_eq!(fs_true.time, Some(TimeGrant::Live));
        assert_eq!(
            fs_true.encode_wire(alloc()).expect("encode").as_str(),
            "1:fs,time"
        );

        let fs_ro = parse_grants_json(
            r#"{"fs": "ro", "net": true, "env": true, "proc": true, "time": false}"#,
            alloc(),
        )
        .expect("fs ro + unrestricted");
        assert!(fs_ro.fs_all_ro);
        assert!(fs_ro.net_all);
        assert!(fs_ro.env_all);
        assert!(fs_ro.proc_all);
        assert_eq!(fs_ro.time, None);
        assert_eq!(
            fs_ro.encode_wire(alloc()).expect("encode").as_str(),
            "1:fs-read,net,env,proc"
        );

        let fs_rw = parse_grants_json(r#"{"fs": "rw"}"#, alloc()).expect("fs rw");
        assert!(fs_rw.fs_all_rw);
        assert_eq!(fs_rw.encode_wire(alloc()).expect("encode").as_str(), "1:fs");

        let unicode = parse_grants_json(
            r#"{"fs": {"ro": ["caf\u00e9", "\uD83D\uDE80/launch"]}}"#,
            alloc(),
        )
        .expect("unicode escapes and surrogate pair");
        assert_eq!(str_slices(&unicode.fs_ro), vec!["café", "🚀/launch"]);
    }

    #[test]
    fn strict_json_refuses_unknown_keys_wrong_types_and_malformed_input() {
        // Unknown top-level key
        let err = parse_grants_json(r#"{"bogus": true}"#, alloc()).expect_err("unknown top key");
        assert!(matches!(
            err,
            GrantSpecError::UnknownField { container: "grants", ref field } if field.as_str() == "bogus"
        ));

        // Unknown nested fs key
        let err =
            parse_grants_json(r#"{"fs": {"ro": ["."], "exec": ["."]}}"#, alloc()).expect_err("unknown fs key");
        assert!(matches!(
            err,
            GrantSpecError::UnknownField { container: "fs", ref field } if field.as_str() == "exec"
        ));

        // Duplicate key
        let err = parse_grants_json(r#"{"all": true, "all": false}"#, alloc()).expect_err("dup key");
        assert!(matches!(
            err,
            GrantSpecError::DuplicateField { container: "grants", field: "all" }
        ));

        // Wrong types
        assert!(matches!(
            parse_grants_json(r#"{"all": "yes"}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "all", found: "string", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"fs": ["."]}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "fs", found: "array", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"fs": "all"}"#, alloc()),
            Err(GrantSpecError::InvalidValue { field: "fs", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"net": 42}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "net", found: "number", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"net": [123]}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "net", found: "number", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"time": "1700000000"}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "time", found: "string", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"time": 1.5}"#, alloc()),
            Err(GrantSpecError::WrongType { field: "time", found: "number", .. })
        ));
        assert!(matches!(
            parse_grants_json(r#"{"time": -1}"#, alloc()),
            Err(GrantSpecError::InvalidValue { field: "time", .. })
        ));
        assert!(matches!(
            parse_grants_json("[]", alloc()),
            Err(GrantSpecError::WrongType { field: "<root>", expected: "object", found: "array" })
        ));

        // Malformed JSON & trailing garbage
        for bad in [
            "",
            "{",
            r#"{"all": true,}"#,
            r#"{"all": true} trailing"#,
            r#"{"fs": {"ro": [".",]}}"#,
            r#"{"time": 01}"#,
            r#"{"all": tru}"#,
            r#"{"fs": {"ro": ["\uD800"]}}"#,
            "{\"fs\": {\"ro\": [\"raw\nnewline\"]}}",
        ] {
            assert!(
                matches!(parse_grants_json(bad, alloc()), Err(GrantSpecError::JsonSyntax { .. })),
                "expected JsonSyntax for {bad:?}"
            );
        }
    }

    #[test]
    fn classify_grants_input_handles_all_forms() {
        assert_eq!(
            classify_grants_input(r#"{"all": true}"#),
            Ok(GrantsInput::InlineJson(r#"{"all": true}"#))
        );
        assert_eq!(
            classify_grants_input("  { \"time\": true } \n"),
            Ok(GrantsInput::InlineJson("{ \"time\": true }"))
        );
        assert_eq!(
            classify_grants_input("@policy.json"),
            Ok(GrantsInput::FilePath("policy.json"))
        );
        assert_eq!(
            classify_grants_input("@/etc/blaze/grants.json"),
            Ok(GrantsInput::FilePath("/etc/blaze/grants.json"))
        );
        assert_eq!(classify_grants_input("@-"), Ok(GrantsInput::Stdin));

        for bad in ["", "   ", "policy.json", "@", "[1,2]", "all"] {
            assert!(
                matches!(
                    classify_grants_input(bad),
                    Err(GrantSpecError::BadGrantsInput { .. })
                ),
                "expected BadGrantsInput for {bad:?}"
            );
        }
    }

    #[test]
    fn shorthands_parse_and_encode_accurately() {
        let mut spec = GrantSpec::new_in(alloc());
        for arg in [
            "fs=ro:.",
            "fs=rw:./out",
            "fs=./extra",
            "fs-read=/usr/share",
            "fs-write=/tmp/logs",
            "net=api.github.com:443",
            "net=[::1]:8080",
            "env=GITHUB_*",
            "env=CI",
            "env-write",
            "proc=git",
            "time=1700000000",
        ] {
            spec.parse_shorthand(arg).expect(arg);
        }

        let encoded = spec.encode_wire(alloc()).expect("encode");
        assert_eq!(
            encoded.as_str(),
            "1:fs-read=.,fs-read=/usr/share,fs=./out,fs=./extra,fs-write=/tmp/logs,net=api.github.com:443,net=[::1]:8080,env=GITHUB_*,env=CI,env-write,proc=git,time=1700000000"
        );
        assert!(wire::decode_tokens(encoded.as_bytes()).is_some());

        // Unrestricted shorthands
        let mut all = GrantSpec::new_in(alloc());
        all.parse_shorthand("all").expect("all");
        assert_eq!(all.encode_wire(alloc()).expect("encode").as_str(), "1:all");

        let mut broad = GrantSpec::new_in(alloc());
        for arg in ["fs=ro", "net", "env", "proc", "time"] {
            broad.parse_shorthand(arg).expect(arg);
        }
        assert_eq!(
            broad.encode_wire(alloc()).expect("encode").as_str(),
            "1:fs-read,net,env,proc,time"
        );

        // Refusals
        for bad in [
            "",
            "unknown",
            "all=true",
            "env-write=true",
            "fs=",
            "fs=ro:",
            "fs=rw:",
            "fs-read=",
            "fs-write=",
            "net=",
            "net=:8080",
            "net=example.com:",
            "net=example.com:99999",
            "net=https://example.com",
            "env=",
            "env=*",
            "env=FOO*BAR",
            "env=FOO=BAR",
            "proc=",
            "time=",
            "time=-5",
            "time=abc",
            "time=9223372036854775808",
        ] {
            let mut s = GrantSpec::new_in(alloc());
            assert!(s.parse_shorthand(bad).is_err(), "expected error for {bad:?}");
        }
    }

    #[test]
    fn wire_injection_is_rejected_in_json_and_shorthand() {
        // Escaped comma (\u002c), raw comma, escaped NUL (\u0000), escaped newline (\n), CR (\r), TAB (\t)
        let payloads = [
            r#"{"fs": {"ro": [".,all"]}}"#,
            r#"{"fs": {"ro": [".\u002call"]}}"#,
            r#"{"fs": {"rw": ["./out\u0000evil"]}}"#,
            r#"{"fs": {"rw": ["./out\nall"]}}"#,
            r#"{"fs": {"rw": ["./out\rall"]}}"#,
            r#"{"fs": {"rw": ["./out\tall"]}}"#,
            r#"{"net": ["api.github.com,evil.com"]}"#,
            r#"{"env": ["CI,all"]}"#,
            r#"{"proc": ["git,sh"]}"#,
            r#"{"proc": ["git\u0000"]}"#,
        ];
        for json in payloads {
            assert!(
                matches!(
                    parse_grants_json(json, alloc()),
                    Err(GrantSpecError::InvalidValue { .. })
                ),
                "expected InvalidValue wire-injection refusal for {json}"
            );
        }

        for shorthand in [
            "fs=ro:.,all",
            "fs=rw:./out\nall",
            "fs=rw:./out\0",
            "net=api.github.com,evil.com",
            "env=CI,all",
            "proc=git,sh",
        ] {
            let mut s = GrantSpec::new_in(alloc());
            assert!(
                matches!(
                    s.parse_shorthand(shorthand),
                    Err(GrantSpecError::InvalidValue { .. })
                ),
                "expected InvalidValue wire-injection refusal for {shorthand:?}"
            );
        }

        // Even direct mutation of pub fields is caught by encode_wire!
        let mut forged = GrantSpec::new_in(alloc());
        forged.all = true;
        forged
            .fs_ro
            .push(OwnString::from_str_in(".,all", alloc()));
        assert!(matches!(
            forged.encode_wire(alloc()),
            Err(GrantSpecError::InvalidValue { field: "fs.ro", .. })
        ));
    }

    #[test]
    fn additive_merge_combines_grants_json_and_shorthands() {
        let mut base = parse_grants_json(
            r#"{
                "fs": { "ro": ["."], "rw": ["./out"] },
                "net": ["api.github.com"],
                "env": ["CI"],
                "time": 1700000000
            }"#,
            alloc(),
        )
        .expect("base json");

        let mut cli = GrantSpec::new_in(alloc());
        cli.parse_shorthand("fs=ro:.").expect("dup deduped");
        cli.parse_shorthand("fs=rw:./cache").expect("extra rw");
        cli.parse_shorthand("net=127.0.0.1:8080").expect("extra net");
        cli.parse_shorthand("env=GITHUB_*").expect("extra env");
        cli.parse_shorthand("env-write").expect("env-write");
        cli.parse_shorthand("proc=git").expect("proc");
        cli.parse_shorthand("time").expect("live time dominates fixed");

        base.merge(&cli);
        let wire_out = base.encode_wire(alloc()).expect("encode merged");
        assert_eq!(
            wire_out.as_str(),
            "1:fs-read=.,fs=./out,fs=./cache,net=api.github.com,net=127.0.0.1:8080,env=CI,env=GITHUB_*,env-write,proc=git,time"
        );
        assert!(wire::decode_tokens(wire_out.as_bytes()).is_some());
    }

    #[test]
    fn sans_io_loader_dispatches_inline_file_and_stdin() {
        let inline = load_grants_spec_with(
            r#"{"env": ["HOME"]}"#,
            alloc(),
            |_, _| Err::<AString<'static>, &'static str>("file should not be read"),
            |_| Err::<AString<'static>, &'static str>("stdin should not be read"),
        )
        .expect("inline load");
        assert_eq!(
            inline.encode_wire(alloc()).expect("encode").as_str(),
            "1:env=HOME"
        );

        let from_file = load_grants_spec_with(
            "@policy.json",
            alloc(),
            |path, a| {
                assert_eq!(path, "policy.json");
                Ok::<AString<'static>, &'static str>(OwnString::from_str_in(
                    r#"{"proc": ["git"]}"#,
                    a,
                ))
            },
            |_| Err("stdin should not be read"),
        )
        .expect("file load");
        assert_eq!(
            from_file.encode_wire(alloc()).expect("encode").as_str(),
            "1:proc=git"
        );

        let from_stdin = load_grants_spec_with(
            "@-",
            alloc(),
            |_, _| Err::<AString<'static>, &'static str>("file should not be read"),
            |a| Ok(OwnString::from_str_in(r#"{"time": true}"#, a)),
        )
        .expect("stdin load");
        assert_eq!(
            from_stdin.encode_wire(alloc()).expect("encode").as_str(),
            "1:time"
        );

        let err = load_grants_spec_with(
            "@missing.json",
            alloc(),
            |_, _| Err::<AString<'static>, &'static str>("ENOENT"),
            |_| Err("unused"),
        )
        .expect_err("io error");
        assert_eq!(err, LoadGrantsError::Read("ENOENT"));
    }

    #[test]
    fn allow_unsafe_scripts_parses_merges_and_validates() {
        let mut spec = parse_grants_json(
            r#"{"allow_unsafe_scripts": ["cc", "ring@0.17.8"]}"#,
            alloc(),
        )
        .expect("parse allow_unsafe_scripts");
        assert_eq!(spec.allow_unsafe_scripts.len(), 2);
        assert_eq!(spec.allow_unsafe_scripts[0].as_str(), "cc");
        assert_eq!(spec.allow_unsafe_scripts[1].as_str(), "ring@0.17.8");

        spec.allow_unsafe_script("cc").expect("dedup cc");
        spec.allow_unsafe_script("openssl-sys@0.9.104").expect("add pinned");
        assert_eq!(spec.allow_unsafe_scripts.len(), 3);
        assert_eq!(spec.allow_unsafe_scripts[2].as_str(), "openssl-sys@0.9.104");

        // Compile-time policy emits no runtime `__BLAZE_GRANTS` token.
        assert_eq!(spec.encode_wire(alloc()).expect("encode").as_str(), "1:");

        assert_eq!(parse_unsafe_script_entry("cc").expect("unpinned"), ("cc", None));
        assert_eq!(
            parse_unsafe_script_entry("ring@0.17.8-rc.1").expect("pinned"),
            ("ring", Some("0.17.8-rc.1"))
        );
        assert!(parse_unsafe_script_entry("").is_err());
        assert!(parse_unsafe_script_entry("1bad").is_err());
        assert!(parse_unsafe_script_entry("cc@").is_err());
        assert!(parse_unsafe_script_entry("cc@not-a-ver").is_err());
        assert!(parse_unsafe_script_entry("cc@1.0@2.0").is_err());
        assert!(parse_unsafe_script_entry("cc,evil").is_err());
    }
}
