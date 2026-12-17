//! The wire carries only a client overlay and a commitment to the remaining
//! inputs. Only a verified resident snapshot can become a request world.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io;

use super::protocol::{self, ProtocolError};
use super::server::Refused;
use super::{DAEMONIZED_MARKER_VALUE, EnvKind, RESIDENT, hex, invalid};

// Keep secrets off the wire. Overlay only shell-local presentation, directory,
// transport and runtime controls read from the request's Env. Overlay entries
// take precedence over semantic prefixes, including BLAZE_*.
const OVERLAY: &[&str] = &[
    "PWD", "OLDPWD", "_", "COLUMNS", "LINES", "TERM", "NO_COLOR", "CLICOLOR_FORCE",
    "TERM_PROGRAM", "COLORTERM", "COLORFGBG", "DISPLAY", "WAYLAND_DISPLAY", "TF_BUILD",
    "BLAZE_DAEMON", "BLAZE_NO_DAEMON",
    "BLAZE_UI", "BLAZE_THEME", "BLAZE_NO_UPDATE_CHECK", "BLAZE_NO_TELEMETRY",
    crate::engine_start::LAUNCHER_ENV, crate::fast_run::BLAZE_INPROC_ENV,
    "BLAZE_TEST_PROCESSES", "BLAZE_TEST_TIMEOUT",
];
const ENV_ID: &str = "BLZD_ENV_DIGEST";
const GUEST_ENV_ID: &str = "BLZD_GUEST_ENV_DIGEST";

// The allowlist is fixed. Index both sides' duplicate checks by its slots,
// independent of how many entries the environment already contains.
fn overlay_slot(key: &str) -> Option<usize> {
    OVERLAY.iter().position(|&name| name == key)
}

// Compiler commands ignore unrelated shell state on both sides.
fn semantic_env(key: &str) -> bool {
    if key == "BLAZE_DAEMON_IDLE_SECS" {
        return false;
    }
    matches!(key,
        "PATH" | "HOME" | "TMPDIR" | "TMP" | "TEMP" | "USER" | "TZ" | "LANG" |
        "CC" | "CXX" | "AR" | "LD" | "RANLIB" | "CFLAGS" | "CXXFLAGS" | "CPPFLAGS" | "LDFLAGS" |
        "SDKROOT" | "DEVELOPER_DIR" | "TOOLCHAINS" | "MACOSX_DEPLOYMENT_TARGET" | "IPHONEOS_DEPLOYMENT_TARGET" |
        "NIX_CFLAGS_COMPILE" | "NIX_LDFLAGS" | "LD_LIBRARY_PATH" | "LD_PRELOAD" | "LIBRARY_PATH" |
        "CPATH" | "C_INCLUDE_PATH" | "CPLUS_INCLUDE_PATH" | "CARGO" | "RUSTC" | "RUSTDOC" |
        "RUSTFLAGS" | "RUSTDOCFLAGS" | "RUST_BACKTRACE" | "RUST_LIB_BACKTRACE" | "RUST_LOG" |
        "OUT_DIR" | "TARGET" | "HOST" | "PROFILE" | "OPT_LEVEL" | "DEBUG" |
        "CI" | "GITHUB_ACTIONS" | "GITHUB_REPOSITORY" | "GITHUB_BASE_REF" |
        "GITHUB_REF_NAME" | "GITHUB_STEP_SUMMARY" | "GITHUB_TOKEN" | "GH_TOKEN" |
        "ACTIONS_ID_TOKEN_REQUEST_URL" | "ACTIONS_ID_TOKEN_REQUEST_TOKEN" | "REQUEST_METHOD"
    ) || ["BLAZE_", "__BLAZE_", "CARGO_", "RUSTC_", "RUSTUP_", "PKG_CONFIG", "OPENSSL_", "XDG_", "SSL_", "LC_", "DYLD_"]
        .iter().any(|prefix| key.starts_with(*prefix))
        // blaze_http::proxy distinguishes spellings and checks REQUEST_METHOD
        // for CGI. Fold case for selection only, hash the original key.
        || ["HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY"]
            .iter().any(|name| key.eq_ignore_ascii_case(name))
}

// Only the overlay and one trailer count against the protocol's entry cap.
// The encoder checks their combined frame size with cwd, argv and framing.
const _: () = assert!(OVERLAY.len() + 1 <= protocol::MAX_ENV_ENTRIES);

type Pairs = Vec<(String, String)>;

pub(super) struct CompilerEnv(Pairs);
pub(super) struct CompleteGuestEnv(Pairs);

pub(super) enum RequestEnv {
    Compiler(CompilerEnv),
    Guest(CompleteGuestEnv),
}

struct Snapshot {
    fixed: BTreeMap<String, String>,
    overlay: Pairs,
    trailer: (String, String),
    fixed_bytes: usize,
}

fn snapshot(kind: EnvKind, entries: impl IntoIterator<Item = (OsString, OsString)>) -> io::Result<Snapshot> {
    let mut overlay = Vec::new();
    let mut seen = [false; OVERLAY.len()];
    let mut fixed = BTreeMap::new();
    let mut left = protocol::MAX_FRAME_BYTES;
    let mut fixed_bytes = 0;
    for (key, value) in entries {
        if key == RESIDENT {
            continue;
        }
        let key = key.into_string().map_err(|_| io::Error::other("non-UTF8 environment key"))?;
        let slot = overlay_slot(&key);
        if kind == EnvKind::Compiler && slot.is_none() && !semantic_env(&key) {
            continue;
        }
        left = left.checked_sub(key.len()).and_then(|n| n.checked_sub(value.len()))
            .ok_or_else(|| invalid(ProtocolError::OversizedFrame))?;
        let value = value.into_string().map_err(|_| io::Error::other("non-UTF8 environment value"))?;
        if key.contains('\0') || value.contains('\0') {
            return Err(io::Error::other("NUL in environment"));
        }
        if let Some(slot) = slot {
            if seen[slot] {
                return Err(io::Error::other("duplicate environment key"));
            }
            if key.len() > protocol::MAX_STR_LEN || value.len() > protocol::MAX_STR_LEN {
                return Err(invalid(ProtocolError::StringTooLong));
            }
            seen[slot] = true;
            overlay.push((key, value));
        } else {
            fixed_bytes += key.len() + value.len();
            if fixed.insert(key, value).is_some() {
                return Err(io::Error::other("duplicate environment key"));
            }
        }
    }

    let (id, domain) = match kind {
        EnvKind::Compiler => (ENV_ID, "blazed semantic environment v2"),
        EnvKind::Guest => (GUEST_ENV_ID, "blazed guest environment v1"),
    };
    let mut hash = blaze_blake3::Hasher::new_derive_key(domain);
    for (key, value) in &fixed {
        hash.update(key.as_bytes()).update(&[0]).update(value.as_bytes()).update(&[0]);
    }
    let trailer = (id.into(), hex(&hash.finalize()));
    Ok(Snapshot { fixed, overlay, trailer, fixed_bytes })
}

pub(super) fn wire(kind: EnvKind, entries: impl IntoIterator<Item = (OsString, OsString)>) -> io::Result<Pairs> {
    let Snapshot { mut overlay, trailer, .. } = snapshot(kind, entries)?;
    overlay.push(trailer);
    Ok(overlay)
}

impl RequestEnv {
    pub(super) fn verify(
        kind: EnvKind,
        entries: impl IntoIterator<Item = (OsString, OsString)>,
        subset: &[(String, String)],
    ) -> Result<Self, Refused> {
        let (digest, overlay) = subset.split_last().ok_or(Refused)?;
        let local = snapshot(kind, entries).map_err(|_| Refused)?;
        if digest != &local.trailer || overlay.len() > OVERLAY.len() {
            return Err(Refused);
        }

        // Never inherit a resident overlay, even when the client omitted a key.
        let mut left = protocol::MAX_FRAME_BYTES - local.fixed_bytes;
        let mut seen = [false; OVERLAY.len()];
        for (key, value) in overlay {
            let slot = overlay_slot(key).ok_or(Refused)?;
            if seen[slot] || value.contains('\0') || value.len() > protocol::MAX_STR_LEN {
                return Err(Refused);
            }
            seen[slot] = true;
            left = left.checked_sub(key.len()).and_then(|n| n.checked_sub(value.len())).ok_or(Refused)?;
        }
        let mut vars: Pairs = local.fixed.into_iter().collect();
        vars.extend_from_slice(overlay);
        vars.push((RESIDENT.into(), DAEMONIZED_MARKER_VALUE.into()));
        Ok(match kind {
            EnvKind::Compiler => Self::Compiler(CompilerEnv(vars)),
            EnvKind::Guest => Self::Guest(CompleteGuestEnv(vars)),
        })
    }

    pub(super) fn into_vars(self) -> bstd::env::Vars {
        let vars = match self {
            Self::Compiler(CompilerEnv(vars)) | Self::Guest(CompleteGuestEnv(vars)) => vars,
        };
        bstd::env::Vars::given(vars)
    }
}
