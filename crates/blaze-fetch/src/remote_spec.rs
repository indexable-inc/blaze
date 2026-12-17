//! Remote `crate:<name>[@version]` crates.io binary specification parser and sans-IO resolution
//! helpers for `blaze run crate:<name>[@version]`.
//!
//! Pure sans-IO (`#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, `#![no_std]`): zero sockets,
//! zero filesystem, zero clock, zero global heap. Reuses [`crate::index`] for crates.io sparse
//! index paths, JSON-lines parsing, and `dl` URL templating, and [`crate::digest`] for constant-
//! time SHA-256 verification of downloaded `.crate` tarballs before unpacking (Rule 74).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, String};

use crate::digest::{Algo, Hashed, ct_eq_32};
use crate::index::line::{IndexLimits, IndexRefused, parse_in};
use crate::index::record::{IndexView, Status, Validator, ViewRefused};
use crate::index::request::{MAX_URL_BYTES, NameRefused, check_name, index_path_in, render_crate_url};

/// Accepted short scheme prefix for crates.io remote specifications (`crate:<name>[@version]`).
pub const CRATE_SCHEME: &str = "crate:";

/// Default crates.io sparse index base URL.
pub const CRATES_IO_SPARSE_BASE: &str = "https://index.crates.io/";

/// Default crates.io static `.crate` download template matching `https://index.crates.io/config.json`.
pub const CRATES_IO_STATIC_DL: &str = "https://static.crates.io/crates/{crate}/{crate}-{version}.crate";

/// Maximum bytes accepted for a crates.io sparse index file (32 MiB, matching `IndexLimits::REAL`).
pub const MAX_CRATE_INDEX_BYTES: u64 = 32 * 1024 * 1024;

/// Maximum bytes accepted for a crates.io `config.json` file (1 MiB).
pub const MAX_CRATE_CONFIG_BYTES: u64 = 1024 * 1024;

/// Maximum bytes accepted for a downloaded `.crate` tarball (128 MiB).
pub const MAX_CRATE_TARBALL_BYTES: u64 = 128 * 1024 * 1024;

/// Maximum allowed version string length in a `crate:<name>@<version>` spec (Rule 18).
const MAX_VERSION_BYTES: usize = 128;

/// Returns `true` when `raw` starts with `crate:`.
#[inline]
pub fn is_crate_spec(raw: &str) -> bool {
    raw.starts_with(CRATE_SCHEME)
}

/// Returns `true` when `raw` is any supported remote checkout specification (`github:`,
/// `https://github.com/`, `http://github.com/`, or `crate:`).
#[inline]
pub fn is_any_remote_spec(raw: &str) -> bool {
    crate::github::is_remote_spec(raw) || is_crate_spec(raw)
}

/// A parsed and validated `crate:<name>[@version]` specification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CrateSpec<'a> {
    pub name: &'a str,
    pub version: Option<&'a str>,
}

/// Why a `crate:<name>[@version]` specification string was refused by [`parse_crate_spec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CrateSpecError<'a> {
    /// A `#fragment` appeared in the specification.
    HashFragment(&'a str),
    /// The specification lacked a crate name after `crate:`.
    MissingName(&'a str),
    /// The crate name violated crates.io naming rules (`[A-Za-z0-9_-]`, 1..=256 bytes).
    InvalidName(&'a str, NameRefused),
    /// The `@<version>` suffix was empty or not a valid Cargo semver version.
    InvalidVersion(&'a str),
    /// Unexpected syntax (missing `crate:` prefix, path separators, query, or extra `@`).
    UnsupportedSyntax(&'a str),
}

impl fmt::Display for CrateSpecError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CrateSpecError::HashFragment(raw) => write!(
                f,
                "`{raw}`: `#` fragments are not supported in crate specs; use `--bin <name>` instead of `#`"
            ),
            CrateSpecError::MissingName(raw) => {
                write!(f, "`{raw}`: missing crate name; expected `crate:<name>` or `crate:<name>@<version>`")
            }
            CrateSpecError::InvalidName(name, _) => write!(
                f,
                "`{name}`: invalid crate name (expected 1..=256 ASCII `[A-Za-z0-9_-]` characters)"
            ),
            CrateSpecError::InvalidVersion(ver) => write!(
                f,
                "`{ver}`: invalid crate version (expected an exact semver version like `14.1.1`)"
            ),
            CrateSpecError::UnsupportedSyntax(raw) => write!(
                f,
                "`{raw}`: unsupported crate spec syntax (expected `crate:<name>` or `crate:<name>@<version>`)"
            ),
        }
    }
}

impl core::error::Error for CrateSpecError<'_> {}

/// Parses and validates `crate:<name>` or `crate:<name>@<version>`.
pub fn parse_crate_spec(raw: &str) -> Result<CrateSpec<'_>, CrateSpecError<'_>> {
    if raw.contains('#') {
        return Err(CrateSpecError::HashFragment(raw));
    }
    let Some(rest) = raw.strip_prefix(CRATE_SCHEME) else {
        return Err(CrateSpecError::UnsupportedSyntax(raw));
    };
    if rest.is_empty() {
        return Err(CrateSpecError::MissingName(raw));
    }
    if rest.contains('/') || rest.contains('?') || rest.contains('\\') {
        return Err(CrateSpecError::UnsupportedSyntax(raw));
    }
    let (name, version) = match rest.split_once('@') {
        None => (rest, None),
        Some((n, v)) => {
            if n.is_empty() {
                return Err(CrateSpecError::MissingName(raw));
            }
            if v.is_empty() || v.contains('@') {
                return Err(CrateSpecError::InvalidVersion(v));
            }
            if !is_valid_exact_semver(v) {
                return Err(CrateSpecError::InvalidVersion(v));
            }
            (n, Some(v))
        }
    };
    check_name(name).map_err(|why| CrateSpecError::InvalidName(name, why))?;
    Ok(CrateSpec { name, version })
}

/// Validates exact semver syntax (`MAJOR.MINOR.PATCH[-PRERELEASE][+BUILD]`) without allocating.
fn is_valid_exact_semver(ver: &str) -> bool {
    if ver.is_empty() || ver.len() > MAX_VERSION_BYTES {
        return false;
    }
    let (core_and_pre, build) = match ver.split_once('+') {
        Some((left, right)) => (left, Some(right)),
        None => (ver, None),
    };
    let (core, pre) = match core_and_pre.split_once('-') {
        Some((left, right)) => (left, Some(right)),
        None => (core_and_pre, None),
    };
    let mut parts = core.split('.');
    let (Some(maj), Some(min), Some(pat), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    if !is_semver_num(maj) || !is_semver_num(min) || !is_semver_num(pat) {
        return false;
    }
    pre.map_or(true, |p| is_semver_ident_list(p, true)) && build.map_or(true, |b| is_semver_ident_list(b, false))
}

fn is_semver_num(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
        return false;
    }
    bytes.iter().all(u8::is_ascii_digit)
}

fn is_semver_ident_list(s: &str, check_leading_zero_numeric: bool) -> bool {
    if s.is_empty() {
        return false;
    }
    for part in s.split('.') {
        if part.is_empty()
            || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
        {
            return false;
        }
        if check_leading_zero_numeric
            && part.len() > 1
            && part.as_bytes()[0] == b'0'
            && part.bytes().all(|b| b.is_ascii_digit())
        {
            return false;
        }
    }
    true
}

/// Builds the crates.io sparse index URL for `name` beneath `base_url`
/// (e.g. `https://index.crates.io/ri/pg/ripgrep`, `https://index.crates.io/1/a`,
/// `https://index.crates.io/2/fd`, `https://index.crates.io/3/b/bat`).
pub fn sparse_index_url_in<'a>(
    base_url: &str,
    name: &str,
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, CrateResolveError> {
    check_name(name).map_err(CrateResolveError::InvalidName)?;
    if base_url.len() > MAX_URL_BYTES {
        return Err(CrateResolveError::InvalidName(NameRefused::UrlTooLong));
    }
    let trimmed = base_url.trim_end_matches('/');
    let mut path = String::try_with_capacity_in(name.len().saturating_add(8), alloc)
        .map_err(CrateResolveError::Alloc)?;
    index_path_in(name, &mut path).map_err(CrateResolveError::InvalidName)?;
    crate::github::push_parts(&[trimmed, "/", path.as_str()], alloc).map_err(CrateResolveError::Alloc)
}

/// Builds the `.crate` download URL from a registry `dl` template (e.g. [`CRATES_IO_STATIC_DL`]).
pub fn crate_download_url_in<'a>(
    dl_template: &str,
    name: &str,
    version: &str,
    sha256: &[u8; 32],
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, CrateResolveError> {
    check_name(name).map_err(CrateResolveError::InvalidName)?;
    if !is_valid_exact_semver(version) {
        return Err(CrateResolveError::InvalidVersionRecord);
    }
    let mut url = String::new_in(alloc);
    render_crate_url(dl_template, name, version, sha256, &mut url, |out, part| {
        if out.len().saturating_add(part.len()) > MAX_URL_BYTES {
            return Err(CrateResolveError::InvalidName(NameRefused::UrlTooLong));
        }
        out.try_push_str(part).map_err(CrateResolveError::Alloc)
    })?;
    Ok(url)
}

/// Builds the deterministic cache directory leaf name `crate-<name>-<ver>-<64-hex-sha256>`
/// beneath `<home>/.blaze/remote-checkouts/`.
pub fn crate_checkout_leaf_in<'a>(
    name: &str,
    version: &str,
    sha256: &[u8; 32],
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, AllocFailure> {
    if check_name(name).is_err() || !is_valid_exact_semver(version) {
        return Err(AllocFailure::CapacityOverflow {
            what: "invalid crate checkout component", len: name.len(), additional: version.len(),
        });
    }
    let mut hex_buf = [0u8; 64];
    let hex = blaze_hex::encode_array_str::<32, 64>(sha256, &mut hex_buf);
    crate::github::push_parts(&["crate-", name, "-", version, "-", hex], alloc)
}

/// A resolved crates.io version + its pinned SHA-256 checksum from the sparse index.
#[derive(Debug)]
pub struct ResolvedCrateVersion<'a> {
    pub name: String<Alloc<'a>>,
    pub version: String<Alloc<'a>>,
    pub sha256: [u8; 32],
    pub yanked: bool,
}

/// Why resolving or verifying a `crate:<name>[@version]` failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CrateResolveError {
    InvalidName(NameRefused),
    IndexParse(IndexRefused),
    IndexView(ViewRefused),
    NoEligibleVersion,
    VersionNotFound,
    InvalidVersionRecord,
    EmptyTarball,
    ChecksumMismatch { expected: [u8; 32], actual: [u8; 32] },
    Alloc(AllocFailure),
}

impl fmt::Display for CrateResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CrateResolveError::InvalidName(why) => write!(f, "invalid crate name: {why:?}"),
            CrateResolveError::IndexParse(why) => {
                write!(f, "malformed crates.io sparse index at line {}: {:?}", why.line, why.bad)
            }
            CrateResolveError::IndexView(why) => {
                write!(f, "malformed crates.io index record: {why:?}")
            }
            CrateResolveError::NoEligibleVersion => {
                f.write_str("crate has no non-yanked eligible version in the sparse index")
            }
            CrateResolveError::VersionNotFound => {
                f.write_str("requested crate version was not found in the sparse index")
            }
            CrateResolveError::InvalidVersionRecord => {
                f.write_str("matching crate version has an invalid or unsupported index entry")
            }
            CrateResolveError::EmptyTarball => {
                f.write_str("registry returned an empty `.crate` archive")
            }
            CrateResolveError::ChecksumMismatch { expected, actual } => {
                let mut exp_buf = [0u8; 64];
                let mut act_buf = [0u8; 64];
                let exp_hex = blaze_hex::encode_array_str::<32, 64>(&expected, &mut exp_buf);
                let act_hex = blaze_hex::encode_array_str::<32, 64>(&actual, &mut act_buf);
                write!(
                    f,
                    "SECURITY REFUSAL: `.crate` tarball SHA-256 mismatch (expected {exp_hex}, got {act_hex})"
                )
            }
            CrateResolveError::Alloc(failure) => fmt::Display::fmt(&failure, f),
        }
    }
}

impl core::error::Error for CrateResolveError {}

/// Selects either the exact `requested_version` or the highest non-yanked semver release
/// (preferring stable releases over pre-releases) from a crates.io sparse index file.
pub fn select_crate_version<'a>(
    name: &str,
    requested_version: Option<&str>,
    index_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<ResolvedCrateVersion<'a>, CrateResolveError> {
    check_name(name).map_err(CrateResolveError::InvalidName)?;
    let mut lower_name = String::try_with_capacity_in(name.len(), alloc)
        .map_err(CrateResolveError::Alloc)?;
    lower_name.try_push_str(name).map_err(CrateResolveError::Alloc)?;
    lower_name.as_mut_str().make_ascii_lowercase();

    let record = parse_in(lower_name.as_str(), index_bytes, Validator::None, IndexLimits::REAL, alloc)
        .map_err(CrateResolveError::IndexParse)?;
    let view = IndexView::open(record.as_slice()).map_err(CrateResolveError::IndexView)?;

    if let Some(want) = requested_version {
        for row in view.versions() {
            if row.vers() == want {
                return match row.status() {
                    Status::Candidate | Status::Yanked => {
                        let mut out_name = String::try_with_capacity_in(row.name().len(), alloc)
                            .map_err(CrateResolveError::Alloc)?;
                        out_name.try_push_str(row.name()).map_err(CrateResolveError::Alloc)?;
                        let mut out_ver = String::try_with_capacity_in(row.vers().len(), alloc)
                            .map_err(CrateResolveError::Alloc)?;
                        out_ver.try_push_str(row.vers()).map_err(CrateResolveError::Alloc)?;
                        Ok(ResolvedCrateVersion {
                            name: out_name,
                            version: out_ver,
                            sha256: row.cksum(),
                            yanked: row.status() == Status::Yanked,
                        })
                    }
                    Status::Unsupported(_) | Status::Invalid(_) => {
                        Err(CrateResolveError::InvalidVersionRecord)
                    }
                };
            }
        }
        return Err(CrateResolveError::VersionNotFound);
    }

    // `view.versions()` is sorted lowest semver precedence first; scan highest-first, preferring
    // non-yanked stable releases (no `-prerelease` tag) over pre-releases.
    let mut best_prerelease = None;
    let mut idx = view.len();
    while idx > 0 {
        idx -= 1;
        let row = view.version(idx);
        if row.status() != Status::Candidate {
            continue;
        }
        let ver = row.vers();
        let is_prerelease = ver.split('+').next().is_some_and(|before_build| before_build.contains('-'));
        if !is_prerelease {
            let mut out_name = String::try_with_capacity_in(row.name().len(), alloc)
                .map_err(CrateResolveError::Alloc)?;
            out_name.try_push_str(row.name()).map_err(CrateResolveError::Alloc)?;
            let mut out_ver = String::try_with_capacity_in(ver.len(), alloc)
                .map_err(CrateResolveError::Alloc)?;
            out_ver.try_push_str(ver).map_err(CrateResolveError::Alloc)?;
            return Ok(ResolvedCrateVersion {
                name: out_name,
                version: out_ver,
                sha256: row.cksum(),
                yanked: false,
            });
        }
        if best_prerelease.is_none() {
            best_prerelease = Some(idx);
        }
    }

    let Some(pre_idx) = best_prerelease else {
        return Err(CrateResolveError::NoEligibleVersion);
    };
    let row = view.version(pre_idx);
    let mut out_name = String::try_with_capacity_in(row.name().len(), alloc)
        .map_err(CrateResolveError::Alloc)?;
    out_name.try_push_str(row.name()).map_err(CrateResolveError::Alloc)?;
    let mut out_ver = String::try_with_capacity_in(row.vers().len(), alloc)
        .map_err(CrateResolveError::Alloc)?;
    out_ver.try_push_str(row.vers()).map_err(CrateResolveError::Alloc)?;
    Ok(ResolvedCrateVersion {
        name: out_name,
        version: out_ver,
        sha256: row.cksum(),
        yanked: false,
    })
}

/// Rule-74 constant-time SHA-256 verification of a downloaded `.crate` archive before unpacking.
pub fn verify_crate_tarball_sha256(
    tarball_bytes: &[u8],
    expected_sha256: &[u8; 32],
) -> Result<(), CrateResolveError> {
    if tarball_bytes.is_empty() {
        return Err(CrateResolveError::EmptyTarball);
    }
    let hashed = Hashed::of(Algo::Sha256, tarball_bytes);
    let mut actual = [0u8; 32];
    if hashed.digest.bytes().len() == 32 {
        actual.copy_from_slice(hashed.digest.bytes());
    }
    if !ct_eq_32(&actual, expected_sha256) {
        return Err(CrateResolveError::ChecksumMismatch { expected: *expected_sha256, actual });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_CKSUM_A: &str =
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    const SAMPLE_CKSUM_B: &str =
        "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

    #[test]
    fn parse_crate_spec_accepts_valid_and_rejects_malformed() {
        assert!(is_crate_spec("crate:ripgrep"));
        assert!(is_any_remote_spec("crate:ripgrep@14.1.1"));
        assert!(is_any_remote_spec("github:BurntSushi/ripgrep"));
        assert!(!is_crate_spec("crate"));
        assert!(!is_any_remote_spec("crate"));
        assert!(!is_any_remote_spec("github"));

        assert_eq!(
            parse_crate_spec("crate:ripgrep"),
            Ok(CrateSpec { name: "ripgrep", version: None })
        );
        assert_eq!(
            parse_crate_spec("crate:ripgrep@14.1.1"),
            Ok(CrateSpec { name: "ripgrep", version: Some("14.1.1") })
        );
        assert_eq!(
            parse_crate_spec("crate:my_tool-2@0.3.0-alpha.1+build.5"),
            Ok(CrateSpec { name: "my_tool-2", version: Some("0.3.0-alpha.1+build.5") })
        );

        assert!(matches!(parse_crate_spec("crate:"), Err(CrateSpecError::MissingName(_))));
        assert!(matches!(parse_crate_spec("crate:@1.0.0"), Err(CrateSpecError::MissingName(_))));
        assert!(matches!(parse_crate_spec("crate:rg#bin"), Err(CrateSpecError::HashFragment(_))));
        assert!(matches!(parse_crate_spec("crate:rg@"), Err(CrateSpecError::InvalidVersion(_))));
        assert!(matches!(parse_crate_spec("crate:rg@1.2"), Err(CrateSpecError::InvalidVersion(_))));
        assert!(matches!(parse_crate_spec("crate:rg@1.0.0@2"), Err(CrateSpecError::InvalidVersion(_))));
        assert!(matches!(parse_crate_spec("crate:foo/bar"), Err(CrateSpecError::UnsupportedSyntax(_))));
        assert!(matches!(parse_crate_spec("ripgrep"), Err(CrateSpecError::UnsupportedSyntax(_))));
    }

    #[test]
    fn sparse_index_url_matches_crates_io_bucket_rules() {
        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(
            sparse_index_url_in(CRATES_IO_SPARSE_BASE, "a", alloc).unwrap().as_str(),
            "https://index.crates.io/1/a"
        );
        assert_eq!(
            sparse_index_url_in(CRATES_IO_SPARSE_BASE, "fd", alloc).unwrap().as_str(),
            "https://index.crates.io/2/fd"
        );
        assert_eq!(
            sparse_index_url_in(CRATES_IO_SPARSE_BASE, "bat", alloc).unwrap().as_str(),
            "https://index.crates.io/3/b/bat"
        );
        assert_eq!(
            sparse_index_url_in(CRATES_IO_SPARSE_BASE, "ripgrep", alloc).unwrap().as_str(),
            "https://index.crates.io/ri/pg/ripgrep"
        );
        assert_eq!(
            sparse_index_url_in("http://127.0.0.1:9999", "RipGrep", alloc).unwrap().as_str(),
            "http://127.0.0.1:9999/ri/pg/ripgrep"
        );
    }

    #[test]
    fn download_url_expands_repeated_markers_and_preserves_literal_braces() {
        let alloc = blaze_own::testing::heap().alloc();
        let url = crate_download_url_in(
            "https://dl/{prefix}/{lowerprefix}/{crate}/{version}/{unknown}/{sha256-checksum}/{sha256-checksum}",
            "RiPGrep", "1.0.0", &[0xab; 32], alloc,
        ).unwrap();
        let hex = "abababababababababababababababababababababababababababababababab";
        assert_eq!(url.as_str(), alloc::format!("https://dl/Ri/PG/ri/pg/RiPGrep/1.0.0/{{unknown}}/{hex}/{hex}").as_str());
        assert!(matches!(
            crate_download_url_in("{prefix}", "", "1.0.0", &[0; 32], alloc),
            Err(CrateResolveError::InvalidName(NameRefused::Empty))
        ));
    }

    #[test]
    fn download_url_stops_at_the_first_failed_expansion() {
        let mut url = String::new_in(blaze_own::testing::heap().alloc());
        let result = render_crate_url("{crate}/{crate}/end", "demo", "1.0.0", &[0; 32], &mut url, |out, part| {
            if part == "demo" && !out.is_empty() {
                return Err("second expansion");
            }
            out.push_str(part);
            Ok(())
        });
        assert_eq!(result, Err("second expansion"));
        assert_eq!(url.as_str(), "demo/");
    }

    #[test]
    fn select_crate_version_prefers_highest_non_yanked_stable_and_supports_pinned() {
        let alloc = blaze_own::testing::heap().alloc();
        let index = alloc::format!(
            "{{\"name\":\"ripgrep\",\"vers\":\"14.0.0\",\"deps\":[],\"cksum\":\"{SAMPLE_CKSUM_A}\",\"features\":{{}},\"yanked\":false}}\n\
             {{\"name\":\"ripgrep\",\"vers\":\"14.1.1\",\"deps\":[],\"cksum\":\"{SAMPLE_CKSUM_B}\",\"features\":{{}},\"yanked\":false}}\n\
             {{\"name\":\"ripgrep\",\"vers\":\"15.0.0-alpha.1\",\"deps\":[],\"cksum\":\"{SAMPLE_CKSUM_A}\",\"features\":{{}},\"yanked\":false}}\n\
             {{\"name\":\"ripgrep\",\"vers\":\"15.0.0\",\"deps\":[],\"cksum\":\"{SAMPLE_CKSUM_A}\",\"features\":{{}},\"yanked\":true}}\n"
        );

        let latest = select_crate_version("ripgrep", None, index.as_bytes(), alloc).unwrap();
        assert_eq!(latest.name.as_str(), "ripgrep");
        assert_eq!(latest.version.as_str(), "14.1.1");
        assert!(!latest.yanked);

        let pinned = select_crate_version("ripgrep", Some("14.0.0"), index.as_bytes(), alloc).unwrap();
        assert_eq!(pinned.version.as_str(), "14.0.0");

        let missing = select_crate_version("ripgrep", Some("99.0.0"), index.as_bytes(), alloc);
        assert!(matches!(missing, Err(CrateResolveError::VersionNotFound)));

        let leaf = crate_checkout_leaf_in("ripgrep", "14.1.1", &latest.sha256, alloc).unwrap();
        assert_eq!(leaf.as_str(), alloc::format!("crate-ripgrep-14.1.1-{SAMPLE_CKSUM_B}").as_str());
    }

    #[test]
    fn verify_crate_tarball_sha256_accepts_exact_and_refuses_1_bit_tamper() {
        let bytes = b"synthetic-crate-tarball-payload";
        let hashed = Hashed::of(Algo::Sha256, bytes);
        let mut expected = [0u8; 32];
        expected.copy_from_slice(hashed.digest.bytes());

        assert!(verify_crate_tarball_sha256(bytes, &expected).is_ok());

        let mut tampered = *bytes;
        tampered[0] ^= 0x01;
        assert!(matches!(
            verify_crate_tarball_sha256(&tampered, &expected),
            Err(CrateResolveError::ChecksumMismatch { .. })
        ));
        assert!(matches!(
            verify_crate_tarball_sha256(&[], &expected),
            Err(CrateResolveError::EmptyTarball)
        ));
    }
}
