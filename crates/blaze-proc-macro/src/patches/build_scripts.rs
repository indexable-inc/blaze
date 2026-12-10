//! Cargo instructions for audited releases of ecosystem build scripts.
//!
//! The caller supplies the compiler and target facts, and is responsible for
//! admitting only unmodified source and the default build-script environment.

use core::fmt::Write as _;

use super::{NO_EMITTED_CFGS, PATCH_REGISTRY, PatchKind, parse_version, registry_entry};

pub struct BuildScriptPatchInput<'a> {
    pub crate_name: &'a str,
    pub version: &'a str,
    pub rustc_minor: u32,
    pub is_nightly: bool,
    pub target: &'a str,
    pub features: &'a [&'a str],
    pub has_custom_env_override: bool,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct BuildScriptPatchOutput {
    pub cfgs: Vec<(String, Option<String>)>,
    pub check_cfgs: Vec<String>,
    /// Generated files with paths relative to `OUT_DIR`.
    pub files: Vec<(&'static str, String)>,
}

impl BuildScriptPatchOutput {
    pub fn to_cargo_instructions(&self) -> String {
        let mut instructions = String::new();
        for (name, value) in &self.cfgs {
            let _ = write!(instructions, "cargo::rustc-cfg={name}");
            if let Some(value) = value {
                let _ = write!(instructions, "={value:?}");
            }
            instructions.push('\n');
        }
        for check in &self.check_cfgs {
            let _ = writeln!(instructions, "cargo::rustc-check-cfg={check}");
        }
        instructions
    }

    fn cfg(&mut self, name: &str, value: Option<&str>) {
        self.cfgs.push((name.to_owned(), value.map(str::to_owned)));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildScriptPlant {
    None,
    EmitForUnsupportedVersion,
}

/// The pinned compiler's minor release and whether it is nightly.
pub fn pinned_rustc_info() -> Option<(u32, bool)> {
    let rust = &blaze_pins::RUST;
    Some((parse_rustc_minor(rust.release)?, rust.channel == "nightly"))
}

/// Read a Rust release such as `1.101.0-nightly` or `1.101.0`.
pub fn parse_rustc_minor(release: &str) -> Option<u32> {
    let version = match release.split_once('-') {
        None => release,
        Some((version, "nightly" | "dev" | "beta")) => version,
        Some((version, suffix)) => {
            let beta = suffix.strip_prefix("beta.")?;
            if beta.is_empty() || beta.starts_with('0') || !beta.bytes().all(|c| c.is_ascii_digit()) {
                return None;
            }
            version
        }
    };
    let (major, minor, _) = parse_version(version)?;
    (major == 1).then_some(minor)
}

/// Whether the lock names the published crate archive whose script was audited.
pub fn matches_audited_archive(crate_name: &str, version: &str, sha256: &str) -> bool {
    let expected = match (crate_name, version) {
        ("anyhow", "1.0.104") =>
            "330a5ed07fa54e4702c9d6c4174f74427fc0ef6e214bbd677ae50a5099946470",
        ("anyhow", "1.0.105") =>
            "2cb931c189b85683d69a5cfad41d4d418671e1ac413dd209f3f2fc31e3cfd902",
        ("crossbeam-utils", "0.8.21") =>
            "d0a5c400df2834b80a4c3327b3aad3a4c4cd4de0629063962b03235697506a28",
        ("libc", "0.2.177") =>
            "2874a2af47a2325c2001a6e6fad9b16a53b802102b528163885171cf92b15976",
        ("libc", "0.2.189") =>
            "3eaf3ede3fee6db1a4c2ee091bf8a8b4dccdc6d17f656fb07896ee72867612f2",
        ("libc", "0.2.190") =>
            "ce5d3ddc6d3fa000eb1536d85e147bfe31aacaba692ed6a876f95cb7c855be78",
        ("libc", "0.2.191") =>
            "65cd87c9a6d60536580b316ad985726104730a5151c99845f2490428ef91240a",
        ("parking_lot_core", "0.9.11") =>
            "bc838d2a56b5b1a6c25f55575dfc605fabb63bb2365f6c2353ef9159aa69e4a5",
        ("parking_lot_core", "0.9.12") =>
            "2621685985a2ebf1c516881c026032ac7deafcda1a2c9b7850dc81e3dfcb64c1",
        ("proc-macro2", "1.0.101") =>
            "89ae43fd86e4158d6db51ad8e2b80f313af9cc74f5c0e03ccb87de09998732de",
        ("proc-macro2", "1.0.102") =>
            "8e0f6df8eaa422d97d72edcd152e1451618fed47fabbdbd5a8864167b1d4aff7",
        ("proc-macro2", "1.0.103") =>
            "5ee95bc4ef87b8d5ba32e8b7714ccc834865276eab0aed5c9958d00ec45f49e8",
        ("proc-macro2", "1.0.104") =>
            "9695f8df41bb4f3d222c95a67532365f569318332d03d5f3f67f37b20e6ebdf0",
        ("proc-macro2", "1.0.105") =>
            "535d180e0ecab6268a3e718bb9fd44db66bbbc256257165fc699dadf70d16fe7",
        ("proc-macro2", "1.0.106") =>
            "8fd00f0bb2e90d81d1044c2b32617f68fcb9fa3bb7640c23e9c748e53fb30934",
        ("proc-macro2", "1.0.107") =>
            "985e7ec9bb745e6ce6535b544d84d6cd6f7ad8bd711c398938ae983b91a766d9",
        ("quote", "1.0.41") =>
            "ce25767e7b499d1b604768e7cde645d14cc8584231ea6b295e9c9eb22c02e1d1",
        ("quote", "1.0.42") =>
            "a338cc41d27e6cc6dce6cefc13a0729dfbb81c262b1f519331575dd80ef3067f",
        ("quote", "1.0.43") =>
            "dc74d9a594b72ae6656596548f56f667211f8a97b3d4c3d467150794690dc40a",
        ("quote", "1.0.44") =>
            "21b2ebcf727b7760c461f091f9f0f539b77b8e87f2fd88131e7f1b433b3cece4",
        ("quote", "1.0.45") =>
            "41f2619966050689382d2b44f664f4bc593e129785a36d6ee376ddf37259b924",
        ("quote", "1.0.46") =>
            "dfbc457d0c7a0759a614551b11a6409e5951f6c7537be1f1b7682b9ae9230368",
        ("quote", "1.0.47") =>
            "1fbf4db142a473a8d80c26bbf18454ed458bf8d26c8219c331daecfdbd079001",
        ("semver", "1.0.20") =>
            "836fa6a3e1e547f9a2c4040802ec865b5d85f4014efe00555d7090a3dcaa1090",
        ("semver", "1.0.21") =>
            "b97ed7a9823b74f99c7742f5336af7be5ecd3eeafcb1507d1fa93347b1d589b0",
        ("semver", "1.0.22") =>
            "92d43fe69e652f3df9bdc2b85b2854a0825b86e4fb76bc44d945137d053639ca",
        ("semver", "1.0.23") =>
            "61697e0a1c7e512e84a621326239844a24d8207b4669b41bc18b32ea5cbf988b",
        ("semver", "1.0.24") =>
            "3cb6eb87a131f756572d7fb904f6e7b68633f09cca868c5df1c4b8d1a694bbba",
        ("semver", "1.0.25") =>
            "f79dfe2d285b0488816f30e700a7438c5a73d816b5b7d3ac72fbc48b0d185e03",
        ("semver", "1.0.26") =>
            "56e6fa9c48d24d85fb3de5ad847117517440f6beceb7798af16b4a87d616b8d0",
        ("serde", "1.0.228") =>
            "9a8e94ea7f378bd32cbbd37198a4a91436180c5bb472411e48b5ec2e2124ae9e",
        ("serde", "1.0.229") =>
            "4148590afebada386688f18773da617792bf2ef03ffc1e4cbd2b1d45b023e0ba",
        ("serde_core", "1.0.228") =>
            "41d385c7d4ca58e59fc732af25c3983b67ac852c1a25000afe1175de458b67ad",
        ("serde_core", "1.0.229") =>
            "67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48",
        ("serde_json", "1.0.140") =>
            "20068b6e96dc6c9bd23e01df8827e6c7e1f2fddd43c21810382803c136b99373",
        ("serde_json", "1.0.141") =>
            "30b9eff21ebe718216c6ec64e1d9ac57087aad11efc64e32002bce4a0d4c03d3",
        ("serde_json", "1.0.142") =>
            "030fedb782600dcbd6f02d479bf0d817ac3bb40d644745b769d6a96bc3afc5a7",
        ("serde_json", "1.0.143") =>
            "d401abef1d108fbd9cbaebc3e46611f4b1021f714a0597a71f41ee463f5f4a5a",
        ("serde_json", "1.0.144") =>
            "56177480b00303e689183f110b4e727bb4211d692c62d4fcd16d02be93077d40",
        ("serde_json", "1.0.145") =>
            "402a6f66d8c709116cf22f558eab210f5a50187f702eb4d7e5ef38d9a7f1c79c",
        ("serde_json", "1.0.146") =>
            "217ca874ae0207aac254aa02c957ded05585a90892cc8d87f9e5fa49669dadd8",
        ("serde_json", "1.0.147") =>
            "6af14725505314343e673e9ecb7cd7e8a36aa9791eb936235a3567cc31447ae4",
        ("serde_json", "1.0.148") =>
            "3084b546a1dd6289475996f182a22aba973866ea8e8b02c51d9f46b1336a22da",
        ("serde_json", "1.0.149") =>
            "83fc039473c5595ace860d8c4fafa220ff474b3fc6bfdb4293327f1a37e94d86",
        ("serde_json", "1.0.150") =>
            "e8014e44b4736ed0538adeecded0fce2a272f22dc9578a7eb6b2d9993c74cfb9",
        ("serde_json", "1.0.151") =>
            "c841b55ecdae098c80dcae9cf767f6f8a0c2cdb3416bbef72181df4d0fe73f14",
        ("serde_json", "1.0.152") =>
            "1741ab7a6cc54a03a89b5d563ed60075c277d9e3cfa73ad0c1f23f23974703c6",
        ("serde_json", "1.0.153") =>
            "aa62079d232416ecf7b2f938d389e28bbcd3677bcdb67b42e2f29c2433552176",
        ("serde_json", "1.0.154") =>
            "e7e9cc8b1b85264074fbcc02a88680c4096b1e47df8f739dceb03bf482f04bd6",
        ("thiserror", "1.0.69") =>
            "b6aaf5339b578ea85b50e080feb250a3e8ae8cfcdff9a461c9ec2904bc923f52",
        ("thiserror", "2.0.18") =>
            "4288b5bcbc7920c07a1149a35cf9590a2aa808e0bc1eafaade0b80947865fbc4",
        ("thiserror", "2.0.19") =>
            "09a43598840e33d5b0331f38c5e30d13bb11c11210a4b58f0d9b18a5a5eefcd9",
        ("thiserror", "2.0.20") =>
            "ec86235f5fcc2a73650310756d2ac5b138a5780bbbdfae3eeccec992c435ba4f",
        ("thiserror", "2.0.21") =>
            "09e52cb86a36cede5cb101bf8908837b3e4c6e5e59fe7fd85c23fb56200d189e",
        _ => return false,
    };
    sha256 == expected
}

struct Target<'a> {
    arch: &'a str,
    os: &'static str,
    env: &'static str,
    pointer_width: &'static str,
}

impl<'a> Target<'a> {
    fn parse(triple: &'a str) -> Option<Self> {
        let (arch, platform) = triple.split_once('-')?;
        // The platform match admits only the known OS, vendor, and environment combinations.
        let (os, env, pointer_width) = match (arch, platform) {
            ("aarch64" | "x86_64", "apple-darwin") => ("macos", "", "64"),
            ("aarch64" | "x86_64", "unknown-linux-gnu") => ("linux", "gnu", "64"),
            ("aarch64" | "x86_64", "unknown-linux-musl") => ("linux", "musl", "64"),
            ("aarch64" | "x86_64", "pc-windows-msvc") => ("windows", "msvc", "64"),
            ("x86_64", "pc-windows-gnu") => ("windows", "gnu", "64"),
            ("wasm32", "unknown-unknown") => ("unknown", "", "32"),
            ("wasm32", "wasip1") => ("wasi", "p1", "32"),
            ("wasm32", "wasip2") => ("wasi", "p2", "32"),
            _ => return None,
        };
        Some(Self { arch, os, env, pointer_width })
    }
}

/// Target cfgs read by the audited scripts. Extra values for these names change their inputs.
pub fn default_target_cfg(triple: &str) -> Option<[(&'static str, &str); 5]> {
    let target = Target::parse(triple)?;
    Some([
        ("target_arch", target.arch),
        ("target_os", target.os),
        ("target_env", target.env),
        ("target_pointer_width", target.pointer_width),
        ("target_abi", ""),
    ])
}

pub fn try_patch_build_script(input: &BuildScriptPatchInput<'_>) -> Option<BuildScriptPatchOutput> {
    try_patch_build_script_with_plant(input, BuildScriptPlant::None)
}

pub fn try_patch_build_script_with_plant(
    input: &BuildScriptPatchInput<'_>,
    plant: BuildScriptPlant,
) -> Option<BuildScriptPatchOutput> {
    if input.has_custom_env_override || input.rustc_minor < 80 {
        return None;
    }
    let target = Target::parse(input.target)?;
    let name = registry_entry(PatchKind::BuildScript, input.crate_name)?.crate_name;
    let mut entries = PATCH_REGISTRY.iter().filter(|entry| {
        entry.kind == PatchKind::BuildScript && entry.crate_name == name
    });
    let entry = match entries.clone().find(|entry| entry.semver.matches(input.version)) {
        Some(entry) => entry,
        None if plant == BuildScriptPlant::EmitForUnsupportedVersion => {
            let major = parse_version(input.version).map(|(major, _, _)| major);
            entries.clone().rfind(|entry| Some(entry.semver.major) == major)
                .or_else(|| entries.next_back())?
        }
        None => return None,
    };
    if entry.items_or_cfgs == NO_EMITTED_CFGS {
        return Some(BuildScriptPatchOutput::default());
    }
    let minor = input.rustc_minor;
    let has = |feature| input.features.contains(&feature);
    if (name == "libc" && has("rustc-dep-of-std"))
        || (name == "proc-macro2" && has("procmacro2_semver_exempt"))
    {
        return None;
    }

    let check_cfgs = if name == "crossbeam-utils" {
        // Every admitted target supports atomics. A custom sanitizer is refused by the caller.
        vec![format!("cfg({})", entry.items_or_cfgs.join(","))]
    } else {
        entry.items_or_cfgs.iter().map(|&cfg| {
            check_cfg(name, entry.semver.min_patch, cfg)
        }).collect()
    };
    let mut out = BuildScriptPatchOutput { check_cfgs, ..BuildScriptPatchOutput::default() };
    if let Some((major, _, patch)) = parse_version(input.version)
        && let Some(source) = generated_private_rs(name, major, patch)
    {
        out.files.push(("private.rs", source));
    }
    match name {
        "libc" => {
            if entry.semver.min_patch < 190 {
                // These releases emit the default FreeBSD ABI marker on every target.
                // Their unconditional emcc probe observes NotFound in the pinned base tool set.
                out.cfg("freebsd12", None);
            } else if target.os == "linux" && target.pointer_width == "64" {
                out.cfg("linux_time_bits64", None);
            }
        }
        "serde" => out.cfg("if_docsrs_then_no_serde_core", None),
        "serde_core" if minor < 81 => out.cfg("no_core_error", None),
        "serde_json" => {
            let width = if target.pointer_width == "64" || target.arch == "wasm32" { "64" } else { "32" };
            out.cfg("fast_arithmetic", Some(width));
        }
        "anyhow" => {
            if has("std") && input.is_nightly {
                out.cfg("error_generic_member_access", None);
            }
            if minor < 81 {
                out.cfg("anyhow_no_core_error", None);
            }
            if minor < 85 {
                out.cfg("anyhow_no_clippy_format_args", None);
            }
        }
        "thiserror" => {
            if input.is_nightly {
                out.cfg("error_generic_member_access", None);
            }
            if entry.semver.major == 2 && minor < 81 && !has("std") {
                out.cfg("feature", Some("std"));
            }
        }
        "proc-macro2" => {
            if has("span-locations") {
                out.cfg("span_locations", None);
            }
            if has("proc-macro") {
                out.cfg("wrap_proc_macro", None);
                if input.is_nightly {
                    out.cfg("proc_macro_span", None);
                }
                if input.is_nightly || minor >= 88 {
                    out.cfg("proc_macro_span_location", None);
                    out.cfg("proc_macro_span_file", None);
                }
            }
        }
        _ => {}
    }
    Some(out)
}

fn generated_private_rs(name: &str, major: u32, patch: u32) -> Option<String> {
    let mut source = match (name, major) {
        ("serde" | "serde_core", 1) | ("thiserror", 2) => format!(
            "#[doc(hidden)]\npub mod __private{patch} {{\n    #[doc(hidden)]\n    pub use crate::private::*;\n}}\n"
        ),
        _ => return None,
    };
    if name == "serde" {
        let _ = writeln!(source, "use serde_core::__private{patch} as serde_core_private;");
    }
    Some(source)
}

fn check_cfg(crate_name: &str, patch: u32, name: &str) -> String {
    let values = match (crate_name, name, patch) {
        ("serde", "feature", _) => return "cfg(feature, values(\"result\"))".to_owned(),
        ("serde_json", "fast_arithmetic", _) => return "cfg(fast_arithmetic, values(\"32\", \"64\"))".to_owned(),
        ("libc", "target_os", 177) => "switch,aix,ohos,hurd,rtems,visionos,nuttx,cygwin",
        ("libc", "target_os", 189) => "switch,aix,ohos,hurd,rtems,visionos,nuttx,cygwin,qurt,qnx",
        ("libc", "target_os", _) => "switch,aix,ohos,hurd,rtems,visionos,nuttx,cygwin,qurt,qnx,helenos",
        ("libc", "target_env", 177) => "illumos,wasi,aix,ohos,nto71_iosock,nto80",
        ("libc", "target_env", _) => "illumos,wasi,aix,ohos,nto71_iosock",
        ("libc", "target_arch", _) => "loongarch64,mips32r6,mips64r6,csky",
        _ => return format!("cfg({name})"),
    };
    format!("cfg({name},values(\"{}\"))", values.replace(',', "\",\""))
}

pub(crate) const LIBC_177_CFGS: &[&str] = &[
    "emscripten_old_stat_abi", "espidf_time32", "freebsd10", "freebsd11", "freebsd12",
    "freebsd13", "freebsd14", "freebsd15", "gnu_file_offset_bits64", "gnu_time_bits64",
    "libc_deny_warnings", "libc_thread_local", "linux_time_bits64", "musl_v1_2_3",
    "target_os", "target_env", "target_arch",
];
pub(crate) const LIBC_189_CFGS: &[&str] = &[
    "emscripten_old_stat_abi", "espidf_picolibc", "espidf_time32", "freebsd10", "freebsd11",
    "freebsd12", "freebsd13", "freebsd14", "freebsd15", "gnu_file_offset_bits64",
    "gnu_time_bits64", "libc_deny_warnings", "linux_time_bits64", "musl_v1_2_3",
    "musl32_time64", "musl_redir_time64", "vxworks_lt_25_09", "libc_pauthtest",
    "target_os", "target_env", "target_arch",
];
pub(crate) const LIBC_190_CFGS: &[&str] = &[
    "libc_deny_warnings", "emscripten_old_stat_abi", "espidf_picolibc", "espidf_time32",
    "freebsd10", "freebsd11", "freebsd12", "freebsd13", "freebsd14", "freebsd15",
    "libc_elfv2", "vxworks_lt_25_09", "libc_pauthtest", "gnu_file_offset_bits64",
    "gnu_time_bits64", "linux_time_bits64", "musl_v1_2", "musl32_time64",
    "musl_redir_time64", "uclibc32_time64", "target_os", "target_env", "target_arch",
];
pub(crate) const LIBC_191_CFGS: &[&str] = &[
    "libc_deny_warnings", "emscripten_old_stat_abi", "emscripten_fsblkcnt_is_32bit",
    "emscripten_sigset_large", "emscripten_nfds_is_ulong", "espidf_picolibc", "espidf_time32",
    "freebsd10", "freebsd11", "freebsd12", "freebsd13", "freebsd14", "freebsd15",
    "libc_elfv2", "vxworks_lt_25_09", "libc_pauthtest", "gnu_file_offset_bits64",
    "gnu_time_bits64", "linux_time_bits64", "musl_v1_2", "musl32_time64",
    "musl_redir_time64", "uclibc32_time64", "target_os", "target_env", "target_arch",
];
pub(crate) const SERDE_CFGS: &[&str] = &[
    "feature", "if_docsrs_then_no_serde_core", "no_core_cstr", "no_core_error", "no_core_net",
    "no_core_num_saturating", "no_diagnostic_namespace", "no_serde_derive", "no_std_atomic",
    "no_std_atomic64", "no_target_has_atomic",
];
pub(crate) const SERDE_CORE_CFGS: &[&str] = &[
    "if_docsrs_then_no_serde_core", "no_core_cstr", "no_core_error", "no_core_net",
    "no_core_num_saturating", "no_diagnostic_namespace", "no_serde_derive", "no_std_atomic",
    "no_std_atomic64", "no_target_has_atomic",
];
pub(crate) const SERDE_JSON_CFGS: &[&str] = &["fast_arithmetic"];
pub(crate) const ANYHOW_CFGS: &[&str] = &[
    "anyhow_build_probe", "anyhow_nightly_testing", "anyhow_no_clippy_format_args",
    "anyhow_no_core_error", "error_generic_member_access",
];
pub(crate) const THISERROR_1_CFGS: &[&str] = &[
    "error_generic_member_access", "thiserror_nightly_testing",
];
pub(crate) const THISERROR_2_CFGS: &[&str] = &[
    "error_generic_member_access", "thiserror_nightly_testing", "thiserror_no_backtrace_type",
];
pub(crate) const PROC_MACRO2_CFGS: &[&str] = &[
    "fuzzing", "no_is_available", "no_literal_byte_character", "no_literal_c_string",
    "no_source_text", "proc_macro_span", "proc_macro_span_file", "proc_macro_span_location",
    "procmacro2_backtrace", "procmacro2_build_probe", "procmacro2_nightly_testing",
    "procmacro2_semver_exempt", "randomize_layout", "span_locations", "super_unstable",
    "wrap_proc_macro",
];
pub(crate) const QUOTE_CFGS: &[&str] = &["no_diagnostic_namespace"];
pub(crate) const PARKING_LOT_CORE_CFGS: &[&str] = &["tsan_enabled"];
pub(crate) const CROSSBEAM_UTILS_CFGS: &[&str] = &["crossbeam_no_atomic", "crossbeam_sanitize_thread"];
pub(crate) const SEMVER_23_CFGS: &[&str] = &[
    "doc_cfg", "no_alloc_crate", "no_const_vec_new", "no_exhaustive_int_match",
    "no_non_exhaustive", "no_nonzero_bitscan", "no_str_strip_prefix", "no_track_caller",
    "no_unsafe_op_in_unsafe_fn_lint", "test_node_semver",
];
pub(crate) const SEMVER_CFGS: &[&str] = &[
    "no_alloc_crate", "no_const_vec_new", "no_exhaustive_int_match", "no_non_exhaustive",
    "no_nonzero_bitscan", "no_str_strip_prefix", "no_track_caller",
    "no_unsafe_op_in_unsafe_fn_lint", "test_node_semver",
];
