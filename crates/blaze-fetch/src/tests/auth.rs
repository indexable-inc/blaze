//! Unit and `blaze-sim` tests for credentialed private sparse registries (issue #315):
//!
//! 1. Secret redaction in `Debug`/`Display`/`Show` and invariance of store/cache keys.
//! 2. Precedence: `CARGO_REGISTRIES_<NAME>_TOKEN` > `$CARGO_HOME/credentials.toml` > legacy
//!    `$CARGO_HOME/credentials` > `cargo:token-from-stdout` / credential-process v1.
//! 3. Loud typed refusal on unported OS keychain providers (`cargo:macos-keychain`,
//!    `cargo:libsecret`, `cargo:wincred`), non-zero process exit, timeout, and `401 Unauthorized`.
//! 4. `blaze-sim` end-to-end simulation + planted-bug controls proving `Authorization` is attached
//!    on BOTH sparse index fetches (`Index::with_auth`) AND `.crate` tarball downloads (`Machine` +
//!    `drive::step`), and never broadcast to LAN peers.

use std::collections::{BTreeMap, VecDeque};

use blaze_ids::ContentId;
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};
use blaze_sim::{Broke, Config, Tape};
use blaze_tar::{Make, Writer};
use blaze_text::Writes as _;

use crate::auth::{
    AUTHORIZATION_HEADER, AuthError, AuthToken, CredentialProcess, CredentialSource, CredentialsFiles,
    DEFAULT_REGISTRY_NAME, EnvLookup, EnvReadError, NoCredentialProcess, NoEnv, PROVIDER_LIBSECRET,
    PROVIDER_MACOS_KEYCHAIN, PROVIDER_WINCRED, ProcessFailure, ProcessOutput, ResolveInput, ResolveOutcome,
    TokenRefused, UnauthorizedInfo, registry_env_var_in, registry_name_for_index, resolve_credential,
};
use crate::drive::{self, FetchIo, Reserved, Woke};
use crate::fetch::{Ask, CrateOrigin, Effect, Limits, LocalArchive, Machine, Method, Outcome, Reply, StoreFailure, Why};
use crate::index::machine::INDEX_PLANT;
use crate::index::request::{CRATES_IO_INDEX, cache_path_in, config_in, should_authenticate};
use crate::index::{
    FileEnd, Index, IndexAsk, IndexAuth, IndexEffect, IndexLimits, IndexPlant, IndexReply, IndexWhy, QueryKind,
    RegistryKey, Update,
};
use crate::plan::{Skip, Unit, plan_with_registries};
use crate::{PLANT, Plant, unpack};

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn shown(value: &impl blaze_text::Show) -> std::string::String {
    let mut out = OwnString::new_in(alloc());
    out.show(value);
    out.as_str().to_owned()
}

const PRIVATE_INDEX: &str = "sparse+https://registry.corp.example/index/";
const SECRET_TOKEN: &str = "cio_super_secret_token_do_not_leak_9f8e7d6c";
const SUM: &str = "abababababababababababababababababababababababababababababababab";

struct ScriptedProcess {
    result: Result<(i32, std::vec::Vec<u8>, std::string::String), ProcessFailure>,
    last_program: Option<std::string::String>,
    last_args: std::vec::Vec<std::string::String>,
    last_stdin: std::vec::Vec<u8>,
    last_env: std::vec::Vec<(std::string::String, std::string::String)>,
    last_timeout_ms: u64,
}

impl ScriptedProcess {
    fn ok(stdout: &[u8]) -> Self {
        Self {
            result: Ok((0, stdout.to_vec(), std::string::String::new())),
            last_program: None,
            last_args: std::vec::Vec::new(),
            last_stdin: std::vec::Vec::new(),
            last_env: std::vec::Vec::new(),
            last_timeout_ms: 0,
        }
    }

    fn exit(code: i32, stdout: &[u8], stderr: &str) -> Self {
        Self {
            result: Ok((code, stdout.to_vec(), stderr.to_owned())),
            last_program: None,
            last_args: std::vec::Vec::new(),
            last_stdin: std::vec::Vec::new(),
            last_env: std::vec::Vec::new(),
            last_timeout_ms: 0,
        }
    }

    fn fail(failure: ProcessFailure) -> Self {
        Self {
            result: Err(failure),
            last_program: None,
            last_args: std::vec::Vec::new(),
            last_stdin: std::vec::Vec::new(),
            last_env: std::vec::Vec::new(),
            last_timeout_ms: 0,
        }
    }
}

impl CredentialProcess for ScriptedProcess {
    fn run<'a>(
        &mut self,
        program: &str,
        args: &[&str],
        stdin: &[u8],
        extra_env: &[(&str, &str)],
        timeout_ms: u64,
        max_output_bytes: usize,
        alloc: Alloc<'a>,
    ) -> Result<ProcessOutput<'a>, ProcessFailure> {
        self.last_program = Some(program.to_owned());
        self.last_args = args.iter().map(|s| (*s).to_owned()).collect();
        self.last_stdin = stdin.to_vec();
        self.last_env = extra_env.iter().map(|(k, v)| ((*k).to_owned(), (*v).to_owned())).collect();
        self.last_timeout_ms = timeout_ms;
        match &self.result {
            Ok((code, out_bytes, err_str)) => {
                if out_bytes.len() > max_output_bytes {
                    return Err(ProcessFailure::OutputTooLarge { most_bytes: max_output_bytes });
                }
                let mut stdout = OwnVec::with_capacity_in(out_bytes.len(), alloc);
                stdout.extend_from_slice(out_bytes);
                Ok(ProcessOutput {
                    exit_code: *code,
                    stdout,
                    stderr: OwnString::from_str_in(err_str, alloc),
                })
            }
            Err(failure) => Err(*failure),
        }
    }
}

struct DeniedEnv;
impl EnvLookup for DeniedEnv {
    fn get(&self, _name: &str) -> Result<Option<&str>, EnvReadError> {
        Err(EnvReadError::NotAllowed)
    }
}

fn archive_of(name: &str, version: &str, lib_rs: &[u8]) -> std::vec::Vec<u8> {
    let a = alloc();
    let mut tar = OwnVec::new_in(a);
    let mut w = Writer::new();
    let folder = format!("{name}-{version}");
    w.entry(&folder, Make::Dir, &[], &mut tar).expect("dir");
    w.entry(
        &format!("{folder}/Cargo.toml"),
        Make::File { exec: false },
        format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\n").as_bytes(),
        &mut tar,
    )
    .expect("manifest");
    w.entry(&format!("{folder}/src/lib.rs"), Make::File { exec: false }, lib_rs, &mut tar).expect("lib");
    w.finish(&mut tar).expect("tar end");
    let mut gz = OwnVec::new_in(a);
    blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, a, &mut gz).expect("gzip");
    gz.as_slice().to_vec()
}

#[test]
fn token_redaction_and_store_key_invariance() {
    let a = alloc();
    let token = AuthToken::new_in(SECRET_TOKEN, a).expect("valid token");
    assert_eq!(token.as_header_value(), SECRET_TOKEN);
    assert_eq!(token.len(), SECRET_TOKEN.len());
    assert!(!token.is_empty());

    // Debug, Display, and Show ALWAYS print `<redacted>`.
    assert_eq!(format!("{token:?}"), "<redacted>");
    assert_eq!(format!("{token}"), "<redacted>");
    assert_eq!(shown(&token), "<redacted>");
    assert!(!format!("{token:?}").contains(SECRET_TOKEN));

    // Token validation refuses empty, oversized, and header-injection control chars.
    assert_eq!(AuthToken::new_in("", a), Err(TokenRefused::Empty));
    assert_eq!(AuthToken::new_in("tok\r\nX-Evil: 1", a), Err(TokenRefused::ControlChar));
    assert_eq!(AuthToken::new_in("tok\n", a), Err(TokenRefused::ControlChar));
    assert_eq!(AuthToken::new_in("tok\0", a), Err(TokenRefused::ControlChar));
    let huge = "x".repeat(crate::auth::MAX_TOKEN_BYTES + 1);
    assert!(matches!(AuthToken::new_in(&huge, a), Err(TokenRefused::TooLong { .. })));

    // ProcessOutput Debug redacts stdout.
    let mut raw_out = OwnVec::new_in(a);
    raw_out.extend_from_slice(SECRET_TOKEN.as_bytes());
    let po = ProcessOutput { exit_code: 0, stdout: raw_out, stderr: OwnString::new_in(a) };
    let po_dbg = format!("{po:?}");
    assert!(po_dbg.contains("<redacted>"), "ProcessOutput debug must redact stdout: {po_dbg}");
    assert!(!po_dbg.contains(SECRET_TOKEN), "ProcessOutput debug leaked token: {po_dbg}");

    // ResolvedCredential, IndexEffect::Http, and fetch::Effect::Http Debug never leak token bytes.
    let input = ResolveInput::new("my-corp", PRIVATE_INDEX, CredentialsFiles::default());
    let env: &[(&str, &str)] = &[("CARGO_REGISTRIES_MY_CORP_TOKEN", SECRET_TOKEN)];
    let outcome = resolve_credential(&input, &env, &mut NoCredentialProcess, a).expect("resolve");
    let dbg_outcome = format!("{outcome:?}");
    assert!(dbg_outcome.contains("<redacted>"), "outcome debug: {dbg_outcome}");
    assert!(!dbg_outcome.contains(SECRET_TOKEN), "outcome debug leaked token: {dbg_outcome}");

    let auth = IndexAuth::from_outcome(outcome, true, a);
    let asks = [IndexAsk { name: "exp-verdict", kind: QueryKind::Exact }];
    let mut index = Index::with_auth(PRIVATE_INDEX, &asks, Update::Check, Limits::REAL, IndexLimits::REAL, auth, a)
        .expect("index");
    let read_eff = index.poll(0).expect("read");
    let IndexEffect::Read { file } = read_eff else { panic!("expected Read") };
    index.read(file, None);
    let http_eff = index.poll(0).expect("http");
    let http_dbg = format!("{http_eff:?}");
    assert!(http_dbg.contains("<redacted>"), "IndexEffect::Http debug must redact: {http_dbg}");
    assert!(!http_dbg.contains(SECRET_TOKEN), "IndexEffect::Http debug leaked token: {http_dbg}");

    // Store keys and index cache paths are invariant to credentials and never contain token bytes.
    let key_without = RegistryKey::of(PRIVATE_INDEX);
    let key_with = index.registry();
    assert_eq!(key_without, key_with);
    let mut path = OwnString::new_in(a);
    cache_path_in(&key_with, "ex/p-/exp-verdict", &mut path);
    assert!(!path.as_str().contains(SECRET_TOKEN));

    let unit = Unit::Crate {
        package: LockId(0),
        name: "exp-verdict",
        version: OwnString::from_str_in("0.2.0", a),
        sha256: [0x42; 32],
    };
    let unit_key = unit.key();
    let unit_key_hex: [u8; 64] = blaze_hex::encode_array(&unit_key.0);
    let unit_key_str = core::str::from_utf8(&unit_key_hex).expect("hex");
    assert!(!unit_key_str.contains(SECRET_TOKEN));

    // Fetch Machine Effect::Http Debug never leaks token bytes.
    let units = [unit];
    let mut limits = Limits::REAL;
    limits.peer_race = false;
    let mut machine = Machine::new(&units, limits, a);
    let outcome2 = resolve_credential(&input, &env, &mut NoCredentialProcess, a).expect("resolve");
    machine.set_crate_origin(
        0,
        CrateOrigin::from_outcome(
            PRIVATE_INDEX,
            "https://registry.corp.example/dl/{crate}/{version}/download",
            true,
            outcome2,
            a,
        ),
    );
    let Effect::Lookup { unit: u, .. } = machine.poll(0).expect("lookup") else { panic!("lookup") };
    machine.looked(u, false);
    let Effect::Local { unit: u } = machine.poll(0).expect("local") else { panic!("local") };
    let _ = machine.local_found(u, LocalArchive::Absent, &[]);
    let fetch_http = machine.poll(0).expect("http");
    let fetch_dbg = format!("{fetch_http:?}");
    assert!(fetch_dbg.contains("<redacted>"), "fetch Effect::Http debug must redact: {fetch_dbg}");
    assert!(!fetch_dbg.contains(SECRET_TOKEN), "fetch Effect::Http debug leaked token: {fetch_dbg}");
}

#[test]
fn credential_precedence_and_registry_name_lookup() {
    let a = alloc();

    // Env var normalization matches Cargo.
    assert_eq!(registry_env_var_in("my-private-reg", "TOKEN", a).as_str(), "CARGO_REGISTRIES_MY_PRIVATE_REG_TOKEN");
    assert_eq!(registry_env_var_in(DEFAULT_REGISTRY_NAME, "TOKEN", a).as_str(), "CARGO_REGISTRY_TOKEN");

    // 1. Env var beats credentials.toml and legacy credentials.
    let files = CredentialsFiles {
        credentials_toml: Some("[registries.my-private]\ntoken = \"from_credentials_toml\"\n"),
        legacy_credentials: Some("[registries.my-private]\ntoken = \"from_legacy\"\n"),
        cargo_config_toml: Some(
            "[registries.my-private]\nindex = \"sparse+https://registry.corp.example/index/\"\n",
        ),
        project_config_toml: None,
    };
    assert_eq!(
        registry_name_for_index(PRIVATE_INDEX, &files, a).expect("lookup").as_ref().map(|s| s.as_str()),
        Some("my-private")
    );
    assert_eq!(
        registry_name_for_index(CRATES_IO_INDEX, &files, a).expect("lookup").as_ref().map(|s| s.as_str()),
        Some(DEFAULT_REGISTRY_NAME)
    );

    let input = ResolveInput::new("my-private", PRIVATE_INDEX, files);
    let env: &[(&str, &str)] = &[("CARGO_REGISTRIES_MY_PRIVATE_TOKEN", "from_env_var")];
    let ResolveOutcome::Found(cred) = resolve_credential(&input, &env, &mut NoCredentialProcess, a).expect("env wins")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "from_env_var");
    assert_eq!(
        cred.source,
        CredentialSource::EnvVar { name: OwnString::from_str_in("CARGO_REGISTRIES_MY_PRIVATE_TOKEN", a) }
    );

    // 2. Without env var, credentials.toml beats legacy credentials.
    let ResolveOutcome::Found(cred) =
        resolve_credential(&input, &NoEnv, &mut NoCredentialProcess, a).expect("credentials.toml wins")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "from_credentials_toml");
    assert_eq!(cred.source, CredentialSource::CredentialsToml);

    // 3. Without credentials.toml, legacy `$CARGO_HOME/credentials` is read.
    let legacy_only = CredentialsFiles {
        credentials_toml: None,
        legacy_credentials: Some("[registries.my-private]\ntoken = \"from_legacy\"\n"),
        ..CredentialsFiles::default()
    };
    let legacy_input = ResolveInput::new("my-private", PRIVATE_INDEX, legacy_only);
    let ResolveOutcome::Found(cred) =
        resolve_credential(&legacy_input, &NoEnv, &mut NoCredentialProcess, a).expect("legacy works")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "from_legacy");
    assert_eq!(cred.source, CredentialSource::LegacyCredentials);

    // 4. Default `crates-io` uses `CARGO_REGISTRY_TOKEN` > `[registry] token`.
    let crates_files = CredentialsFiles {
        credentials_toml: Some("[registry]\ntoken = \"crates_io_file_tok\"\n"),
        ..CredentialsFiles::default()
    };
    let crates_input = ResolveInput::new(DEFAULT_REGISTRY_NAME, CRATES_IO_INDEX, crates_files);
    let crates_env: &[(&str, &str)] = &[("CARGO_REGISTRY_TOKEN", "crates_io_env_tok")];
    let ResolveOutcome::Found(cred) =
        resolve_credential(&crates_input, &crates_env, &mut NoCredentialProcess, a).expect("crates env wins")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "crates_io_env_tok");

    let ResolveOutcome::Found(cred) =
        resolve_credential(&crates_input, &NoEnv, &mut NoCredentialProcess, a).expect("crates file works")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "crates_io_file_tok");

    // 5. `should_authenticate` policy:
    assert!(!should_authenticate(CRATES_IO_INDEX, false, true), "public crates.io reads must not send publish token");
    assert!(should_authenticate(CRATES_IO_INDEX, true, true), "auth-required crates.io must send token");
    assert!(
        should_authenticate(PRIVATE_INDEX, false, true),
        "non-crates.io registry with configured credentials sends Authorization"
    );
    assert!(should_authenticate(PRIVATE_INDEX, true, true));
    assert!(!should_authenticate(PRIVATE_INDEX, true, false));
}

#[test]
fn unported_keychain_providers_and_errors_are_refused_loudly() {
    let a = alloc();

    // All three OS keychain providers refused loudly by name with actionable remediation.
    for provider in [PROVIDER_MACOS_KEYCHAIN, PROVIDER_LIBSECRET, PROVIDER_WINCRED] {
        let cfg = format!("[registries.corp-reg]\ncredential-provider = \"{provider}\"\n");
        let files = CredentialsFiles { project_config_toml: Some(&cfg), ..CredentialsFiles::default() };
        let input = ResolveInput::new("corp-reg", PRIVATE_INDEX, files);
        let err = resolve_credential(&input, &NoEnv, &mut NoCredentialProcess, a).expect_err("must refuse keychain");
        let msg = shown(&err);
        assert!(
            matches!(&err, AuthError::UnportedProvider { provider: p, .. } if p.as_str() == provider),
            "expected UnportedProvider({provider}), got {err:?}"
        );
        assert!(msg.contains(provider), "error must name provider `{provider}`: {msg}");
        assert!(
            msg.contains("CARGO_REGISTRIES_CORP_REG_TOKEN"),
            "error must point to env var: {msg}"
        );
        assert!(
            msg.contains("credentials.toml"),
            "error must point to credentials.toml: {msg}"
        );
    }

    // Global credential providers list also refuses unported keychain provider loudly.
    let global_cfg = "[registry]\nglobal-credential-providers = [\"cargo:token\", \"cargo:macos-keychain\"]\n";
    let files = CredentialsFiles { cargo_config_toml: Some(global_cfg), ..CredentialsFiles::default() };
    let input = ResolveInput::new("corp-reg", PRIVATE_INDEX, files);
    let err = resolve_credential(&input, &NoEnv, &mut NoCredentialProcess, a).expect_err("global keychain refused");
    assert!(matches!(err, AuthError::UnportedProvider { .. }));

    // Denied env capability fails loudly (never treated as unset).
    let input = ResolveInput::new("corp-reg", PRIVATE_INDEX, CredentialsFiles::default());
    let err = resolve_credential(&input, &DeniedEnv, &mut NoCredentialProcess, a).expect_err("denied env refused");
    assert!(matches!(err, AuthError::EnvAccess { why: EnvReadError::NotAllowed, .. }));

    // Malformed credentials.toml fails loudly without echoing file content.
    let broken = CredentialsFiles {
        credentials_toml: Some("[registries.corp-reg\ntoken = \"secret_never_echo\""),
        ..CredentialsFiles::default()
    };
    let input = ResolveInput::new("corp-reg", PRIVATE_INDEX, broken);
    let err = resolve_credential(&input, &NoEnv, &mut NoCredentialProcess, a).expect_err("malformed toml refused");
    let msg = shown(&err);
    assert!(matches!(err, AuthError::MalformedToml { .. }));
    assert!(!msg.contains("secret_never_echo"), "malformed toml error must never echo token: {msg}");
}

#[test]
fn token_from_stdout_and_credential_process_v1_providers() {
    let a = alloc();

    // 1. `cargo:token-from-stdout` array form succeeds and trims trailing newline.
    let cfg = "[registries.corp]\ncredential-provider = [\"cargo:token-from-stdout\", \"vault-helper\", \"--read\"]\n";
    let files = CredentialsFiles { project_config_toml: Some(cfg), ..CredentialsFiles::default() };
    let input = ResolveInput::new("corp", PRIVATE_INDEX, files);
    let mut runner = ScriptedProcess::ok(b"tok_from_stdout_123\r\n");
    let ResolveOutcome::Found(cred) = resolve_credential(&input, &NoEnv, &mut runner, a).expect("stdout ok") else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "tok_from_stdout_123");
    assert_eq!(runner.last_program.as_deref(), Some("vault-helper"));
    assert_eq!(runner.last_args, vec!["--read"]);
    assert!(runner.last_env.iter().any(|(k, v)| k == "CARGO_REGISTRY_INDEX_URL" && v == PRIVATE_INDEX));

    // 2. Non-zero exit is refused loudly without leaking stdout.
    let mut failing = ScriptedProcess::exit(42, SECRET_TOKEN.as_bytes(), "vault locked");
    let err = resolve_credential(&input, &NoEnv, &mut failing, a).expect_err("non-zero refused");
    let msg = shown(&err);
    assert!(matches!(err, AuthError::ProcessExitedNonZero { exit_code: 42, .. }));
    assert!(msg.contains("42") && msg.contains("vault locked"), "msg: {msg}");
    assert!(!msg.contains(SECRET_TOKEN), "non-zero error must never leak stdout: {msg}");

    // 3. Timeout is refused loudly.
    let mut timed_out = ScriptedProcess::fail(ProcessFailure::TimedOut { timeout_ms: 5000 });
    let err = resolve_credential(&input, &NoEnv, &mut timed_out, a).expect_err("timeout refused");
    assert!(matches!(err, AuthError::ProcessFailed { failure: ProcessFailure::TimedOut { timeout_ms: 5000 }, .. }));

    // 4. External credential-process v1 JSON protocol.
    let proc_cfg = "[registries.corp]\ncredential-provider = [\"/usr/local/bin/corp-cred\", \"--env\", \"prod\"]\n";
    let proc_files = CredentialsFiles { project_config_toml: Some(proc_cfg), ..CredentialsFiles::default() };
    let proc_input = ResolveInput::new("corp", PRIVATE_INDEX, proc_files);
    let mut proc_runner = ScriptedProcess::ok(br#"{"v":1,"ok":true,"token":"proc_v1_secret_token"}"#);
    let ResolveOutcome::Found(cred) =
        resolve_credential(&proc_input, &NoEnv, &mut proc_runner, a).expect("proc v1 ok")
    else {
        panic!("expected Found")
    };
    assert_eq!(cred.token.as_header_value(), "proc_v1_secret_token");
    assert_eq!(proc_runner.last_args, vec!["--env", "prod", "--cargo-plugin"]);
    let stdin_str = core::str::from_utf8(&proc_runner.last_stdin).expect("utf8 stdin");
    assert!(stdin_str.contains("\"v\":1") && stdin_str.contains(PRIVATE_INDEX) && stdin_str.contains("\"kind\":\"get\""));

    // 5. External credential-process `ok: false` refused loudly naming errors, never leaking token.
    let mut rej_runner = ScriptedProcess::ok(
        format!(r#"{{"v":1,"ok":false,"errors":["token expired"],"token":"{SECRET_TOKEN}"}}"#).as_bytes(),
    );
    let err = resolve_credential(&proc_input, &NoEnv, &mut rej_runner, a).expect_err("ok:false refused");
    let msg = shown(&err);
    assert!(matches!(err, AuthError::CredentialProcessProtocol { .. }));
    assert!(msg.contains("token expired"), "msg: {msg}");
    assert!(!msg.contains(SECRET_TOKEN), "protocol error leaked token: {msg}");
}

#[test]
fn plan_with_registries_includes_configured_sparse_registry_and_skips_others() {
    let a = alloc();
    let lock_src = format!(
        "version = 4\n\n[[package]]\nname = \"priv-crate\"\nversion = \"0.3.0\"\nsource = \"{PRIVATE_INDEX}\"\nchecksum = \"{SUM}\"\n\n[[package]]\nname = \"unconfigured-crate\"\nversion = \"0.1.0\"\nsource = \"sparse+https://other.example/index/\"\nchecksum = \"{SUM}\"\n",
    );
    let lock = Lock::read(lock_src.as_bytes(), a).expect("lock");
    let planned = plan_with_registries(&lock, &[PRIVATE_INDEX], a).expect("plan");
    assert_eq!(planned.plan.units.len(), 1);
    assert_eq!(planned.unit_registries.len(), 1);
    assert_eq!(planned.unit_registries[0], Some("https://registry.corp.example/index/"));
    assert_eq!(planned.plan.skipped.len(), 1);
    assert!(matches!(planned.plan.skipped[0], Skip::OtherRegistry { name: "unconfigured-crate", .. }));
}

// ---- blaze-sim: authenticated sparse index with planted-bug control ----

fn index_auth_case(tape: &Tape, plant: IndexPlant) -> Result<(), Broke> {
    INDEX_PLANT.set(plant);
    let result = index_auth_case_inner(tape);
    INDEX_PLANT.set(IndexPlant::None);
    result
}

fn index_auth_case_inner(tape: &Tape) -> Result<(), Broke> {
    let a = alloc();
    let token_val = format!("tok_{}", tape.below(10_000, "token id"));
    let auth_required = tape.one_in(2, "auth_required");
    let wrong_token = tape.one_in(4, "wrong_token");
    let missing_creds = !wrong_token && tape.one_in(4, "missing_creds");

    let cfg_json = format!(
        r#"{{"dl":"https://registry.corp.example/dl/{{crate}}/{{version}}/download","auth-required":{auth_required}}}"#
    );
    let cfg = config_in(cfg_json.as_bytes(), a).map_err(|e| Broke::Oracle(shown(&e)))?;
    if cfg.auth_required != auth_required {
        return Err(Broke::Oracle("config.json auth-required mismatch".into()));
    }

    let env_val = if wrong_token { "wrong_token_xyz" } else { token_val.as_str() };
    let env_pairs: [(&str, &str); 1] = [("CARGO_REGISTRIES_CORP_TOKEN", env_val)];
    let env_slice: &[(&str, &str)] = if missing_creds { &[] } else { &env_pairs };
    let input = ResolveInput::new("corp", PRIVATE_INDEX, CredentialsFiles::default());
    let outcome = resolve_credential(&input, &env_slice, &mut NoCredentialProcess, a)
        .map_err(|e| Broke::Oracle(shown(&e)))?;
    let auth = IndexAuth::from_outcome(outcome, cfg.auth_required, a);

    let asks = [IndexAsk { name: "exp-verdict", kind: QueryKind::Exact }];
    let mut index = Index::with_auth(PRIVATE_INDEX, &asks, Update::Check, Limits::REAL, IndexLimits::REAL, auth, a)
        .map_err(|e| Broke::Oracle(shown(&e)))?;

    let line = format!(
        r#"{{"name":"exp-verdict","vers":"1.0.0","deps":[],"cksum":"{SUM}","features":{{}},"yanked":false}}"#
    );
    let mut now = 0u64;
    let mut pending = std::vec::Vec::new();
    for _ in 0..500 {
        match index.poll(now) {
            Some(IndexEffect::Read { file }) => index.read(file, None),
            Some(effect @ IndexEffect::Http { .. }) => {
                // Redaction oracle: Debug must NEVER leak the secret token.
                let dbg = format!("{effect:?}");
                if dbg.contains(&token_val) || dbg.contains("wrong_token_xyz") {
                    return Err(Broke::Oracle(format!("secret leaked in IndexEffect Debug: {dbg}")));
                }
                let IndexEffect::Http { ask, authorization, .. } = effect else { unreachable!() };
                let sent = authorization.map(|t| t.as_header_value().to_owned());
                pending.push((ask, sent));
            }
            Some(IndexEffect::Write { file, .. }) => index.written(file, Ok(())),
            None if !pending.is_empty() => {
                let (ask, sent) = pending.pop().expect("pending");
                now += 1_000;
                // Private sparse server requires exact `token_val`.
                let reply = if sent.as_deref() == Some(token_val.as_str()) {
                    IndexReply::Body {
                        status: 200,
                        etag: Some("\"v1\""),
                        last_modified: None,
                        bytes: line.as_bytes(),
                    }
                } else {
                    IndexReply::Body {
                        status: 401,
                        etag: None,
                        last_modified: None,
                        bytes: br#"{"detail":"Authentication credentials were not provided."}"#,
                    }
                };
                index.answered(ask, reply);
            }
            None if index.is_done() => break,
            None => return Err(Broke::Oracle("index machine hung".into())),
        }
    }

    let file = index.files_of(0)[0];
    if !wrong_token && !missing_creds {
        if *index.end(file) != FileEnd::Fetched {
            return Err(Broke::Oracle(format!("auth dropped: ended {:?}", index.end(file))));
        }
    } else {
        match index.end(file) {
            FileEnd::Failed(IndexWhy::Unauthorized(info)) => {
                let rendered = shown(info);
                if rendered.contains(&token_val) || rendered.contains("wrong_token_xyz") {
                    return Err(Broke::Oracle(format!("401 error leaked token: {rendered}")));
                }
                if info.registry_str() != "corp" {
                    return Err(Broke::Oracle(format!("401 missing registry name: {rendered}")));
                }
                if info.token_sent != wrong_token {
                    return Err(Broke::Oracle(format!("401 token_sent mismatch: {info:?}")));
                }
                if !rendered.contains("CARGO_REGISTRIES_CORP_TOKEN") {
                    return Err(Broke::Oracle(format!("401 missing credential source: {rendered}")));
                }
            }
            other => return Err(Broke::Oracle(format!("expected Unauthorized on 401, got {other:?}"))),
        }
    }
    Ok(())
}

/// The invariant: authenticated sparse-index batches attach `Authorization` whenever credentials
/// are required or configured for a private registry, redact secrets in Debug/errors, and surface
/// typed `IndexWhy::Unauthorized` naming the registry and credential source on HTTP 401.
#[test]
fn auth_required_sparse_index_attaches_authorization_and_catches_dropped_auth() {
    blaze_sim::check(Config::cases(200), |tape| index_auth_case(tape, IndexPlant::None));
    blaze_sim::control(
        Config::cases(200),
        IndexPlant::None,
        IndexPlant::DropAuth,
        "auth dropped",
        index_auth_case,
    );
}

// ---- blaze-sim: authenticated `.crate` tarball download via `drive::step` ----

struct PrivateCrateIo<'d> {
    expected_url: std::string::String,
    expected_token: std::string::String,
    archive: &'d [u8],
    store: BTreeMap<ContentId, std::vec::Vec<u8>>,
    wire: VecDeque<(Ask, Option<std::string::String>)>,
    last: Option<(u32, std::vec::Vec<u8>)>,
    peer_probes: u32,
    broke: Option<std::string::String>,
}

impl FetchIo for PrivateCrateIo<'_> {
    fn now(&self) -> u64 {
        0
    }
    fn lookup(&mut self, key: &ContentId) -> bool {
        self.store.contains_key(key)
    }
    fn put(&mut self, key: &ContentId, record: &[u8]) -> Result<(), StoreFailure> {
        self.store.insert(*key, record.to_vec());
        Ok(())
    }
    fn send(
        &mut self,
        ask: Ask,
        method: Method,
        url: &str,
        headers: &[(&str, &str)],
        _body: &[u8],
        _most: u64,
        _deadline_ns: u64,
    ) {
        if method != Method::Get || url != self.expected_url {
            self.broke.get_or_insert(format!("unexpected crate url: {url}, want {}", self.expected_url));
            return;
        }
        let auth = headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(AUTHORIZATION_HEADER))
            .map(|(_, v)| (*v).to_owned());
        self.wire.push_back((ask, auth));
    }
    fn wait(&mut self, _until_ns: Option<u64>) -> Woke<'_> {
        self.last = None;
        let Some((ask, sent_auth)) = self.wire.pop_front() else {
            return Woke::Due;
        };
        if sent_auth.as_deref() == Some(self.expected_token.as_str()) {
            let (_, body) = self.last.insert((ask.unit, self.archive.to_vec()));
            Woke::Answer { ask, reply: Reply::Body { status: 200, bytes: body.as_slice() } }
        } else {
            Woke::Answer { ask, reply: Reply::Body { status: 401, bytes: b"unauthorized" } }
        }
    }
    fn keep(&mut self, _unit: u32) {}
    fn reserve(
        &mut self,
        _unit: u32,
        _key: &ContentId,
        _room: u64,
        _write: &mut dyn FnMut(&[u8], Result<&mut [u8], StoreFailure>) -> Option<u64>,
    ) -> Reserved {
        Reserved::Abandoned
    }
    fn peer_probe(&mut self, _nonce: u64, _hashes: &[[u8; 32]]) {
        self.peer_probes += 1;
    }
}

fn crate_auth_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    PLANT.set(plant);
    let result = crate_auth_case_inner(tape);
    PLANT.set(Plant::None);
    result
}

fn crate_auth_case_inner(tape: &Tape) -> Result<(), Broke> {
    let a = alloc();
    let token_val = format!("crate_secret_{}", tape.below(10_000, "token"));
    let use_file = tape.one_in(2, "credentials.toml");
    let wrong_token = tape.one_in(4, "wrong_token");
    let auth_required = tape.one_in(2, "auth_required");

    let archive = archive_of("exp-verdict", "0.4.0", b"pub fn verdict() -> u32 { 7 }\n");
    let sha256 = blaze_sha256::digest(&archive);
    let (truth, _) = unpack::crate_record("exp-verdict", "0.4.0", sha256, &archive, &Limits::REAL.unpack, a)
        .map_err(|e| Broke::Oracle(shown(&e)))?;

    let dl = "https://registry.corp.example/dl/{lowerprefix}/{crate}-{version}.crate";
    let expected_url = "https://registry.corp.example/dl/ex/p-/exp-verdict-0.4.0.crate".to_owned();

    let actual_tok = if wrong_token { "bad_tok_999" } else { token_val.as_str() };
    let toml_text = format!("[registries.corp]\ntoken = \"{actual_tok}\"\n");
    let files = if use_file {
        CredentialsFiles { credentials_toml: Some(&toml_text), ..CredentialsFiles::default() }
    } else {
        CredentialsFiles::default()
    };
    let env_pairs = [("CARGO_REGISTRIES_CORP_TOKEN", actual_tok)];
    let env_slice: &[(&str, &str)] = if use_file { &[] } else { &env_pairs };
    let input = ResolveInput::new("corp", PRIVATE_INDEX, files);
    let outcome = resolve_credential(&input, &env_slice, &mut NoCredentialProcess, a)
        .map_err(|e| Broke::Oracle(shown(&e)))?;

    let units = [Unit::Crate {
        package: LockId(0),
        name: "exp-verdict",
        version: OwnString::from_str_in("0.4.0", a),
        sha256,
    }];
    let mut limits = Limits::REAL;
    limits.reserve_from = u64::MAX;
    limits.peer_race = true; // Verify authenticated crates are NEVER probed over LAN UDP!
    let mut machine = Machine::new(&units, limits, a);
    machine.set_crate_origin(0, CrateOrigin::from_outcome(PRIVATE_INDEX, dl, auth_required, outcome, a));

    let mut io = PrivateCrateIo {
        expected_url,
        expected_token: token_val.clone(),
        archive: &archive,
        store: BTreeMap::new(),
        wire: VecDeque::new(),
        last: None,
        peer_probes: 0,
        broke: None,
    };
    for _ in 0..200 {
        if machine.is_done() {
            break;
        }
        drive::step(&mut machine, &mut io, 1_000_000);
    }
    if let Some(err) = io.broke {
        return Err(Broke::Oracle(err));
    }
    if io.peer_probes != 0 {
        return Err(Broke::Oracle("private authenticated crate was broadcast in LAN PeerProbe".into()));
    }
    if !wrong_token {
        match machine.outcome(0) {
            Outcome::Fetched { .. } => {
                let stored = io.store.get(&units[0].key()).ok_or_else(|| Broke::Oracle("missing stored record".into()))?;
                if stored.as_slice() != truth.as_slice() {
                    return Err(Broke::Oracle("stored record differs from verified unpack".into()));
                }
            }
            other => return Err(Broke::Oracle(format!("auth dropped: crate fetch ended {other:?}"))),
        }
    } else {
        if !matches!(machine.outcome(0), Outcome::Failed(Why::Status { status: 401 })) {
            return Err(Broke::Oracle(format!("expected 401 failure, got {:?}", machine.outcome(0))));
        }
        let Some(info) = machine.unauthorized(0) else {
            return Err(Broke::Oracle("missing UnauthorizedInfo on 401".into()));
        };
        let msg = shown(info);
        if msg.contains(&token_val) || msg.contains("bad_tok_999") {
            return Err(Broke::Oracle(format!("crate 401 leaked token: {msg}")));
        }
        if info.registry_str() != "corp" || !info.token_sent {
            return Err(Broke::Oracle(format!("bad UnauthorizedInfo: {info:?}")));
        }
        let want_source = if use_file { "credentials.toml" } else { "CARGO_REGISTRIES_CORP_TOKEN" };
        if !msg.contains(want_source) {
            return Err(Broke::Oracle(format!("401 missing source `{want_source}`: {msg}")));
        }
        let _ = UnauthorizedInfo::new("corp", want_source, true);
    }
    Ok(())
}

/// The invariant: authenticated `.crate` downloads expand the registry's `dl` template, attach
/// `Authorization` via `drive::step` -> `FetchIo::send`, never broadcast private hashes to LAN
/// peers, store identical content-addressed records, and report secret-free `UnauthorizedInfo`
/// on HTTP 401.
#[test]
fn auth_required_crate_fetch_attaches_authorization_and_catches_dropped_auth() {
    blaze_sim::check(Config::cases(200), |tape| crate_auth_case(tape, Plant::None));
    blaze_sim::control(
        Config::cases(200),
        Plant::None,
        Plant::DropAuth,
        "auth dropped",
        crate_auth_case,
    );
}
