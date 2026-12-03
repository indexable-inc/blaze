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

use blaze_ids::ContentId;
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, FixedString, Full, SortedMap, String as OwnString, UnmanagedVec, Vec as OwnVec,
    VecDeque, with_brand,
};
use blaze_sim::{Broke, Config, Tape};
use blaze_tar::{Make, Writer};
use blaze_text::{Writes as _, text_in};

use crate::auth::{
    AUTHORIZATION_HEADER, AuthError, AuthToken, CredentialProcess, CredentialSource, CredentialsFiles,
    DEFAULT_REGISTRY_NAME, EnvLookup, EnvReadError, MAX_STDERR_SNIPPET_BYTES, NoCredentialProcess, NoEnv,
    PROVIDER_LIBSECRET, PROVIDER_MACOS_KEYCHAIN, PROVIDER_WINCRED, ProcessFailure, ProcessOutput, ResolveInput,
    ResolveOutcome, TokenRefused, UnauthorizedInfo, registry_env_var_in, registry_name_for_index, resolve_credential,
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

fn shown(value: &impl blaze_text::Show) -> OwnString<Alloc<'static>> {
    let mut out = OwnString::new_in(alloc());
    out.show(value);
    out
}

fn debugged<T>(value: &T) -> OwnString<Alloc<'static>> {
    let mut out = OwnString::new_in(alloc());
    out.debug(value);
    out
}

fn oracle(msg: &str) -> Broke {
    Broke::Oracle(msg.into())
}

const PRIVATE_INDEX: &str = "sparse+https://registry.corp.example/index/";
const SECRET_TOKEN: &str = "cio_super_secret_token_do_not_leak_9f8e7d6c";
const SUM: &str = "abababababababababababababababababababababababababababababababab";

struct ScriptedProcess {
    result: Result<(i32, OwnVec<u8, Alloc<'static>>, OwnString<Alloc<'static>>), ProcessFailure>,
    last_program: Option<OwnString<Alloc<'static>>>,
    last_args: OwnVec<OwnString<Alloc<'static>>, Alloc<'static>>,
    last_stdin: OwnVec<u8, Alloc<'static>>,
    last_env: OwnVec<(OwnString<Alloc<'static>>, OwnString<Alloc<'static>>), Alloc<'static>>,
    last_timeout_ms: u64,
}

impl ScriptedProcess {
    fn ok(stdout: &[u8]) -> Self {
        let a = alloc();
        let mut out = OwnVec::with_capacity_in(stdout.len(), a);
        out.extend_from_slice(stdout);
        Self {
            result: Ok((0, out, OwnString::new_in(a))),
            last_program: None,
            last_args: OwnVec::new_in(a),
            last_stdin: OwnVec::new_in(a),
            last_env: OwnVec::new_in(a),
            last_timeout_ms: 0,
        }
    }

    fn exit(code: i32, stdout: &[u8], stderr: &str) -> Self {
        let a = alloc();
        let mut out = OwnVec::with_capacity_in(stdout.len(), a);
        out.extend_from_slice(stdout);
        Self {
            result: Ok((code, out, OwnString::from_str_in(stderr, a))),
            last_program: None,
            last_args: OwnVec::new_in(a),
            last_stdin: OwnVec::new_in(a),
            last_env: OwnVec::new_in(a),
            last_timeout_ms: 0,
        }
    }

    fn fail(failure: ProcessFailure) -> Self {
        let a = alloc();
        Self {
            result: Err(failure),
            last_program: None,
            last_args: OwnVec::new_in(a),
            last_stdin: OwnVec::new_in(a),
            last_env: OwnVec::new_in(a),
            last_timeout_ms: 0,
        }
    }
}

impl CredentialProcess for ScriptedProcess {
    fn run<'id>(
        &mut self,
        program: &str,
        args: &[&str],
        stdin: &[u8],
        extra_env: &[(&str, &str)],
        timeout_ms: u64,
        max_output_bytes: usize,
        ba: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ProcessOutput<'id>, ProcessFailure> {
        let a = alloc();
        self.last_program = Some(OwnString::from_str_in(program, a));
        self.last_args.clear();
        for &s in args {
            self.last_args.push(OwnString::from_str_in(s, a));
        }
        self.last_stdin.clear();
        self.last_stdin.extend_from_slice(stdin);
        self.last_env.clear();
        for &(k, v) in extra_env {
            self.last_env.push((OwnString::from_str_in(k, a), OwnString::from_str_in(v, a)));
        }
        self.last_timeout_ms = timeout_ms;
        match &self.result {
            Ok((code, out_bytes, err_str)) => {
                if out_bytes.len() > max_output_bytes {
                    return Err(ProcessFailure::OutputTooLarge { most_bytes: max_output_bytes });
                }
                let mut stdout = UnmanagedVec::with_capacity_in(ba, out_bytes.len());
                stdout.extend_from_slice(ba, out_bytes.as_slice());
                let mut stderr = FixedString::<MAX_STDERR_SNIPPET_BYTES>::new();
                match stderr.try_push_str(err_str.as_str()) {
                    Ok(()) | Err(Full { value: _, cap: _ }) => {}
                }
                Ok(ProcessOutput { exit_code: *code, stdout, stderr })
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

fn archive_of(name: &str, version: &str, lib_rs: &[u8]) -> OwnVec<u8, Alloc<'static>> {
    let a = alloc();
    let mut tar = OwnVec::new_in(a);
    let mut w = Writer::new();
    let folder = text_in(a, |o| o.str(name).str("-").str(version));
    w.entry(folder.as_str(), Make::Dir, &[], &mut tar).expect("dir");
    let manifest_path = text_in(a, |o| o.str(folder.as_str()).str("/Cargo.toml"));
    let manifest_body = text_in(a, |o| {
        o.str("[package]\nname = \"").str(name).str("\"\nversion = \"").str(version).str("\"\n")
    });
    w.entry(manifest_path.as_str(), Make::File { exec: false }, manifest_body.as_bytes(), &mut tar).expect("manifest");
    let lib_path = text_in(a, |o| o.str(folder.as_str()).str("/src/lib.rs"));
    w.entry(lib_path.as_str(), Make::File { exec: false }, lib_rs, &mut tar).expect("lib");
    w.finish(&mut tar).expect("tar end");
    let mut gz = OwnVec::new_in(a);
    blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, a, &mut gz).expect("gzip");
    gz
}

#[test]
fn token_redaction_and_store_key_invariance() {
    let a = alloc();
    let token = AuthToken::new_in(SECRET_TOKEN, a).expect("valid token");
    assert_eq!(token.as_header_value(), SECRET_TOKEN);
    assert_eq!(token.len(), SECRET_TOKEN.len());
    assert!(!token.is_empty());

    // DebugForm and Show ALWAYS print `<redacted>`.
    assert_eq!(debugged(&token).as_str(), "<redacted>");
    assert_eq!(shown(&token).as_str(), "<redacted>");
    assert!(!debugged(&token).as_str().contains(SECRET_TOKEN));

    // Token validation refuses empty, oversized, and header-injection control chars.
    assert_eq!(AuthToken::new_in("", a), Err(TokenRefused::Empty));
    assert_eq!(AuthToken::new_in("tok\r\nX-Evil: 1", a), Err(TokenRefused::ControlChar));
    assert_eq!(AuthToken::new_in("tok\n", a), Err(TokenRefused::ControlChar));
    assert_eq!(AuthToken::new_in("tok\0", a), Err(TokenRefused::ControlChar));
    let mut huge = OwnString::with_capacity_in(crate::auth::MAX_TOKEN_BYTES + 1, a);
    for _ in 0..=crate::auth::MAX_TOKEN_BYTES {
        huge.push('x');
    }
    assert!(matches!(AuthToken::new_in(huge.as_str(), a), Err(TokenRefused::TooLong { .. })));

    // ProcessOutput DebugForm redacts stdout.
    with_brand(|brand| {
        let ba = BrandedAlloc::new(a, brand);
        let mut raw_out = UnmanagedVec::new();
        raw_out.extend_from_slice(&ba, SECRET_TOKEN.as_bytes());
        let po = ProcessOutput { exit_code: 0, stdout: raw_out, stderr: FixedString::new() };
        let po_dbg = debugged(&po);
        assert!(
            po_dbg.as_str().contains("<redacted>"),
            "ProcessOutput debug must redact stdout: {}",
            po_dbg.as_str()
        );
        assert!(
            !po_dbg.as_str().contains(SECRET_TOKEN),
            "ProcessOutput debug leaked token: {}",
            po_dbg.as_str()
        );
        po.drop_with(&ba);
    });

    // ResolvedCredential, IndexEffect::Http, and fetch::Effect::Http DebugForm never leak token bytes.
    let input = ResolveInput::new("my-corp", PRIVATE_INDEX, CredentialsFiles::default());
    let env: &[(&str, &str)] = &[("CARGO_REGISTRIES_MY_CORP_TOKEN", SECRET_TOKEN)];
    let outcome = resolve_credential(&input, &env, &mut NoCredentialProcess, a).expect("resolve");
    let dbg_outcome = debugged(&outcome);
    assert!(dbg_outcome.as_str().contains("<redacted>"), "outcome debug: {}", dbg_outcome.as_str());
    assert!(
        !dbg_outcome.as_str().contains(SECRET_TOKEN),
        "outcome debug leaked token: {}",
        dbg_outcome.as_str()
    );

    let auth = IndexAuth::from_outcome(outcome, true, a);
    let asks = [IndexAsk { name: "exp-verdict", kind: QueryKind::Exact }];
    let mut index = Index::with_auth(PRIVATE_INDEX, &asks, Update::Check, Limits::REAL, IndexLimits::REAL, auth, a)
        .expect("index");
    let read_eff = index.poll(0).expect("read");
    let IndexEffect::Read { file } = read_eff else { panic!("expected Read") };
    index.read(file, None);
    let http_eff = index.poll(0).expect("http");
    let http_dbg = debugged(&http_eff);
    assert!(
        http_dbg.as_str().contains("<redacted>"),
        "IndexEffect::Http debug must redact: {}",
        http_dbg.as_str()
    );
    assert!(
        !http_dbg.as_str().contains(SECRET_TOKEN),
        "IndexEffect::Http debug leaked token: {}",
        http_dbg.as_str()
    );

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

    // Fetch Machine Effect::Http DebugForm never leaks token bytes.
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
    let fetch_dbg = debugged(&fetch_http);
    assert!(
        fetch_dbg.as_str().contains("<redacted>"),
        "fetch Effect::Http debug must redact: {}",
        fetch_dbg.as_str()
    );
    assert!(
        !fetch_dbg.as_str().contains(SECRET_TOKEN),
        "fetch Effect::Http debug leaked token: {}",
        fetch_dbg.as_str()
    );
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
    assert_eq!(cred.source, CredentialSource::env_var("CARGO_REGISTRIES_MY_PRIVATE_TOKEN"));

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
        let cfg = text_in(a, |o| {
            o.str("[registries.corp-reg]\ncredential-provider = \"").str(provider).str("\"\n")
        });
        let files = CredentialsFiles { project_config_toml: Some(cfg.as_str()), ..CredentialsFiles::default() };
        let input = ResolveInput::new("corp-reg", PRIVATE_INDEX, files);
        let err = resolve_credential(&input, &NoEnv, &mut NoCredentialProcess, a).expect_err("must refuse keychain");
        let msg = shown(&err);
        assert!(
            matches!(&err, AuthError::UnportedProvider { provider: p, .. } if p.as_str() == provider),
            "expected UnportedProvider({provider}), got {}",
            msg.as_str()
        );
        assert!(msg.as_str().contains(provider), "error must name provider `{provider}`: {}", msg.as_str());
        assert!(
            msg.as_str().contains("CARGO_REGISTRIES_CORP_REG_TOKEN"),
            "error must point to env var: {}",
            msg.as_str()
        );
        assert!(
            msg.as_str().contains("credentials.toml"),
            "error must point to credentials.toml: {}",
            msg.as_str()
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
    assert!(
        !msg.as_str().contains("secret_never_echo"),
        "malformed toml error must never echo token: {}",
        msg.as_str()
    );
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
    assert_eq!(runner.last_args.len(), 1);
    assert_eq!(runner.last_args[0].as_str(), "--read");
    assert!(
        runner
            .last_env
            .iter()
            .any(|(k, v)| k.as_str() == "CARGO_REGISTRY_INDEX_URL" && v.as_str() == PRIVATE_INDEX)
    );

    // 2. Non-zero exit is refused loudly without leaking stdout.
    let mut failing = ScriptedProcess::exit(42, SECRET_TOKEN.as_bytes(), "vault locked");
    let err = resolve_credential(&input, &NoEnv, &mut failing, a).expect_err("non-zero refused");
    let msg = shown(&err);
    assert!(matches!(err, AuthError::ProcessExitedNonZero { exit_code: 42, .. }));
    assert!(msg.as_str().contains("42") && msg.as_str().contains("vault locked"), "msg: {}", msg.as_str());
    assert!(
        !msg.as_str().contains(SECRET_TOKEN),
        "non-zero error must never leak stdout: {}",
        msg.as_str()
    );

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
    assert_eq!(proc_runner.last_args.len(), 3);
    assert_eq!(proc_runner.last_args[0].as_str(), "--env");
    assert_eq!(proc_runner.last_args[1].as_str(), "prod");
    assert_eq!(proc_runner.last_args[2].as_str(), "--cargo-plugin");
    let stdin_str = core::str::from_utf8(proc_runner.last_stdin.as_slice()).expect("utf8 stdin");
    assert!(stdin_str.contains("\"v\":1") && stdin_str.contains(PRIVATE_INDEX) && stdin_str.contains("\"kind\":\"get\""));

    // 5. External credential-process `ok: false` refused loudly naming errors, never leaking token.
    let rej_json = text_in(a, |o| {
        o.str(r#"{"v":1,"ok":false,"errors":["token expired"],"token":""#).str(SECRET_TOKEN).str(r#""}"#)
    });
    let mut rej_runner = ScriptedProcess::ok(rej_json.as_bytes());
    let err = resolve_credential(&proc_input, &NoEnv, &mut rej_runner, a).expect_err("ok:false refused");
    let msg = shown(&err);
    assert!(matches!(err, AuthError::CredentialProcessProtocol { .. }));
    assert!(msg.as_str().contains("token expired"), "msg: {}", msg.as_str());
    assert!(!msg.as_str().contains(SECRET_TOKEN), "protocol error leaked token: {}", msg.as_str());
}

#[test]
fn plan_with_registries_includes_configured_sparse_registry_and_skips_others() {
    let a = alloc();
    let lock_src = text_in(a, |o| {
        o.str("version = 4\n\n[[package]]\nname = \"priv-crate\"\nversion = \"0.3.0\"\nsource = \"")
            .str(PRIVATE_INDEX)
            .str("\"\nchecksum = \"")
            .str(SUM)
            .str("\"\n\n[[package]]\nname = \"unconfigured-crate\"\nversion = \"0.1.0\"\nsource = \"sparse+https://other.example/index/\"\nchecksum = \"")
            .str(SUM)
            .str("\"\n")
    });
    let lock = Lock::read(lock_src.as_bytes(), a).expect("lock");
    with_brand(|brand| {
        let ba = BrandedAlloc::new(a, brand);
        let planned = plan_with_registries(&lock, &[PRIVATE_INDEX], a, &ba).expect("plan");
        assert_eq!(planned.plan.units.len(), 1);
        assert_eq!(planned.unit_registries.len(), 1);
        assert_eq!(planned.unit_registries[0], Some("https://registry.corp.example/index/"));
        assert_eq!(planned.plan.skipped.len(), 1);
        assert!(matches!(planned.plan.skipped[0], Skip::OtherRegistry { name: "unconfigured-crate", .. }));
        planned.drop_with(&ba);
    });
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
    let token_val = text_in(a, |o| o.str("tok_").int(tape.below(10_000, "token id")));
    let auth_required = tape.one_in(2, "auth_required");
    let wrong_token = tape.one_in(4, "wrong_token");
    let missing_creds = !wrong_token && tape.one_in(4, "missing_creds");

    let cfg_json = text_in(a, |o| {
        o.str(r#"{"dl":"https://registry.corp.example/dl/{crate}/{version}/download","auth-required":"#)
            .bool(auth_required)
            .str("}")
    });
    let cfg = config_in(cfg_json.as_bytes(), a).map_err(|e| oracle(shown(&e).as_str()))?;
    if cfg.auth_required != auth_required {
        return Err(oracle("config.json auth-required mismatch"));
    }

    let env_val = if wrong_token { "wrong_token_xyz" } else { token_val.as_str() };
    let env_pairs: [(&str, &str); 1] = [("CARGO_REGISTRIES_CORP_TOKEN", env_val)];
    let env_slice: &[(&str, &str)] = if missing_creds { &[] } else { &env_pairs };
    let input = ResolveInput::new("corp", PRIVATE_INDEX, CredentialsFiles::default());
    let outcome = resolve_credential(&input, &env_slice, &mut NoCredentialProcess, a)
        .map_err(|e| oracle(shown(&e).as_str()))?;
    let auth = IndexAuth::from_outcome(outcome, cfg.auth_required, a);

    let asks = [IndexAsk { name: "exp-verdict", kind: QueryKind::Exact }];
    let mut index = Index::with_auth(PRIVATE_INDEX, &asks, Update::Check, Limits::REAL, IndexLimits::REAL, auth, a)
        .map_err(|e| oracle(shown(&e).as_str()))?;

    let line = text_in(a, |o| {
        o.str(r#"{"name":"exp-verdict","vers":"1.0.0","deps":[],"cksum":""#)
            .str(SUM)
            .str(r#"","features":{},"yanked":false}"#)
    });
    let mut now = 0u64;
    let mut pending = OwnVec::new_in(a);
    for _ in 0..500 {
        match index.poll(now) {
            Some(IndexEffect::Read { file }) => index.read(file, None),
            Some(effect @ IndexEffect::Http { .. }) => {
                // Redaction oracle: DebugForm must NEVER leak the secret token.
                let dbg = debugged(&effect);
                if dbg.as_str().contains(token_val.as_str()) || dbg.as_str().contains("wrong_token_xyz") {
                    let msg = text_in(a, |o| o.str("secret leaked in IndexEffect Debug: ").str(dbg.as_str()));
                    return Err(oracle(msg.as_str()));
                }
                let IndexEffect::Http { ask, authorization, .. } = effect else { unreachable!() };
                let sent = authorization.map(|t| OwnString::from_str_in(t.as_header_value(), a));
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
            None => return Err(oracle("index machine hung")),
        }
    }

    let file = index.files_of(0)[0];
    if !wrong_token && !missing_creds {
        if *index.end(file) != FileEnd::Fetched {
            let msg = text_in(a, |o| o.str("auth dropped: ended ").debug(index.end(file)));
            return Err(oracle(msg.as_str()));
        }
    } else {
        match index.end(file) {
            FileEnd::Failed(IndexWhy::Unauthorized(info)) => {
                let rendered = shown(info);
                if rendered.as_str().contains(token_val.as_str()) || rendered.as_str().contains("wrong_token_xyz") {
                    let msg = text_in(a, |o| o.str("401 error leaked token: ").str(rendered.as_str()));
                    return Err(oracle(msg.as_str()));
                }
                if info.registry_str() != "corp" {
                    let msg = text_in(a, |o| o.str("401 missing registry name: ").str(rendered.as_str()));
                    return Err(oracle(msg.as_str()));
                }
                if info.token_sent != wrong_token {
                    let msg = text_in(a, |o| o.str("401 token_sent mismatch: ").debug(info));
                    return Err(oracle(msg.as_str()));
                }
                if !rendered.as_str().contains("CARGO_REGISTRIES_CORP_TOKEN") {
                    let msg = text_in(a, |o| o.str("401 missing credential source: ").str(rendered.as_str()));
                    return Err(oracle(msg.as_str()));
                }
            }
            other => {
                let msg = text_in(a, |o| o.str("expected Unauthorized on 401, got ").debug(other));
                return Err(oracle(msg.as_str()));
            }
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
}

#[test]
fn the_oracle_catches_dropped_sparse_index_authorization() {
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
    alloc: Alloc<'static>,
    expected_url: OwnString<Alloc<'static>>,
    expected_token: OwnString<Alloc<'static>>,
    archive: &'d [u8],
    store: SortedMap<ContentId, OwnVec<u8, Alloc<'static>>, Alloc<'static>>,
    wire: VecDeque<(Ask, Option<OwnString<Alloc<'static>>>), Alloc<'static>>,
    last: Option<(u32, OwnVec<u8, Alloc<'static>>)>,
    peer_probes: u32,
    broke: Option<OwnString<Alloc<'static>>>,
}

impl FetchIo for PrivateCrateIo<'_> {
    fn now(&self) -> u64 {
        0
    }
    fn lookup(&mut self, key: &ContentId) -> bool {
        self.store.contains_key(key)
    }
    fn put(&mut self, key: &ContentId, record: &[u8]) -> Result<(), StoreFailure> {
        let mut copy = OwnVec::with_capacity_in(record.len(), self.alloc);
        copy.extend_from_slice(record);
        self.store.insert(*key, copy);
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
        if method != Method::Get || url != self.expected_url.as_str() {
            let msg = text_in(self.alloc, |o| {
                o.str("unexpected crate url: ").str(url).str(", want ").str(self.expected_url.as_str())
            });
            self.broke.get_or_insert(msg);
            return;
        }
        let auth = headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(AUTHORIZATION_HEADER))
            .map(|(_, v)| OwnString::from_str_in(v, self.alloc));
        self.wire.push_back((ask, auth));
    }
    fn wait(&mut self, _until_ns: Option<u64>) -> Woke<'_> {
        self.last = None;
        let Some((ask, sent_auth)) = self.wire.pop_front() else {
            return Woke::Due;
        };
        if sent_auth.as_deref() == Some(self.expected_token.as_str()) {
            let mut copy = OwnVec::with_capacity_in(self.archive.len(), self.alloc);
            copy.extend_from_slice(self.archive);
            let (_, body) = self.last.insert((ask.unit, copy));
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
    let token_val = text_in(a, |o| o.str("crate_secret_").int(tape.below(10_000, "token")));
    let use_file = tape.one_in(2, "credentials.toml");
    let wrong_token = tape.one_in(4, "wrong_token");
    let auth_required = tape.one_in(2, "auth_required");

    let archive = archive_of("exp-verdict", "0.4.0", b"pub fn verdict() -> u32 { 7 }\n");
    let sha256 = blaze_sha256::digest(archive.as_slice());
    let (truth, _) = unpack::crate_record("exp-verdict", "0.4.0", sha256, archive.as_slice(), &Limits::REAL.unpack, a)
        .map_err(|e| oracle(shown(&e).as_str()))?;

    let dl = "https://registry.corp.example/dl/{lowerprefix}/{crate}-{version}.crate";
    let expected_url = OwnString::from_str_in("https://registry.corp.example/dl/ex/p-/exp-verdict-0.4.0.crate", a);

    let actual_tok = if wrong_token { "bad_tok_999" } else { token_val.as_str() };
    let toml_text = text_in(a, |o| o.str("[registries.corp]\ntoken = \"").str(actual_tok).str("\"\n"));
    let files = if use_file {
        CredentialsFiles { credentials_toml: Some(toml_text.as_str()), ..CredentialsFiles::default() }
    } else {
        CredentialsFiles::default()
    };
    let env_pairs = [("CARGO_REGISTRIES_CORP_TOKEN", actual_tok)];
    let env_slice: &[(&str, &str)] = if use_file { &[] } else { &env_pairs };
    let input = ResolveInput::new("corp", PRIVATE_INDEX, files);
    let outcome = resolve_credential(&input, &env_slice, &mut NoCredentialProcess, a)
        .map_err(|e| oracle(shown(&e).as_str()))?;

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
        alloc: a,
        expected_url,
        expected_token: OwnString::from_str_in(token_val.as_str(), a),
        archive: archive.as_slice(),
        store: SortedMap::new_in(a),
        wire: VecDeque::new_in(a),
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
        return Err(oracle(err.as_str()));
    }
    if io.peer_probes != 0 {
        return Err(oracle("private authenticated crate was broadcast in LAN PeerProbe"));
    }
    if !wrong_token {
        match machine.outcome(0) {
            Outcome::Fetched { .. } => {
                let stored = io.store.get(&units[0].key()).ok_or_else(|| oracle("missing stored record"))?;
                if stored.as_slice() != truth.as_slice() {
                    return Err(oracle("stored record differs from verified unpack"));
                }
            }
            other => {
                let msg = text_in(a, |o| o.str("auth dropped: crate fetch ended ").debug(other));
                return Err(oracle(msg.as_str()));
            }
        }
    } else {
        if !matches!(machine.outcome(0), Outcome::Failed(Why::Status { status: 401 })) {
            let msg = text_in(a, |o| o.str("expected 401 failure, got ").debug(machine.outcome(0)));
            return Err(oracle(msg.as_str()));
        }
        let Some(info) = machine.unauthorized(0) else {
            return Err(oracle("missing UnauthorizedInfo on 401"));
        };
        let msg = shown(info);
        if msg.as_str().contains(token_val.as_str()) || msg.as_str().contains("bad_tok_999") {
            let err = text_in(a, |o| o.str("crate 401 leaked token: ").str(msg.as_str()));
            return Err(oracle(err.as_str()));
        }
        if info.registry_str() != "corp" || !info.token_sent {
            let err = text_in(a, |o| o.str("bad UnauthorizedInfo: ").debug(info));
            return Err(oracle(err.as_str()));
        }
        let want_source = if use_file { "credentials.toml" } else { "CARGO_REGISTRIES_CORP_TOKEN" };
        if !msg.as_str().contains(want_source) {
            let err = text_in(a, |o| o.str("401 missing source `").str(want_source).str("`: ").str(msg.as_str()));
            return Err(oracle(err.as_str()));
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
}

#[test]
fn the_oracle_catches_dropped_crate_fetch_authorization() {
    blaze_sim::control(
        Config::cases(200),
        Plant::None,
        Plant::DropAuth,
        "auth dropped",
        crate_auth_case,
    );
}
