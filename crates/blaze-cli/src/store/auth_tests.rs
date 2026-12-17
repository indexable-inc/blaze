use core::time::Duration;
use std::sync::Arc;

use blaze_fetch::delta_sync::{
    DeltaSyncLimits, IbltMessage, RatelessSketch, RibbonFilter, decode_iblt_message,
    encode_iblt_message,
};
use blaze_fetch::remote_cas::{
    BatchItemStatus, BatchRespItem, MAX_BATCH_PAYLOAD_BYTES, VerifiedRemoteRecord,
    decode_pull_batch_req, encode_pull_batch_resp,
};
use blaze_own::testing::{Counting, TestHeap, heap as test_heap};
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard};
use bstd::args::ArgList;
use bstd::env::Vars;
use bstd::io::{Io, Limits, NativeWorld, SimWorld};
use bstd::mem::TASK_FRAME;

use super::Home;
use blaze_fetch::remote_cas::RemoteCasError;
use blaze_own::fixed::FixedString;
use blaze_text::{Show, Writes};
use blaze_tool_rt::auth::{
    AuthError, OrgCodeDbAuth, REDACTED, clear_auth_json, load_auth_json, resolve_opt_in_code_db_auth,
    save_auth_json,
};
use blaze_tool_rt::auth::endpoint::RemoteCasClientError;
use crate::store::remote_cas_client::{
    LocalCasRecordSink, RemoteCasClient, RemoteCasTransport, with_remote_cas_session,
};

const SENTINEL_TOKEN: &str = "blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c";

fn must_ok<#[blaze::linear] T, E: Show>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => {
            let mut message = FixedString::<256>::new();
            let _ = message.show(&error);
            panic!("{context}: {}", message.as_str());
        }
    }
}

fn native_home(tag: &str, seed: u64, extra_env: &[(&str, &str)]) -> (std::path::PathBuf, Io) {
    let base = std::env::temp_dir().join(std::format!(
        "blaze-auth-cmd-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&base);
    let start = base.join("proj");
    let home = base.join("home");
    std::fs::create_dir_all(&start).expect("start");
    std::fs::create_dir_all(&home).expect("home");
    let mut vars: std::vec::Vec<(std::string::String, std::string::String)> =
        std::vec![(std::string::String::from("HOME"), home.to_string_lossy().into_owned())];
    for &(k, v) in extra_env {
        vars.push((std::string::String::from(k), std::string::String::from(v)));
    }
    let io = Io::native(NativeWorld {
        root: &start,
        threads: 1,
        env: Vars::given(vars),
        args: ArgList::given(std::vec::Vec::new()),
        host_name: Arc::from(""),
        seed: Some(seed),
        above: 0,
        limits: Limits::USUAL,
    })
    .expect("native world");
    (base, io)
}

struct RecordingAuthTransport {
    get_calls: u32,
    post_reconcile_calls: u32,
    post_batch_calls: u32,
    last_get_url: FixedString<256>,
    last_get_auth: FixedString<256>,
    last_reconcile_url: FixedString<256>,
    last_reconcile_auth: FixedString<256>,
    last_batch_auth: FixedString<256>,
    ribbon_wire: std::vec::Vec<u8>,
    remote_key: [u8; 32],
    remote_payload: &'static [u8],
}

impl RecordingAuthTransport {
    fn new(ribbon_wire: std::vec::Vec<u8>, remote_key: [u8; 32], remote_payload: &'static [u8]) -> Self {
        Self {
            get_calls: 0,
            post_reconcile_calls: 0,
            post_batch_calls: 0,
            last_get_url: FixedString::new(),
            last_get_auth: FixedString::new(),
            last_reconcile_url: FixedString::new(),
            last_reconcile_auth: FixedString::new(),
            last_batch_auth: FixedString::new(),
            ribbon_wire,
            remote_key,
            remote_payload,
        }
    }
}

impl RemoteCasTransport for RecordingAuthTransport {
    fn get_bytes(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        _max_bytes: u64,
        out_buf: &mut blaze_own::cap::Vec<u8>,
    ) -> Result<bool, RemoteCasClientError> using alloc: blaze_own::Alloc<'_> {
        self.get_calls = self.get_calls.saturating_add(1);
        self.last_get_url = FixedString::new();
        let _ = self.last_get_url.try_push_str(url);
        self.last_get_auth = FixedString::new();
        if let Some(auth) = auth_header {
            let _ = self.last_get_auth.try_push_str(auth);
        }
        if self.ribbon_wire.is_empty() {
            return Ok(false);
        }
        out_buf
            .try_extend_from_slice(self.ribbon_wire.as_slice())
            .map_err(|_| RemoteCasClientError::AllocFailure)?;
        Ok(true)
    }

    fn post_batch(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        req_body: &[u8],
        _max_resp_bytes: u64,
        out_buf: &mut blaze_own::cap::Vec<u8>,
    ) -> Result<(), RemoteCasClientError> using alloc: blaze_own::Alloc<'_> {
        if url.ends_with("/reconcile") {
            self.post_reconcile_calls = self.post_reconcile_calls.saturating_add(1);
            self.last_reconcile_url = FixedString::new();
            let _ = self.last_reconcile_url.try_push_str(url);
            self.last_reconcile_auth = FixedString::new();
            if let Some(auth) = auth_header {
                let _ = self.last_reconcile_auth.try_push_str(auth);
            }
            let req = LinearGuard::new(
                decode_iblt_message(req_body, DeltaSyncLimits::SHIPPED)
                    .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                move |m: IbltMessage| m.drop_with(alloc),
            );
            let IbltMessage::ReconcileReq(client) = &*req else {
                return Err(RemoteCasClientError::TransportFailed);
            };
            let seed = client.seed();
            let count = u32::try_from(client.symbols().len()).unwrap_or(0);
            let server = LinearGuard::new(
                RatelessSketch::from_keys(&[self.remote_key], 0, count, seed)
                    .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                move |s: RatelessSketch| s.drop_with(alloc),
            );
            let diff = LinearGuard::new(
                server
                    .subtract(client)
                    .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                move |s: RatelessSketch| s.drop_with(alloc),
            );
            let outcome = diff
                .peel()
                .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?;
            let msg = LinearGuard::new(
                IbltMessage::ReconcileResp { seed, outcome },
                move |m: IbltMessage| m.drop_with(alloc),
            );
            let wire = LinearGuard::new(
                encode_iblt_message(&msg)
                    .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                move |v: blaze_own::cap::Vec<u8>| v.drop_with(alloc),
            );
            return out_buf.try_extend_from_slice(wire.as_slice())
                .map_err(|_| RemoteCasClientError::AllocFailure);
        }

        self.post_batch_calls = self.post_batch_calls.saturating_add(1);
        self.last_batch_auth = FixedString::new();
        if let Some(auth) = auth_header {
            let _ = self.last_batch_auth.try_push_str(auth);
        }
        let req = decode_pull_batch_req(req_body).map_err(RemoteCasClientError::Cas)?;
        let mut items = std::vec::Vec::new();
        for i in 0..req.len() {
            if let Some(key) = req.key(i) {
                if key == self.remote_key {
                    items.push(BatchRespItem {
                        key,
                        status: BatchItemStatus::Found,
                        signature_verified: false,
                        payload: self.remote_payload,
                    });
                } else {
                    items.push(BatchRespItem {
                        key,
                        status: BatchItemStatus::Missing,
                        signature_verified: false,
                        payload: &[],
                    });
                }
            }
        }
        let resp = LinearGuard::new(
            encode_pull_batch_resp(items.as_slice(), MAX_BATCH_PAYLOAD_BYTES)
                .map_err(RemoteCasClientError::Cas)?,
            move |v: blaze_own::cap::Vec<u8>| v.drop_with(alloc),
        );
        out_buf.try_extend_from_slice(resp.as_slice())
            .map_err(|_| RemoteCasClientError::AllocFailure)
    }
}

struct SingleRecordSink {
    stored: Option<([u8; 32], std::vec::Vec<u8>)>,
}

impl LocalCasRecordSink for SingleRecordSink {
    fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
        Ok(self.stored.as_ref().is_some_and(|(k, _)| k == key))
    }

    fn put_verified_record(
        &mut self,
        verified: &VerifiedRemoteRecord<'_>,
    ) -> Result<(), RemoteCasClientError> {
        self.stored = Some((*verified.key(), verified.payload().to_vec()));
        Ok(())
    }

    fn read_record(
        &self,
        key: &[u8; 32],
        out: &mut blaze_own::cap::Vec<u8>,
    ) -> Result<bool, RemoteCasClientError> using alloc: blaze_own::Alloc<'_> {
        if let Some((_, bytes)) = self.stored.as_ref().filter(|(k, _)| k == key) {
            out.try_extend_from_slice(bytes.as_slice())
                .map_err(|_| RemoteCasClientError::AllocFailure)?;
            return Ok(true);
        }
        Ok(false)
    }
}

#[test]
fn logged_out_default_makes_zero_network_calls() {
    let (base, io) = native_home("logged-out", 11, &[]);
    let cx = bstd::test::expect_ok(io.cx(Duration::from_secs(30), TASK_FRAME));
    let fs = bstd::test::expect_ok(io.need_fs());
    let env = io.env();
    let frame = cx.frame();
    bstd::test::expect_ok(with_remote_cas_session(&cx, &fs, env.as_ref(), None, false, frame, test_heap(), |session| {
        assert!(session.is_none(), "logged-out session must be None");
        Ok(())
    }));

    // The session owns its native transport. Exercise the injectable client with
    // the same resolver and a public opt-in control to prove the recorder is live.
    for (endpoint, expected_gets) in [(None, 0), (Some("https://cdn.pkg.ix.dev/pub/v1"), 1)] {
        let mut transport = RecordingAuthTransport::new(std::vec::Vec::new(), [0; 32], b"");
        let resolved = bstd::test::expect_ok(resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), endpoint, frame));
        if let Some(remote) = resolved {
            assert!(remote.bearer_token.is_none());
            BrandedAlloc::scope(&TestHeap, |alloc| {
                let mut client = LinearGuard::new(
                    must_ok(RemoteCasClient::start(remote.endpoint, false, alloc), "client start"),
                    |c| c.free(alloc),
                );
                assert!(!must_ok(client.prefetch_boot_ribbon(&mut transport, None, 0, alloc), "absent ribbon"));
            });
        }
        assert_eq!(transport.get_calls, expected_gets);
        assert_eq!(transport.post_reconcile_calls, 0);
        assert_eq!(transport.post_batch_calls, 0);
    }
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn logged_in_attaches_bearer_auth_on_ribbon_and_iblt_without_leaking_secret() {
    let (base, io) = native_home("logged-in", 22, &[]);
    let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("cx");
    let fs = io.need_fs().expect("fs");
    let env = io.env();
    let mut rng = io.need_rng().expect("rng");
    let frame = cx.frame();

    let auth = OrgCodeDbAuth::new("https://pkg.ix.dev/orgs/acme", "acme", SENTINEL_TOKEN)
        .expect("valid auth");

    // Secret token MUST never appear in Debug, Display, Show, DebugForm, or error output.
    let dbg_auth = std::format!("{auth:?}");
    let disp_auth = std::format!("{auth}");
    let dbg_tok = std::format!("{:?}", auth.token());
    let disp_tok = std::format!("{}", auth.token());
    let mut show_buf = FixedString::<256>::new();
    let _ = show_buf.show(&auth);
    let mut tok_show_buf = FixedString::<64>::new();
    let _ = tok_show_buf.show(auth.token());
    let err_msg = std::format!("{}", AuthError::InvalidToken);
    for surface in [
        dbg_auth.as_str(),
        disp_auth.as_str(),
        dbg_tok.as_str(),
        disp_tok.as_str(),
        show_buf.as_str(),
        tok_show_buf.as_str(),
        err_msg.as_str(),
    ] {
        assert!(!surface.contains("SECRET_DO_NOT_LEAK"), "secret leaked into {surface}");
        assert!(!surface.contains("blz_tok_"), "token prefix leaked into {surface}");
    }
    assert!(disp_auth.contains(REDACTED));
    assert_eq!(disp_tok, REDACTED);

    // Save via canonical 0600 store and resolve via opt-in resolver.
    let home = Home::of_env(&cx, &fs, env.as_ref()).expect("home");
    save_auth_json(&cx, home.dir(), &auth, &mut rng, &frame).expect("save auth");
    let resolved = resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), None, &frame)
        .expect("resolve logged-in")
        .expect("expected resolved auth");
    let token = resolved.bearer_token.as_ref().expect("bearer token");
    let auth_hdr = must_ok(token.authorization_header(), "auth header");
    assert_eq!(
        auth_hdr.as_str(),
        "Authorization: Bearer blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c"
    );

    // Drive BLZRIB01 prefetch + BLZIBL01 1-RTT reconciliation + BLZBAT01 batch pull with resolved bearer token.
    let payload: &'static [u8] = b"org-private-code-db-record-v1";
    let remote_key = blaze_ids::b3::hash(payload);
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let erased = Erased::new(alloc.alloc());
        let ribbon_wire = with alloc = erased.handle() {
            let filter = must_ok(RibbonFilter::from_keys(&[remote_key]), "ribbon");
            let wire = must_ok(filter.encode(), "encode ribbon");
            let copied = wire.as_slice().to_vec();
            wire.drop_with(alloc);
            filter.free();
            copied
        };
        let mut transport = RecordingAuthTransport::new(ribbon_wire, remote_key, payload);
        let mut sink = SingleRecordSink { stored: None };
        let mut client = LinearGuard::new(
            must_ok(RemoteCasClient::start(resolved.endpoint, false, alloc), "client start"),
            |c| c.free(alloc),
        );
        assert!(must_ok(
            client.prefetch_boot_ribbon(&mut transport, Some(auth_hdr.as_str()), 0, alloc),
            "ribbon prefetch",
        ));
        let pulled = must_ok(
            client.reconcile_catalog_1rtt(
                &mut transport,
                &mut sink,
                Some(auth_hdr.as_str()),
                &[],
                7,
                64,
                1,
                alloc,
            ),
            "iblt reconcile",
        );
        assert_eq!(pulled.private_batch_hits, 1);
        assert_eq!(transport.get_calls, 1);
        assert_eq!(transport.post_reconcile_calls, 1);
        assert_eq!(transport.post_batch_calls, 1);
        assert_eq!(transport.last_get_url.as_str(), "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon");
        assert_eq!(transport.last_get_auth.as_str(), auth_hdr.as_str());
        assert_eq!(
            transport.last_reconcile_url.as_str(),
            "https://pkg.ix.dev/orgs/acme/v1/cas/reconcile"
        );
        assert_eq!(transport.last_reconcile_auth.as_str(), auth_hdr.as_str());
        assert_eq!(transport.last_batch_auth.as_str(), auth_hdr.as_str());
        assert!(must_ok(sink.contains(&remote_key), "contains"));
    });
    counting.assert_empty();
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn credential_storage_enforces_strict_0600_and_clean_logout() {
    let (base, io) = native_home("mode-0600", 44, &[]);
    let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("cx");
    let fs = io.need_fs().expect("fs");
    let env = io.env();
    let mut rng = io.need_rng().expect("rng");
    let frame = cx.frame();

    let home = Home::of_env(&cx, &fs, env.as_ref()).expect("home");
    let auth = OrgCodeDbAuth::new("https://pkg.ix.dev/orgs/acme", "acme", SENTINEL_TOKEN)
        .expect("valid auth");
    save_auth_json(&cx, home.dir(), &auth, &mut rng, &frame).expect("save 0600 auth.json");

    let auth_file = base.join("home").join(blaze_paths::home::AUTH_JSON);
    let meta = std::fs::metadata(&auth_file).expect("auth.json exists");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(meta.permissions().mode() & 0o777, 0o600, "auth.json must be strictly 0600");

        // Widening permissions to 0644 MUST be refused loudly on reload.
        std::fs::set_permissions(&auth_file, std::fs::Permissions::from_mode(0o644))
            .expect("open credential file permissions for the refusal test");
        let err = load_auth_json(&cx, home.dir(), &frame).unwrap_err();
        assert!(matches!(err, AuthError::OpenMode { mode: 0o644 }), "expected OpenMode, got {err:?}");

        // Restoring 0600 allows clean reload.
        std::fs::set_permissions(&auth_file, std::fs::Permissions::from_mode(0o600))
            .expect("restore private credential file permissions");
    }

    let reloaded = load_auth_json(&cx, home.dir(), &frame)
        .expect("reload 0600 auth.json")
        .expect("present");
    assert!(reloaded.endpoint == auth.endpoint, "stored endpoint changed");
    assert_eq!(
        must_ok(reloaded.token().authorization_header(), "auth header").as_str(),
        "Authorization: Bearer blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c"
    );

    // Logout removes auth.json cleanly and returns to 0-network logged-out default.
    assert!(clear_auth_json(&cx, home.dir()).expect("clear auth"));
    assert!(!clear_auth_json(&cx, home.dir()).expect("idempotent clear"));
    assert!(load_auth_json(&cx, home.dir(), &frame).expect("after logout").is_none());
    assert!(
        resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), None, &frame)
            .expect("resolved after logout")
            .is_none()
    );
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn query_credentials_do_not_opt_local_builds_into_remote_cas() {
    const ENDPOINT: &str = "https://pkg.ix.dev/orgs/acme";
    for saved in [false, true] {
        let mut world = SimWorld::new(2, Limits::USUAL);
        if saved {
            world.env.push(("HOME".into(), "/home".into()));
        } else {
            world.env.push(("BLAZE_CODE_DB_URL".into(), ENDPOINT.into()));
            world.env.push(("BLAZE_TOKEN".into(), SENTINEL_TOKEN.into()));
        }
        let io = Io::simulated(world);
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("fs");
        let env = io.env();
        if saved {
            let auth = OrgCodeDbAuth::new(ENDPOINT, "acme", SENTINEL_TOKEN).expect("credentials");
            let home = Home::of_env(&cx, &fs, env.as_ref()).expect("home");
            let mut rng = io.need_rng().expect("rng");
            save_auth_json(&cx, home.dir(), &auth, &mut rng, cx.frame()).expect("save credentials");
        }
        with_remote_cas_session(
            &cx, &fs, env.as_ref(), None, false, cx.frame(), test_heap(), |session| {
                assert!(session.is_none(), "query credentials must not opt local builds into remote CAS");
                Ok(())
            },
        )
        .expect("local build cache mode");
    }
}
