//! Thin native network & stdio drivers for `bgit` server AND client modes over `blaze-git::wire`.
//!
//! - **Server**:
//!   - [`serve_http`]: Smart HTTP/1.1 server speaking Git Protocol v2 (`upload-pack`) and v1
//!     (`receive-pack`). Compatible directly with `git clone`, `git fetch`, `git push`, `git ls-remote`.
//!   - [`serve_stdio`]: Bidirectional stdio transport (`upload-pack` v2 or `receive-pack` v1).
//! - **Client (Fastest GitHub & Git wire transports)**:
//!   - **HTTPS / TLS 1.3 + HTTP/2 (`blaze-h2`, ALPN `h2`) + persistent Keep-Alive** speaking Git
//!     Protocol v2 (`Git-Protocol: version=2`, `thin-pack`, `ofs-delta`, `--depth`, `--filter=blob:none`).
//!   - **Native SSH (`git@github.com:org/repo.git` & `ssh://...`)** speaking Git Protocol v2
//!     (`GIT_PROTOCOL=version=2`) over a single persistent stdio session.
//!   - **Plain HTTP/1.1** (`http://...`) for local `bgit serve --http` / LAN servers.

use std::{
    io::{self, Read as _, Write},
    net::{TcpListener, TcpStream},
    path::Path,
};

use blaze_git::{
    guarded::{Scratch, Text},
    pack_write::PackWriteOpts,
    storage::{ObjectStore, RefStore, RefTarget, RefUpdate, ZERO_OID},
    wire::{
        HttpParse, ReceivePackServer, RemoteRef, Transport, UploadPackServer, WireClient,
        WireLimits, handle_smart_http, parse_http_request,
    },
};
use blaze_git_fetch::{Kind as ObjectKind, Lines, Oid, Pkt, store::Commit};
use blaze_own::Alloc;
use bstd::safety::ScopeGuard;

use crate::{
    error::{BgitError, GitOp, git_err},
    disk::{BgitDiskStore, open_or_infect, worktree_target},
    remote_transport::{
        RemoteUrl, Replay, SOCKET_TIMEOUT, SmartHttpSession, SshSession, parse_remote_url,
        read_pkt_request, read_transfer, remote_label,
    },
};

/// Serves `repo_root` (`.bgit`, auto-infecting `.git` if needed) over Git Smart HTTP on `bind_addr`.
pub(crate) fn serve_http<'a>(bind_addr: &str, repo_root: &Path, alloc: Alloc<'a>) -> io::Result<()> {
    let mut store = open_or_infect(repo_root, alloc)?;
    let listener = TcpListener::bind(bind_addr)?;
    let local = listener.local_addr()?;
    writeln!(io::stdout(), "bgit-http listening on http://{local}/repo.git (objects={})", store.object_count())?;
    io::stdout().flush()?;

    for stream in listener.incoming() {
        let mut stream = match stream {
            Ok(s) => s,
            Err(e) => {
                writeln!(io::stderr(), "accept error: {e}")?;
                continue;
            }
        };
        if let Err(e) = handle_http_conn(&mut stream, &mut store, alloc) {
            writeln!(io::stderr(), "request error: {e}")?;
        }
    }
    Ok(())
}

fn handle_http_conn<'a>(
    stream: &mut TcpStream,
    store: &mut BgitDiskStore<'a>,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    stream.set_read_timeout(Some(SOCKET_TIMEOUT))?;
    stream.set_write_timeout(Some(SOCKET_TIMEOUT))?;
    let mut buf = Scratch::new_in(alloc);
    let mut chunk = [0u8; 16_384];
    let req = loop {
        let parsed = with alloc = alloc { parse_http_request(&buf, 256 << 20) };
        match parsed {
            Ok(HttpParse::Complete { req, .. }) => break req,
            Ok(HttpParse::Incomplete) => {
                let n = stream.read(&mut chunk)?;
                if n == 0 && buf.is_empty() {
                    return Ok(());
                }
                if n == 0 {
                    return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "incomplete HTTP request"));
                }
                let bytes = chunk.get(..n).ok_or_else(|| io::Error::other("invalid HTTP read count"))?;
                if buf.len().saturating_add(bytes.len()) > (256 << 20) + (64 << 20) {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "HTTP request exceeds wire limit"));
                }
                with alloc = alloc {
                    buf.extend_from_slice(bytes);
                }
            }
            Err(e) => {
                let msg = "HTTP/1.1 400 Bad Request\r\nContent-Length: 12\r\nConnection: close\r\n\r\nbad request\n";
                stream.write_all(msg.as_bytes()).map_err(|cause| {
                    io::Error::new(cause.kind(), format!("bad HTTP request ({e}), writing error response: {cause}"))
                })?;
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{e}")));
            }
        }
    };

    let mut resp = Scratch::new_in(alloc);
    with alloc = alloc {
        handle_smart_http(&req, store, WireLimits::SHIPPED, PackWriteOpts::FAST, &mut resp)
            .map_err(|e| io::Error::other(format!("{e}")))?;
    }

    // Persist any received objects & ref updates atomically before sending HTTP 200!
    store.flush()?;
    let mut synced = Ok(());
    let target = req.target.as_str();
    let path = target.split_once('?').map_or(target, |(path, _)| path);
    if req.method.as_str() == "POST" && path.ends_with("/git-receive-pack") {
        if let Some(repo_dir) = store.bgit_dir.parent() {
            let mut out = io::stdout();
            let mut err = io::stderr();
            let mut streams = crate::IoStreams { out: &mut out, err: &mut err };
            synced = crate::worktree_driver::sync_all_worktrees(
                repo_dir,
                None,
                false,
                false,
                false,
                alloc,
                &mut streams,
            );
        }
    }
    stream.write_all(&resp)?;
    stream.flush()?;
    synced
}

/// Serves `upload-pack` (Protocol v2) or `receive-pack` (v1) over stdin/stdout.
pub(crate) fn serve_stdio<'a>(service: &str, repo_root: &Path, alloc: Alloc<'a>) -> io::Result<()> {
    let mut store = open_or_infect(repo_root, alloc)?;
    let mut stdin = io::stdin().lock();
    let mut stdout = io::stdout().lock();

    match service {
        "upload-pack" | "git-upload-pack" => {
            let mut advert = Scratch::new_in(alloc);
            UploadPackServer::advertise(Transport::Stream, alloc, &mut advert)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            stdout.write_all(&advert)?;
            stdout.flush()?;

            // Read pkt-line requests in a loop until client closes or sends flush.
            loop {
                let Some(req_bytes) = read_pkt_request(&mut stdin, alloc)? else {
                    break;
                };
                if req_bytes.as_slice() == b"0000" {
                    break;
                }
                let mut resp = Scratch::new_in(alloc);
                UploadPackServer::handle_request(
                    &req_bytes,
                    &store,
                    WireLimits::SHIPPED,
                    PackWriteOpts::FAST,
                    alloc,
                    &mut resp,
                )
                .map_err(|e| io::Error::other(format!("{e}")))?;
                stdout.write_all(&resp)?;
                stdout.flush()?;
            }
            Ok(())
        }
        "receive-pack" | "git-receive-pack" => {
            let mut advert = Scratch::new_in(alloc);
            ReceivePackServer::advertise(Transport::Stream, &store, alloc, &mut advert)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            stdout.write_all(&advert)?;
            stdout.flush()?;

            let req_all = read_transfer(&mut stdin, alloc)?;
            if req_all.is_empty() || req_all.as_slice() == b"0000" {
                return Ok(());
            }
            let mut resp = Scratch::new_in(alloc);
            let handled = ReceivePackServer::handle_push(
                &req_all,
                &mut store,
                WireLimits::SHIPPED,
                alloc,
                &mut resp,
            )
            .map_err(|e| io::Error::other(format!("{e}")))?;
            // The client gets git's one-line `unpack error ...` report; the server's log gets
            // the typed cause.
            if let Some(e) = handled.unpack_error {
                writeln!(io::stderr(), "bgit receive-pack: pushed pack refused: {e}")?;
            }
            store.flush()?;
            let mut out_sink = io::sink();
            let mut err_sink = io::stderr();
            let mut streams = crate::IoStreams { out: &mut out_sink, err: &mut err_sink };
            let synced = crate::worktree_driver::sync_all_worktrees(
                repo_root,
                None,
                false,
                false,
                false,
                alloc,
                &mut streams,
            );
            // The refs are already updated, so the client is told what happened to them first;
            // a worktree that failed to follow is then this command's error.
            stdout.write_all(&resp)?;
            stdout.flush()?;
            synced
        }
        other => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("unknown stdio service `{other}` (use upload-pack or receive-pack)"),
        )),
    }
}

// ---------------------------------------------------------------------------
// Unified Protocol v2 Client (`https://` HTTP/2+TLS1.3, `http://`, `ssh://`/`git@`)
// ---------------------------------------------------------------------------

/// Options for shallow (`--depth N`) and partial (`--filter=blob:none`) Git Protocol v2 fetches.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct FetchParams<'f> {
    pub depth: Option<u32>,
    pub filter: Option<&'f str>,
}

enum UploadPackClient<'a> {
    Http(SmartHttpSession<'a>),
    Ssh(SshSession),
}

impl<'a> UploadPackClient<'a> {
    fn open(url: &str, alloc: Alloc<'a>) -> io::Result<Self> {
        match parse_remote_url(url)? {
            RemoteUrl::Http(target) => {
                // GitHub (`github.com`) natively accepts direct Protocol v2 `POST /git-upload-pack`
                // with `Git-Protocol: version=2` without a preliminary `GET /info/refs` round trip,
                // saving a full network RTT on every `ls-remote`, `clone`, `fetch`, and `pull`!
                let skip_info_refs = target.tls && target.host.eq_ignore_ascii_case("github.com");
                let mut sess = SmartHttpSession::new(target, alloc)?;
                if !skip_info_refs {
                    let advert = sess.exchange(
                        "GET",
                        "/info/refs?service=git-upload-pack",
                        None,
                        true,
                        b"",
                        Replay::Idempotent,
                    )?;
                    blaze_git_fetch::check_advertisement(&advert).map_err(|e| {
                        io::Error::new(io::ErrorKind::InvalidData, format!("bad v2 advert: {e:?}"))
                    })?;
                }
                Ok(UploadPackClient::Http(sess))
            }
            RemoteUrl::Ssh(target) => {
                let mut ssh = SshSession::connect(&target, "git-upload-pack", true)?;
                let result = ssh.read_pkt_until_flush(alloc).and_then(|advert| {
                    blaze_git_fetch::check_advertisement(&advert).map_err(|e| {
                        io::Error::new(io::ErrorKind::InvalidData, format!("bad ssh v2 advert: {e:?}"))
                    })
                });
                if let Err(e) = result {
                    if let Err(close) = ssh.finish(false) {
                        return Err(io::Error::new(e.kind(), format!("{e} (closing SSH: {close})")));
                    }
                    return Err(e);
                }
                Ok(UploadPackClient::Ssh(ssh))
            }
        }
    }

    fn proto_label(&self) -> &'static str {
        match self {
            UploadPackClient::Http(s) => s.proto_label(),
            UploadPackClient::Ssh(_) => "ssh+git-v2",
        }
    }

    /// Requests replayed on a fresh HTTP connection; an SSH session never replays.
    fn reconnects(&self) -> u32 {
        match self {
            UploadPackClient::Http(s) => s.reconnects(),
            UploadPackClient::Ssh(_) => 0,
        }
    }

    // `upload-pack` requests (`ls-refs`, `fetch`) only read the remote, so they are
    // `Replay::Idempotent`.
    fn ls_refs(&mut self, prefixes: &[&str], alloc: Alloc<'a>) -> io::Result<Scratch<'a, RemoteRef<'a>>> {
        let mut req = Scratch::new_in(alloc);
        WireClient::encode_ls_refs(prefixes, alloc, &mut req)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        let resp = match self {
            UploadPackClient::Http(sess) => sess.exchange(
                "POST",
                "/git-upload-pack",
                Some("application/x-git-upload-pack-request"),
                true,
                &req,
                Replay::Idempotent,
            )?,
            UploadPackClient::Ssh(ssh) => {
                ssh.write_all(&req)?;
                ssh.read_pkt_until_flush(alloc)?
            }
        };
        with alloc = alloc { WireClient::parse_ls_refs(&resp) }
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("ls-refs parse: {e}")))
    }

    fn fetch_into_store(
        &mut self,
        tips: &[Oid],
        haves: &[Oid],
        params: FetchParams<'_>,
        clone_shallow: Option<&Path>,
        store: &mut BgitDiskStore<'a>,
        alloc: Alloc<'a>,
    ) -> io::Result<u32> {
        // An index hit alone does not verify a tip. The store checks the object
        // digest on read, both for local tips and for the objects just unpacked.
        let mut buf = Scratch::new_in(alloc);
        let mut wants = Scratch::new_in(alloc);
        for oid in tips {
            let kind = with alloc = alloc { store.read_object_into(oid, &mut buf) }
                .map_err(git_err(GitOp::ReadObject(*oid)))?;
            if kind.is_none() {
                wants.push_in(*oid);
            }
        }
        if wants.is_empty() {
            return Ok(0);
        }
        let mut fetch_req = Scratch::new_in(alloc);
        // Use `thin-pack` when we already have base objects (`!haves.is_empty()`), or always on
        // remote fetches? `unpack_pack_into_store` resolves OFS/REF deltas against `store`, so
        // `thin-pack` works whenever `haves` exist in `store`!
        let thin_pack = !haves.is_empty();
        WireClient::encode_fetch_with_opts(
            &wants,
            haves,
            params.depth,
            params.filter,
            thin_pack,
            alloc,
            &mut fetch_req,
        )
        .map_err(|e| io::Error::other(format!("{e}")))?;
        let resp = match self {
            UploadPackClient::Http(sess) => sess.exchange(
                "POST",
                "/git-upload-pack",
                Some("application/x-git-upload-pack-request"),
                true,
                &fetch_req,
                Replay::Idempotent,
            )?,
            UploadPackClient::Ssh(ssh) => {
                ssh.write_all(&fetch_req)?;
                ssh.read_pkt_until_flush(alloc)?
            }
        };
        let stats = WireClient::parse_fetch_and_unpack(&resp, store, WireLimits::SHIPPED, alloc)
            .map_err(|e| io::Error::other(format!("fetch unpack: {e}")))?;
        // A valid PACK checksum proves the transfer was intact, not that the remote
        // actually supplied the tips that we are about to publish.
        for oid in &wants {
            let kind = with alloc = alloc { store.read_object_into(oid, &mut buf) }
                .map_err(git_err(GitOp::ReadObject(*oid)))?;
            if kind.is_none() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("fetch omitted requested object {oid}")));
            }
        }
        if let Some(path) = clone_shallow {
            // parse_fetch_and_unpack validated section order and every shallow OID.
            // Only inspect the headers, never the binary pack or progress messages.
            let mut lines = Lines::new(&resp);
            let mut boundaries = Scratch::new_in(alloc);
            loop {
                let pkt = lines.expect_line().map_err(|e| {
                    io::Error::new(io::ErrorKind::InvalidData, format!("clone shallow-info: {e:?}"))
                })?;
                match pkt {
                    Pkt::Data(payload) => {
                        let line = payload.strip_suffix(b"\n").unwrap_or(payload);
                        if line == b"packfile" {
                            break;
                        }
                        if let Some(hex) = line.strip_prefix(b"shallow ") {
                            if boundaries.len().saturating_add(hex.len()) >= 64 << 20 {
                                return Err(io::Error::new(io::ErrorKind::InvalidData, "shallow file exceeds 64 MiB"));
                            }
                            with alloc = alloc {
                                boundaries.extend_from_slice(hex);
                                boundaries.push(b'\n');
                            }
                        }
                    }
                    Pkt::Delim => {}
                    Pkt::Flush | Pkt::End => return Err(io::Error::new(
                        io::ErrorKind::InvalidData, "clone response ended before packfile",
                    )),
                }
            }
            if !boundaries.is_empty() {
                crate::disk::write_file_atomic(path, &boundaries)?;
            }
        }
        Ok(stats.objects_unpacked)
    }

    fn close(self) -> io::Result<()> {
        match self {
            UploadPackClient::Http(_) => Ok(()),
            UploadPackClient::Ssh(ssh) => ssh.finish(true),
        }
    }
}

/// Close unfinished sessions on every exit. Normal completion closes explicitly
/// before publishing refs or reporting a successful push.
fn with_session<S, T>(
    session: S,
    service: &str,
    close: impl FnOnce(S) -> io::Result<()>,
    run: impl FnOnce(&mut Option<S>) -> io::Result<T>,
) -> io::Result<T> {
    let mut cleanup = Ok(());
    let result = {
        let mut guard = ScopeGuard::new(Some(session), |pending| {
            if let Some(session) = pending {
                cleanup = close(session);
            }
        });
        run(&mut guard)
    };
    match (result, cleanup) {
        (result, Ok(())) => result,
        (Ok(_), Err(close)) => Err(close),
        (Err(primary), Err(close)) => {
            if let Err(report) = writeln!(io::stderr(), "bgit: closing failed {service} session: {close}") {
                let context = io::Error::new(primary.kind(), format!(
                    "{primary} (closing failed {service} session: {close}, writing stderr: {report})"
                ));
                return Err(crate::error::with_cause(context, primary));
            }
            Err(primary)
        }
    }
}

/// Lists remote refs over Git Protocol v2 (`https://` HTTP/2+TLS1.3, `http://`, `ssh://`/`git@`).
pub(crate) fn remote_ls_remote<'a>(
    url: &str,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<()> {
    let client = UploadPackClient::open(url, alloc)?;
    with_session(client, "upload-pack", UploadPackClient::close, |client| {
        let session = client.as_mut().ok_or_else(|| io::Error::other("upload-pack session closed"))?;
        let refs = session.ls_refs(&[], alloc)?;
        for r in &refs {
            match r.oid {
                Some(oid) => writeln!(out, "{oid}\t{}", r.name.as_str())?,
                None => writeln!(out, "unborn\t{}", r.name.as_str())?,
            }
        }
        if let Some(c) = client.take() {
            c.close()?;
        }
        Ok(())
    })
}

pub(crate) fn validate_clone_destination(dest: &Path) -> io::Result<()> {
    for component in dest.components() {
        let invalid = match component {
            std::path::Component::Normal(name) => !crate::valid_path(name.as_encoded_bytes()),
            // Explicit host destinations can name a sibling. check_dir below
            // verifies every prefix before traversing a parent component.
            std::path::Component::ParentDir |
            std::path::Component::Prefix(_) | std::path::Component::RootDir | std::path::Component::CurDir => false,
        };
        if invalid {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid destination {}", dest.display())));
        }
    }
    crate::check_dir(dest).map_err(|cause| io::Error::new(io::ErrorKind::InvalidInput, cause))
}

/// Clones a remote Git repository via Protocol v2 (HTTP/2+TLS 1.3 or SSH) into a native `.bgit`
/// store (and optionally checks out the working tree; pass `checkout = false` for lazy `--vfs`).
pub(crate) fn remote_clone<'a>(
    url: &str,
    dest_dir: &Path,
    checkout: bool,
    params: FetchParams<'_>,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<()> {
    validate_clone_destination(dest_dir)?;
    if dest_dir.try_exists()? && std::fs::read_dir(dest_dir)?.next().transpose()?.is_some() {
        return Err(io::Error::new(io::ErrorKind::AlreadyExists, format!("clone destination {} is not empty", dest_dir.display())));
    }
    let client = UploadPackClient::open(url, alloc)?;
    with_session(client, "upload-pack", UploadPackClient::close, |client| {
        // On shallow/filtered clones from GitHub repos, fetch only HEAD + heads (skipping thousands
        // of `refs/pull/*` refs) and default to single-branch on `--depth` (matching `git clone --depth`)!
        let prefixes: &[&str] = if params.depth.is_some() {
            &["HEAD", "refs/heads/"]
        } else if params.filter.is_some() {
            &["HEAD", "refs/heads/", "refs/tags/"]
        } else {
            &[]
        };
        let session = client.as_mut().ok_or_else(|| io::Error::other("upload-pack session closed"))?;
        let remote_refs = session.ls_refs(prefixes, alloc)?;
        let proto = session.proto_label();

        let mut head_sym = None;
        let mut head_oid: Option<Oid> = None;
        for r in &remote_refs {
            let name = r.name.as_str();
            if name == "HEAD" {
                head_oid = r.oid;
                head_sym = r.symref_target.as_deref();
            }
        }
        let wants = if params.depth.is_some() {
            // Only HEAD will be fetched. Never publish a different advertised branch tip.
            if remote_refs.iter().any(|r| Some(r.name.as_str()) == head_sym && r.oid != head_oid) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "shallow clone branch disagrees with HEAD"));
            }
            Scratch::from_slice_in(head_oid.as_slice(), alloc)
        } else {
            // Skip GitHub's internal pull-request refs on clone.
            let tips = remote_refs.iter().filter(|r| !r.name.starts_with("refs/pull/")).filter_map(|r| r.oid);
            with alloc = alloc { WireClient::unique_tips(tips) }
                .map_err(|e| io::Error::other(format!("clone tips: {e}")))?
        };

        let mut store = BgitDiskStore::init(dest_dir, alloc)?;
        let shallow = params.depth.map(|_| store.bgit_dir.join("shallow"));
        let unpacked_count = session.fetch_into_store(&wants, &[], params, shallow.as_deref(), &mut store, alloc)?;
        let reconnects = session.reconnects();
        if let Some(c) = client.take() {
            c.close()?;
        }

        // Apply local branch/tag refs & HEAD, plus `refs/remotes/origin/*` tracking refs!
        let mut updates = Scratch::new_in(alloc);
        for r in &remote_refs {
            let name = r.name.as_str();
            if name == "HEAD" || name.starts_with("refs/pull/") {
                continue;
            }
            if params.depth.is_some() && head_sym != Some(name) {
                continue;
            }
            let Some(oid) = r.oid else {
                continue;
            };
            updates.push_in(RefUpdate {
                name: Text::from_str_in(name, alloc),
                old: None,
                new: oid,
            });
            if let Some(branch) = name.strip_prefix("refs/heads/") {
                let remote_ref = format!("refs/remotes/origin/{branch}");
                updates.push_in(RefUpdate {
                    name: Text::from_str_in(&remote_ref, alloc),
                    old: None,
                    new: oid,
                });
            }
        }
        crate::disk::apply_ref_updates_all(&mut store, &updates, alloc)?;
        if let Some(sym) = head_sym {
            store
                .write_head(&RefTarget::Symbolic(Text::from_str_in(sym, alloc)))
                .map_err(|e| io::Error::other(format!("{e}")))?;
        } else if let Some(oid) = head_oid {
            store
                .write_head(&RefTarget::Direct(oid))
                .map_err(|e| io::Error::other(format!("{e}")))?;
        }
        store.flush()?;

        // Materialize HEAD commit tree & populate `.bgit/index` unless `--vfs` or `--filter=blob:none`.
        let mut checked_out = 0u32;
        let is_blobless = params.filter.is_some_and(|f| f.contains("blob:none"));
        if let Some(tip) = head_oid.filter(|_| checkout && !is_blobless) {
            let mut buf = Scratch::new_in(alloc);
            let kind = with alloc = alloc { store.read_object_into(&tip, &mut buf) }
                .map_err(git_err(GitOp::ReadObject(tip)))?;
            // HEAD of a fresh clone names a commit: anything else is a broken remote, not "no checkout".
            if kind != Some(ObjectKind::Commit) {
                return Err(BgitError::WrongObject { oid: tip, want: ObjectKind::Commit, got: kind }.into());
            }
            let c = Commit::parse(&buf)
                .map_err(|(at, why)| io::Error::from(BgitError::CommitParse { oid: tip, at, why }))?;
            let flat = crate::index_io::flatten_tree(&store, c.tree, alloc)?;
            for (path, &(mode, oid)) in &flat {
                let dst = worktree_target(dest_dir, path)?;
                if mode == 0o160000 {
                    // A gitlink names a commit in a separate repository.
                    crate::disk::ensure_directory(&dst)?;
                    continue;
                }
                with alloc = alloc {
                    crate::index_io::write_blob_to_worktree(&store, &dst, mode, oid, &mut buf)
                }?;
                checked_out = checked_out.checked_add(1)
                    .ok_or_else(|| io::Error::other("checkout count overflow"))?;
            }
            let idx = crate::index_io::index_from_flat_tree(dest_dir, &flat);
            crate::index_io::write_index(dest_dir, &idx)?;
        }

        // Record `origin` URL in `.bgit/config` so `bgit fetch` / `bgit pull` / `bgit push` work immediately.
        let cfg_path = crate::index_io::GitConfig::config_path_for(dest_dir)?;
        let mut cfg = crate::index_io::GitConfig::load_file(&cfg_path, alloc)?;
        cfg.set("remote.origin.url", url)?;
        cfg.save_file(&cfg_path)?;

        writeln!(
            out,
            "cloned {} into {} (proto={}{}, objects={}, refs={}, files={})",
            remote_label(url),
            dest_dir.display(),
            proto,
            ReconnectsNote(reconnects),
            unpacked_count,
            remote_refs.len(),
            checked_out
        )?;
        Ok(())
    })
}

/// Fetches refs and missing objects over Protocol v2 (HTTP/2+TLS 1.3 or SSH) into `repo_root`,
/// updating `refs/remotes/<remote_name>/*` and mirroring to sibling `.git` if present.
pub(crate) fn remote_fetch<'a>(
    url: &str,
    remote_name: &str,
    repo_root: &Path,
    params: FetchParams<'_>,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<u32> {
    let client = UploadPackClient::open(url, alloc)?;
    with_session(client, "upload-pack", UploadPackClient::close, |client| {
        let session = client.as_mut().ok_or_else(|| io::Error::other("upload-pack session closed"))?;
        let remote_refs = session.ls_refs(&["refs/heads/", "refs/tags/"], alloc)?;
        let proto = session.proto_label();

        let mut store = open_or_infect(repo_root, alloc)?;
        let mut local_refs = Scratch::new_in(alloc);
        with alloc = alloc { store.list_refs_into("refs/", &mut local_refs) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        let haves = with alloc = alloc {
            WireClient::unique_tips(local_refs.iter().filter_map(|lr| match &lr.target {
                RefTarget::Direct(oid) => Some(*oid),
                RefTarget::Symbolic(_) => None,
            }))
        }.map_err(|e| io::Error::other(format!("local tips: {e}")))?;
        let wants = with alloc = alloc {
            WireClient::unique_tips(remote_refs.iter().filter_map(|r| r.oid))
        }.map_err(|e| io::Error::other(format!("remote tips: {e}")))?;

        let unpacked_count = session.fetch_into_store(&wants, &haves, params, None, &mut store, alloc)?;
        let reconnects = session.reconnects();
        if let Some(c) = client.take() {
            c.close()?;
        }

        let mut updates = Scratch::new_in(alloc);
        for r in &remote_refs {
            let Some(oid) = r.oid else {
                continue;
            };
            let local_ref = if let Some(branch) = r.name.as_str().strip_prefix("refs/heads/") {
                format!("refs/remotes/{remote_name}/{branch}")
            } else if r.name.as_str().starts_with("refs/tags/") {
                r.name.as_str().to_owned()
            } else {
                continue;
            };
            updates.push_in(RefUpdate {
                name: Text::from_str_in(&local_ref, alloc),
                old: None,
                new: oid,
            });
        }
        crate::disk::apply_ref_updates_all(&mut store, &updates, alloc)?;

        crate::disk::mirror_overlay_objects_to_git(&store, repo_root, alloc)?;
        store.flush()?;
        for update in &updates {
            crate::disk::mirror_ref_to_git(repo_root, update.name.as_str(), update.new)?;
        }

        writeln!(
            out,
            "From {} (proto={proto}{})\n * fetched {unpacked_count} object(s), updated {} ref(s)",
            remote_label(url),
            ReconnectsNote(reconnects),
            updates.len()
        )?;
        Ok(unpacked_count)
    })
}

/// `, reconnects=N` when idempotent requests were replayed on a fresh connection, so a flaky
/// remote shows in the summary line; empty when none were.
struct ReconnectsNote(u32);

impl core::fmt::Display for ReconnectsNote {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if self.0 == 0 { Ok(()) } else { write!(f, ", reconnects={}", self.0) }
    }
}

/// Pushes a local ref from `repo_root` to a remote over HTTP/2+TLS 1.3, HTTP/1.1, or SSH (`git-receive-pack`).
pub(crate) fn remote_push<'a>(
    url: &str,
    repo_root: &Path,
    ref_name: &str,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<()> {
    let store = open_or_infect(repo_root, alloc)?;
    let full_ref = if ref_name.starts_with("refs/") {
        ref_name.to_string()
    } else {
        format!("refs/heads/{ref_name}")
    };
    let local_oid = store
        .resolve_ref(&full_ref)
        .map_err(|e| io::Error::other(format!("{e}")))?
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, format!("local ref `{full_ref}` not found")))?;

    match parse_remote_url(url)? {
        RemoteUrl::Http(target) => {
            let mut sess = SmartHttpSession::new(target, alloc)?;
            let advert_bytes = sess.exchange(
                "GET",
                "/info/refs?service=git-receive-pack",
                None,
                false,
                b"",
                Replay::Idempotent,
            )?;
            let advert = with alloc = alloc { WireClient::parse_receive_pack_advert(&advert_bytes) }
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;

            let remote_old = advert
                .refs
                .iter()
                .find(|r| r.name.as_str() == full_ref)
                .and_then(|r| r.oid)
                .unwrap_or(ZERO_OID);
            if remote_old == local_oid {
                writeln!(out, "Everything up-to-date ({full_ref} @ {local_oid})")?;
                return Ok(());
            }

            let updates = [RefUpdate {
                name: Text::from_str_in(&full_ref, alloc),
                old: Some(remote_old),
                new: local_oid,
            }];
            let mut push_req = Scratch::new_in(alloc);
            WireClient::encode_push_request(
                &store,
                &advert,
                &updates,
                true,
                WireLimits::SHIPPED,
                PackWriteOpts::FAST,
                alloc,
                &mut push_req,
            )
            .map_err(|e| io::Error::other(format!("encode push: {e}")))?;

            let push_resp = sess.exchange(
                "POST",
                "/git-receive-pack",
                Some("application/x-git-receive-pack-request"),
                false,
                &push_req,
                // A push changes the remote: sending it twice could apply it twice.
                Replay::Never,
            )?;
            report_push_result(&push_resp, advert.sideband_64k, &full_ref, remote_old, local_oid, alloc, out)
        }
        RemoteUrl::Ssh(target) => {
            let ssh = SshSession::connect(&target, "git-receive-pack", false)?;
            with_session(ssh, "receive-pack", |s| s.finish(false), |ssh| {
                let session = ssh.as_mut().ok_or_else(|| io::Error::other("SSH session closed"))?;
                let advert_bytes = session.read_pkt_until_flush(alloc)?;
                let advert = with alloc = alloc { WireClient::parse_receive_pack_advert(&advert_bytes) }
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;

                let remote_old = advert
                    .refs
                    .iter()
                    .find(|r| r.name.as_str() == full_ref)
                    .and_then(|r| r.oid)
                    .unwrap_or(ZERO_OID);
                if remote_old == local_oid {
                    if let Some(s) = ssh.take() {
                        s.finish(true)?;
                    }
                    writeln!(out, "Everything up-to-date ({full_ref} @ {local_oid})")?;
                    return Ok(());
                }

                let updates = [RefUpdate {
                    name: Text::from_str_in(&full_ref, alloc),
                    old: Some(remote_old),
                    new: local_oid,
                }];
                let mut push_req = Scratch::new_in(alloc);
                WireClient::encode_push_request(
                    &store,
                    &advert,
                    &updates,
                    true,
                    WireLimits::SHIPPED,
                    PackWriteOpts::FAST,
                    alloc,
                    &mut push_req,
                )
                .map_err(|e| io::Error::other(format!("encode push: {e}")))?;

                session.write_all(&push_req)?;
                let push_resp = session.read_to_end(alloc)?;
                if let Some(s) = ssh.take() {
                    s.finish(false)?;
                }
                report_push_result(&push_resp, advert.sideband_64k, &full_ref, remote_old, local_oid, alloc, out)
            })
        }
    }
}

fn report_push_result<'a>(
    push_resp: &[u8],
    sideband_64k: bool,
    expected_ref: &str,
    remote_old: Oid,
    local_oid: Oid,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<()> {
    let report = with alloc = alloc { WireClient::parse_push_response(push_resp, sideband_64k) }
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
    if !report.unpack_ok {
        return Err(io::Error::other(format!(
            "remote unpack failed: {}",
            report.unpack_message.as_str()
        )));
    }
    if report.refs.len() != 1 || report.refs.first().map(|r| r.name.as_str()) != Some(expected_ref) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("expected a single push status for {expected_ref}"),
        ));
    }
    for r in &report.refs {
        if r.ok {
            writeln!(out, "ok {} ({remote_old} -> {local_oid})", r.name.as_str())?;
        } else {
            return Err(io::Error::other(format!(
                "remote rejected {}: {}",
                r.name.as_str(),
                r.message.as_ref().map_or("rejected", |m| m.as_str())
            )));
        }
    }
    Ok(())
}
