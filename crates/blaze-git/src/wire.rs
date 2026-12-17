//! Sans-IO Git wire protocol — **both Server AND Client**, 100% compatible with real `git`.
//!
//! Covers:
//! - **Object closure graph walk** ([`collect_closure`]): computes the minimal set of commits,
//!   trees, blobs, and tags reachable from `wants` excluding ancestors of `haves` (with shallow
//!   `deepen` support).
//! - **Git Protocol v2 Upload-Pack Server** ([`UploadPackServer`]): serves `ls-refs` (`symrefs`,
//!   `peel`, `ref-prefix`, `unborn`) and `fetch` (`want`, `have`, `done`, `ofs-delta`, `deepen`,
//!   `include-tag`, `no-progress`, `thin-pack`, multi-round negotiation + side-band-64k packfile).
//! - **Git Push Receive-Pack Server** ([`ReceivePackServer`]): serves v1 ref advertisement +
//!   atomic CAS push command parsing + thin-pack unpacking + `report-status` (raw or sideband).
//! - **Git Wire Client** ([`WireClient`]): v2 `ls-refs` & `fetch`/`clone` + v1 `receive-pack` push!
//! - **Smart HTTP Router & Client Framing** ([`SmartHttpServer`], [`HttpClientFraming`]): sans-IO
//!   HTTP/1.1 request/response codecs (including `Transfer-Encoding: chunked` and `Git-Protocol:
//!   version=2`) so real `git clone/fetch/push http://...` works directly against our server!

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_git_fetch::{
    Kind as ObjectKind, Oid, PackLimits, oid_of,
    pkt::{self, Lines, Pkt, PktWhy},
};
use blaze_hash::BuildKeyHasher;
use blaze_hash::cap::{Map, Set};
// Packet framing and pack compression write directly to allocator-generic codec buffers.
use blaze_own::{
    Alloc, Vec as CodecVec, cap::Vec,
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Scratch, Text, guard},
    objects::{TreeIter, parse_commit},
    pack_write::{PackWriteOpts, format_usize_dec, UnpackStats, unpack_pack_into_store_planted, write_pack_bounded},
    plant::GitEnginePlant,
    refs::valid_ref_name,
    storage::{
        ObjectStore, RefEntry, RefTarget, RefUpdate, RefUpdateStatus, RepoStore, ZERO_OID, parse_tag,
        peel_tag,
    },
};

pub const SERVER_AGENT: &[u8] = b"agent=blaze-git/1";

// Bound control records separately from the (potentially much larger) pack.
const MAX_CONTROL_BYTES: usize = 64 << 20;

/// Framing mode for wire protocol advertisements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Transport {
    /// Smart HTTP (`/info/refs?service=...`): prefixes `# service=<svc>\n0000`.
    Http,
    /// Raw bidirectional stream (stdio / SSH / TCP `git://`): no `# service=` prefix.
    Stream,
}

/// Bounds on wire protocol operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireLimits {
    pub most_objects: u32,
    pub most_wants: usize,
    pub most_haves: usize,
    pub most_commands: usize,
    pub most_pack_bytes: u64,
    pub pack: PackLimits,
}

impl WireLimits {
    pub const SHIPPED: WireLimits = WireLimits {
        most_objects: 2_000_000,
        most_wants: 65_536,
        most_haves: 65_536,
        most_commands: 65_536,
        most_pack_bytes: 2 << 30,
        pack: PackLimits::SHIPPED,
    };

    fn bounded(self) -> Self {
        Self {
            most_objects: self.most_objects.min(Self::SHIPPED.most_objects),
            most_wants: self.most_wants.min(Self::SHIPPED.most_wants),
            most_haves: self.most_haves.min(Self::SHIPPED.most_haves),
            most_commands: self.most_commands.min(Self::SHIPPED.most_commands),
            most_pack_bytes: self.most_pack_bytes.min(Self::SHIPPED.most_pack_bytes),
            pack: self.pack,
        }
    }

    fn pack_limits(self) -> PackLimits {
        PackLimits { most_objects: self.most_objects.min(self.pack.most_objects), ..self.pack }
    }
}

// ---------------------------------------------------------------------------
// Object closure computation (wants \ reachable(haves))
// ---------------------------------------------------------------------------

/// Collects all object OIDs reachable from `wants` that are NOT reachable from `haves` (and
/// respects optional `deepen` commit depth). Returns OIDs ordered tags -> commits -> trees -> blobs.
pub fn collect_closure<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    wants: &[Oid],
    haves: &[Oid],
    deepen: Option<u32>,
    limits: WireLimits,
    out: &mut Vec<Oid>,
) -> Result<(), GitError> using alloc: Alloc<'a> {
    let mut boundary = Scratch::new();
    collect_with_boundary(store, wants, haves, &[], deepen, limits, out, &mut boundary)
}

// Remember the expected kind even when an untyped tip was queued first.
// Once read, the same slot records the verified kind for every later edge.
fn queue_object(
    seen: &mut Map<Oid, Option<ObjectKind>, BuildKeyHasher>,
    current: &mut Vec<Oid>,
    oid: Oid,
    expected: Option<ObjectKind>,
    limit: usize,
) -> Result<(), GitError> using alloc: Alloc<'_> {
    if let Some(known) = seen.get_mut(&oid) {
        if let Some(want) = expected {
            if let Some(got) = *known {
                if got != want {
                    return Err(GitError {
                        file: GitFile::Wire, at: 0, kind: ErrorKind::WrongObjectKind { want, got },
                    });
                }
            }
            *known = Some(want);
        }
    } else {
        if seen.len() >= limit {
            return Err(wire_budget(0));
        }
        seen.try_insert(oid, expected).map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
        current.try_push(oid)
            .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
    }
    Ok(())
}

fn collect_with_boundary<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    wants: &[Oid],
    haves: &[Oid],
    updates: &[RefUpdate<'_>],
    deepen: Option<u32>,
    limits: WireLimits,
    out: &mut Vec<Oid>,
    boundary: &mut Vec<Oid>,
) -> Result<(), GitError> using alloc: Alloc<'a> {
    out.clear();
    boundary.clear();
    let limits = limits.bounded();
    if wants.len() > limits.most_wants || haves.len() > limits.most_haves {
        return Err(wire_budget(0));
    }
    let most = crate::index32(limits.pack_limits().most_objects);
    let mut seen = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut buf = Scratch::new();
    let mut commits = Scratch::new();
    let mut trees = Scratch::new();
    let mut blobs = Scratch::new();
    let mut tags = Scratch::new();

    // Walk haves and wants with identical tree, tag and object accounting. Keep the
    // first pass in seen so that shared objects are omitted from the second pass.
    for (excluding, tips) in [(true, haves), (false, wants)] {
        let emit = !excluding && updates.is_empty();
        let limit = seen.0.len().saturating_add(most);
        let mut current = Scratch::new();
        let mut parents = Scratch::new();
        let mut queued_parents = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
        for &oid in tips {
            if !excluding || store.has_object(&oid) {
                queue_object(&mut seen.0, &mut current, oid, None, limit)?;
            }
        }
        if !excluding {
            for update in updates {
                if update.new != ZERO_OID {
                    let want = update.name.as_str().starts_with("refs/heads/").then_some(ObjectKind::Commit);
                    queue_object(&mut seen.0, &mut current, update.new, want, limit)?;
                }
            }
        }
        // Only a parent edge advances depth. Finish tags and trees at this depth
        // before claiming parents, so a shorter route always wins at a merge.
        let mut depth = 1u32;
        while !current.is_empty() {
            while let Some(oid) = current.pop() {
                let Some(kind) = store.read_object_into(&oid, &mut buf)? else {
                    if excluding {
                        // The local side may have only part of the peer's history.
                        seen.0.remove(&oid);
                        continue;
                    }
                    return Err(GitError { file: GitFile::Wire, at: 0, kind: ErrorKind::ObjectMissing(oid) });
                };
                let expected = seen.0.get_mut(&oid).ok_or_else(|| pkt_err(0))?;
                if let Some(want) = *expected {
                    if kind != want {
                        return Err(GitError {
                            file: GitFile::Wire, at: 0, kind: ErrorKind::WrongObjectKind { want, got: kind },
                        });
                    }
                }
                *expected = Some(kind);
                match kind {
                    ObjectKind::Commit => {
                        let c = parse_commit(oid, &buf)?;
                        if emit {
                            commits.try_push(oid)
                                .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                        }
                        queue_object(&mut seen.0, &mut current, c.tree, Some(ObjectKind::Tree), limit)?;
                        if !excluding && deepen.is_some_and(|d| depth >= d) {
                            if c.parents().next().is_some() {
                                boundary.try_push(oid)
                                    .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                            }
                        } else {
                            for parent in c.parents() {
                                if queued_parents.0.try_insert(parent).map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))? {
                                    if queued_parents.0.len() > most {
                                        return Err(wire_budget(0));
                                    }
                                    parents.try_push(parent)
                                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                                }
                            }
                        }
                    }
                    ObjectKind::Tag => {
                        let tag = parse_tag(oid, &buf)?;
                        if emit {
                            tags.try_push(oid)
                                .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                        }
                        queue_object(&mut seen.0, &mut current, tag.object, Some(tag.target_kind), limit)?;
                    }
                    ObjectKind::Tree => {
                        if emit {
                            trees.try_push(oid)
                                .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                        }
                        let mut iter = TreeIter::new(oid, &buf);
                        while let Some(e) = iter.next_entry()? {
                            if e.mode == 0o160000 {
                                continue;
                            }
                            let want = if e.is_dir() { ObjectKind::Tree } else { ObjectKind::Blob };
                            queue_object(&mut seen.0, &mut current, e.oid, Some(want), limit)?;
                        }
                    }
                    ObjectKind::Blob => {
                        if oid_of(ObjectKind::Blob, &buf) != oid {
                            return Err(GitError { file: GitFile::Wire, at: 0, kind: ErrorKind::ChecksumMismatch });
                        }
                        if emit {
                            blobs.try_push(oid)
                                .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                        }
                    }
                }
            }
            while let Some(parent) = parents.pop() {
                queue_object(&mut seen.0, &mut current, parent, Some(ObjectKind::Commit), limit)?;
            }
            if !current.is_empty() {
                depth = depth.checked_add(1).ok_or_else(|| wire_budget(0))?;
            }
        }
    }
    out.try_extend_from_slice(&tags).map_err(|why| GitError::allocation(GitFile::Wire, out.len(), why))?;
    out.try_extend_from_slice(&commits).map_err(|why| GitError::allocation(GitFile::Wire, out.len(), why))?;
    out.try_extend_from_slice(&trees).map_err(|why| GitError::allocation(GitFile::Wire, out.len(), why))?;
    out.try_extend_from_slice(&blobs).map_err(|why| GitError::allocation(GitFile::Wire, out.len(), why))?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Sideband helper (band 1 = pack/data, band 2 = progress, band 3 = error)
// ---------------------------------------------------------------------------

// The dependency's pkt-line codec writes into a stored-allocator vector. Keep that
// buffer local to framing and drain sideband packets as we go, even for large packs.
fn append_wire(out: &mut Vec<u8>, bytes: &[u8], alloc: Alloc<'_>) -> Result<(), GitError> {
    with alloc = alloc { out.try_extend_from_slice(bytes) }
        .map_err(|why| packet_error(out.len(), PktWhy::Alloc(why)))
}

fn write_sideband(
    band: u8,
    payload: &[u8],
    out: &mut Vec<u8>,
    alloc: Alloc<'_>,
) -> Result<(), GitError> {
    // Max pkt-line payload is 65516; reserve 1 byte for band prefix.
    const CHUNK: usize = 65_500;
    let mut packet = CodecVec::new_in(alloc);
    for chunk in payload.chunks(CHUNK) {
        packet.clear();
        pkt::line(&[&[band], chunk], &mut packet).map_err(|why| packet_error(out.len(), why))?;
        append_wire(out, &packet, alloc)?;
    }
    packet.clear();
    pkt::flush(&mut packet).map_err(|why| packet_error(out.len(), why))?;
    append_wire(out, &packet, alloc)
}

fn split_capabilities(line: &[u8]) -> (&[u8], Option<&[u8]>) {
    let mut parts = line.splitn(2, |&b| b == 0);
    match (parts.next(), parts.next()) {
        (Some(prefix), Some(caps)) => (prefix, Some(pkt::text(caps))),
        (None, _) | (Some(_), None) => (pkt::text(line), None),
    }
}

fn advertised_refs<'a, S: RepoStore<'a> + ?Sized>(
    store: &S,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, RefEntry<'a>>, GitError> {
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { store.list_refs_into("", &mut refs) }?;
    if refs.len() > WireLimits::SHIPPED.most_commands {
        return Err(wire_budget(0));
    }
    for r in &refs {
        let valid_target = match &r.target {
            RefTarget::Direct(oid) => *oid != ZERO_OID,
            RefTarget::Symbolic(sym) => valid_ref_name(sym.as_str().as_bytes()),
        };
        if !valid_target || !valid_ref_name(r.name.as_str().as_bytes()) || r.peeled == Some(ZERO_OID) {
            return Err(pkt_err(0));
        }
    }
    Ok(refs)
}

fn wire_budget(at: usize) -> GitError {
    GitError { file: GitFile::Wire, at: crate::offset(at), kind: ErrorKind::BudgetExceeded }
}

fn packet_error(at: usize, why: PktWhy) -> GitError {
    match why {
        PktWhy::Alloc(why) => GitError::allocation(GitFile::Wire, at, why),
        PktWhy::Remote | PktWhy::Unexpected => GitError {
            file: GitFile::Wire, at: crate::offset(at), kind: ErrorKind::UnexpectedReply,
        },
        PktWhy::Length | PktWhy::Truncated | PktWhy::Band { .. } => pkt_err(at),
    }
}

fn owned_wire_text<'a>(text: &str, alloc: Alloc<'a>) -> Result<Text<'a>, GitError> {
    let value = with alloc = alloc { blaze_own::cap::String::try_from_str(text) }
        .map_err(|why| GitError::allocation(GitFile::Wire, 0, why))?;
    Ok(Text::from_guard(guard(value, alloc)))
}

fn wire_text(bytes: &[u8], at: usize) -> Result<&str, GitError> {
    core::str::from_utf8(bytes).map_err(|error| pkt_err(at + error.valid_up_to()))
}

fn number_error(at: usize, error: core::num::ParseIntError) -> GitError {
    if matches!(error.kind(), core::num::IntErrorKind::PosOverflow) {
        wire_budget(at)
    } else {
        pkt_err(at)
    }
}

fn pkt_err(at: usize) -> GitError {
    GitError { file: GitFile::Wire, at: crate::offset(at), kind: ErrorKind::WireProtocol }
}

// ---------------------------------------------------------------------------
// Git Protocol v2 Upload-Pack Server (`git clone` / `git fetch` / `git ls-remote`)
// ---------------------------------------------------------------------------

/// Sans-IO Git Protocol v2 server handling `ls-refs` and `fetch`.
pub struct UploadPackServer;

impl UploadPackServer {
    /// Writes the Protocol v2 capability advertisement into `out` (cleared first).
    pub fn advertise(transport: Transport, alloc: Alloc<'_>, dest: &mut Vec<u8>) -> Result<(), GitError> {
        dest.clear();
        let mut packets = CodecVec::new_in(alloc);
        let out = &mut packets;
        if transport == Transport::Http {
            pkt::data(b"# service=git-upload-pack\n", out).map_err(|why| packet_error(out.len(), why))?;
            pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        }
        pkt::data(b"version 2\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::line(&[SERVER_AGENT, b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"ls-refs=unborn\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"fetch=shallow wait-for-done\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"object-format=sha1\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        append_wire(dest, out, alloc)
    }

    /// Handles one Protocol v2 request (`command=ls-refs` or `command=fetch`), writing the exact
    /// wire response into `out` (cleared first).
    pub fn handle_request<'a, S: RepoStore<'a> + ?Sized>(
        request: &[u8],
        store: &S,
        limits: WireLimits,
        pack_opts: PackWriteOpts,
        alloc: Alloc<'a>,
        out: &mut Vec<u8>,
    ) -> Result<(), GitError> {
        Self::handle_request_planted(request, store, limits, pack_opts, alloc, out, NoPlant)
    }

    pub fn handle_request_planted<'a, S: RepoStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
        request: &[u8],
        store: &S,
        limits: WireLimits,
        pack_opts: PackWriteOpts,
        alloc: Alloc<'a>,
        dest: &mut Vec<u8>,
        plant: P,
    ) -> Result<(), GitError> {
        dest.clear();
        let mut packets = CodecVec::new_in(alloc);
        let out = &mut packets;
        let limits = limits.bounded();
        if request.len() > MAX_CONTROL_BYTES {
            return Err(wire_budget(0));
        }
        let mut lines = Lines::new(request);
        let mut command: Option<&[u8]> = None;

        loop {
            match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                Pkt::Data(line) => {
                    let t = pkt::text(line);
                    if let Some(cmd) = t.strip_prefix(b"command=") {
                        if command.is_some() {
                            return Err(pkt_err(lines.offset()));
                        }
                        command = Some(cmd);
                    } else if t.starts_with(b"object-format=") && t != b"object-format=sha1" {
                        return Err(pkt_err(lines.offset()));
                    }
                    // Ignore client capability metadata lines (`agent=...`, `object-format=sha1`).
                }
                Pkt::Delim => break,
                Pkt::Flush => {
                    // Command with no argument section (e.g. bare `ls-refs`).
                    if lines.offset() != request.len() {
                        return Err(pkt_err(lines.offset()));
                    }
                    return match command {
                        Some(b"ls-refs") => {
                            Self::exec_ls_refs(store, false, false, false, &[], alloc, out)?;
                            append_wire(dest, out, alloc)
                        }
                        Some(_) | None => Err(pkt_err(lines.offset())),
                    };
                }
                Pkt::End => return Err(pkt_err(lines.offset())),
            }
        }

        with alloc = alloc {
            match command {
                Some(b"ls-refs") => {
                    let mut symrefs = false;
                    let mut peel = false;
                    let mut unborn = false;
                    let mut prefixes = Scratch::new();
                    loop {
                        match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                            Pkt::Flush => break,
                            Pkt::Data(arg) => {
                                let t = pkt::text(arg);
                                if t == b"symrefs" {
                                    symrefs = true;
                                } else if t == b"peel" {
                                    peel = true;
                                } else if t == b"unborn" {
                                    unborn = true;
                                } else if let Some(pfx) = t.strip_prefix(b"ref-prefix ") {
                                    if prefixes.len() >= limits.most_commands || pfx.len() > crate::MAX_PATH_BYTES {
                                        return Err(wire_budget(lines.offset()));
                                    }
                                    prefixes.try_push(wire_text(pfx, lines.offset() - arg.len() + b"ref-prefix ".len())?)
                                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                                }
                            }
                            Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
                        }
                    }
                    if lines.offset() != request.len() {
                        return Err(pkt_err(lines.offset()));
                    }
                    Self::exec_ls_refs(store, symrefs, peel, unborn, &prefixes, alloc, out)?;
                    append_wire(dest, out, alloc)
                }
                Some(b"fetch") => {
                    let mut wants = Scratch::new();
                    let mut haves = Scratch::new();
                    let mut done = false;
                    let mut wait_for_done = false;
                    let mut deepen: Option<u32> = None;
                    let mut ofs_delta = false;

                    loop {
                        match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                            Pkt::Flush => break,
                            Pkt::Data(arg) => {
                                let t = pkt::text(arg);
                                if let Some(hex) = t.strip_prefix(b"want ") {
                                    if wants.len() >= limits.most_wants {
                                        return Err(wire_budget(lines.offset()));
                                    }
                                    let oid = Oid::parse_hex(hex).ok_or_else(|| pkt_err(lines.offset()))?;
                                    wants.try_push(oid)
                                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                                } else if let Some(hex) = t.strip_prefix(b"have ") {
                                    if haves.len() >= limits.most_haves {
                                        return Err(wire_budget(lines.offset()));
                                    }
                                    let oid = Oid::parse_hex(hex).ok_or_else(|| pkt_err(lines.offset()))?;
                                    haves.try_push(oid)
                                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                                } else if t == b"done" {
                                    done = true;
                                } else if t == b"wait-for-done" {
                                    wait_for_done = true;
                                } else if t == b"ofs-delta" {
                                    ofs_delta = true;
                                } else if let Some(bytes) = t.strip_prefix(b"deepen ") {
                                    let at = lines.offset() - arg.len() + b"deepen ".len();
                                    let d = wire_text(bytes, at)?.parse::<u32>()
                                        .map_err(|error| number_error(at, error))?;
                                    if deepen.is_some() || d == 0 || !bytes.iter().all(u8::is_ascii_digit) {
                                        return Err(pkt_err(lines.offset()));
                                    }
                                    deepen = Some(d);
                                }
                            }
                            Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
                        }
                    }

                    if lines.offset() != request.len() {
                        return Err(pkt_err(lines.offset()));
                    }
                    // Multi-round negotiation when client didn't send `done` yet.
                    if !done {
                        let mut common_haves = Scratch::new();
                        for &h in haves.iter() {
                            if store.has_object(&h) {
                                common_haves.try_push(h)
                                    .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                            }
                        }
                        pkt::data(b"acknowledgments\n", out).map_err(|why| packet_error(out.len(), why))?;
                        if common_haves.is_empty() {
                            pkt::data(b"NAK\n", out).map_err(|why| packet_error(out.len(), why))?;
                            pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
                            return append_wire(dest, out, alloc);
                        }
                        for c in common_haves.iter() {
                            pkt::line(&[b"ACK ", &c.hex(), b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
                        }
                        if wait_for_done {
                            pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
                            return append_wire(dest, out, alloc);
                        }
                        pkt::data(b"ready\n", out).map_err(|why| packet_error(out.len(), why))?;
                        pkt::delim(out).map_err(|why| packet_error(out.len(), why))?;
                    }

                    let mut closure = Scratch::new();
                    let mut shallow_oids = Scratch::new();
                    collect_with_boundary(store, &wants, &haves, &[], deepen, limits, &mut closure, &mut shallow_oids)?;

                    let mut effective_opts = pack_opts;
                    effective_opts.use_ofs_delta = pack_opts.use_ofs_delta && ofs_delta;
                    let mut pack_bytes = Scratch::new();
                    write_pack_bounded(
                        store,
                        &closure,
                        effective_opts,
                        alloc,
                        &mut pack_bytes,
                        plant,
                        limits.most_pack_bytes,
                    )?;
                    // Optional shallow-info section if `deepen` was requested.
                    if !shallow_oids.is_empty() {
                        pkt::data(b"shallow-info\n", out).map_err(|why| packet_error(out.len(), why))?;
                        for s in shallow_oids.iter() {
                            pkt::line(&[b"shallow ", &s.hex(), b"\n"], out)
                                .map_err(|why| packet_error(out.len(), why))?;
                        }
                        pkt::delim(out).map_err(|why| packet_error(out.len(), why))?;
                    }

                    pkt::data(b"packfile\n", out).map_err(|why| packet_error(out.len(), why))?;
                    append_wire(dest, out, alloc)?;
                    write_sideband(1, &pack_bytes, dest, alloc)
                }
                Some(_) | None => Err(pkt_err(lines.offset())),
            }
        }
    }

    fn exec_ls_refs<'a, S: RepoStore<'a> + ?Sized>(
        store: &S,
        symrefs: bool,
        peel: bool,
        unborn: bool,
        prefixes: &[&str],
        alloc: Alloc<'a>,
        out: &mut CodecVec<u8, impl Allocator>,
    ) -> Result<(), GitError> {
        let matches_prefix = |name: &str| -> bool {
            prefixes.is_empty() || prefixes.iter().any(|p| name.starts_with(p))
        };

        // Emit HEAD first if it matches prefixes.
        let head = if matches_prefix("HEAD") { store.read_head(alloc)? } else { None };
        if let Some(head) = head {
            match &head {
                RefTarget::Direct(oid) => {
                    if *oid == ZERO_OID {
                        return Err(pkt_err(0));
                    }
                    pkt::line(&[&oid.hex(), b" HEAD\n"], out).map_err(|why| packet_error(out.len(), why))?;
                }
                RefTarget::Symbolic(sym) => {
                    if !valid_ref_name(sym.as_str().as_bytes()) {
                        return Err(pkt_err(0));
                    }
                    if let Some(resolved) = store.resolve_ref("HEAD")? {
                        if resolved == ZERO_OID {
                            return Err(pkt_err(0));
                        }
                        if symrefs {
                            pkt::line(
                                &[&resolved.hex(), b" HEAD symref-target:", sym.as_str().as_bytes(), b"\n"],
                                out,
                            )
                            .map_err(|why| packet_error(out.len(), why))?;
                        } else {
                            pkt::line(&[&resolved.hex(), b" HEAD\n"], out)
                                .map_err(|why| packet_error(out.len(), why))?;
                        }
                    } else if unborn {
                        if symrefs {
                            pkt::line(
                                &[b"unborn HEAD symref-target:", sym.as_str().as_bytes(), b"\n"],
                                out,
                            )
                            .map_err(|why| packet_error(out.len(), why))?;
                        } else {
                            pkt::data(b"unborn HEAD\n", out).map_err(|why| packet_error(out.len(), why))?;
                        }
                    }
                }
            }
        }

        let refs = advertised_refs(store, alloc)?;
        for r in refs.iter() {
            if !matches_prefix(r.name.as_str()) {
                continue;
            }
            let resolved_oid = match &r.target {
                RefTarget::Direct(oid) => Some(*oid),
                RefTarget::Symbolic(_) => store.resolve_ref(r.name.as_str())?,
            };
            let Some(oid) = resolved_oid else {
                continue;
            };
            let line = with alloc = alloc {
                let mut line = Scratch::new();
                let symbolic_len = match &r.target {
                    RefTarget::Symbolic(sym) => sym.len(),
                    RefTarget::Direct(_) => 0,
                };
                let capacity = r.name.len().checked_add(symbolic_len).and_then(|n| n.checked_add(128))
                    .ok_or(wire_budget(out.len()))?;
                line.try_reserve(capacity).map_err(|why| GitError::allocation(GitFile::Wire, out.len(), why))?;
                line.extend_from_slice(&oid.hex());
                line.push(b' ');
                line.extend_from_slice(r.name.as_str().as_bytes());
                if symrefs {
                    if let RefTarget::Symbolic(sym) = &r.target {
                        line.extend_from_slice(b" symref-target:");
                        line.extend_from_slice(sym.as_str().as_bytes());
                    }
                }
                if peel {
                    let peeled = match r.peeled {
                        Some(p) => Some(p),
                        None => peel_tag(store, oid, 8, alloc)?,
                    };
                    if let Some(p) = peeled {
                        line.extend_from_slice(b" peeled:");
                        line.extend_from_slice(&p.hex());
                    }
                }
                line.push(b'\n');
                line
            };
            pkt::data(&line, out).map_err(|why| packet_error(out.len(), why))?;
            if out.len() + 4 > MAX_CONTROL_BYTES {
                return Err(wire_budget(0));
            }
        }
        pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Git Push Receive-Pack Server (`git push` wire v1)
// ---------------------------------------------------------------------------

const RECEIVE_CAPS: &[u8] =
    b"report-status delete-refs ofs-delta side-band-64k atomic quiet agent=blaze-git/1";

/// Summary of one push handled by [`ReceivePackServer::handle_push`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct PushHandled {
    pub unpack: UnpackStats,
    pub updated_refs: u32,
    pub rejected_refs: u32,
    /// Why the pushed pack was refused, when it was. The client only gets git's one-line
    /// `unpack error invalid packfile`; the typed cause is kept here for the server's log.
    pub unpack_error: Option<GitError>,
}

/// Sans-IO Git `receive-pack` server compatible with standard `git push`.
pub struct ReceivePackServer;

impl ReceivePackServer {
    /// Writes the `git-receive-pack` ref & capability advertisement into `out` (cleared first).
    pub fn advertise<'a, S: RepoStore<'a> + ?Sized>(
        transport: Transport,
        store: &S,
        alloc: Alloc<'a>,
        dest: &mut Vec<u8>,
    ) -> Result<(), GitError> {
        dest.clear();
        let mut packets = CodecVec::new_in(alloc);
        let out = &mut packets;
        if transport == Transport::Http {
            pkt::data(b"# service=git-receive-pack\n", out).map_err(|why| packet_error(out.len(), why))?;
            pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        }
        let refs = advertised_refs(store, alloc)?;
        let mut emitted = 0usize;
        for r in refs.iter() {
            let oid = match &r.target {
                RefTarget::Direct(o) => Some(*o),
                RefTarget::Symbolic(_) => store.resolve_ref(r.name.as_str())?,
            };
            let Some(oid) = oid else {
                continue;
            };
            if emitted == 0 {
                pkt::line(
                    &[&oid.hex(), b" ", r.name.as_str().as_bytes(), b"\0", RECEIVE_CAPS, b"\n"],
                    out,
                )
                .map_err(|why| packet_error(out.len(), why))?;
            } else {
                pkt::line(&[&oid.hex(), b" ", r.name.as_str().as_bytes(), b"\n"], out)
                    .map_err(|why| packet_error(out.len(), why))?;
            }
            emitted += 1;
            if out.len() + 4 > MAX_CONTROL_BYTES {
                return Err(wire_budget(0));
            }
        }
        if emitted == 0 {
            pkt::line(&[&ZERO_OID.hex(), b" capabilities^{}\0", RECEIVE_CAPS, b"\n"], out)
                .map_err(|why| packet_error(out.len(), why))?;
        }
        pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        append_wire(dest, out, alloc)
    }

    /// Handles a `git-receive-pack` request (ref-update commands + optional PACK v2 payload),
    /// unpacking objects into `store`, applying atomic/non-atomic CAS ref updates, and writing
    /// the `report-status` reply into `out` (cleared first).
    pub fn handle_push<'a, S: RepoStore<'a> + ?Sized>(
        request: &[u8],
        store: &mut S,
        limits: WireLimits,
        alloc: Alloc<'a>,
        out: &mut Vec<u8>,
    ) -> Result<PushHandled, GitError> {
        Self::handle_push_planted(request, store, limits, alloc, out, NoPlant)
    }

    pub fn handle_push_planted<'a, S: RepoStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
        request: &[u8],
        store: &mut S,
        limits: WireLimits,
        alloc: Alloc<'a>,
        out: &mut Vec<u8>,
        plant: P,
    ) -> Result<PushHandled, GitError> {
        out.clear();
        let limits = limits.bounded();
        let mut lines = Lines::new(request);
        with alloc = alloc {
            let mut updates = Scratch::new();
            let mut names = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
            let mut want_report_status = false;
            let mut want_sideband = false;
            let mut want_atomic = false;
            let mut any_non_delete = false;

            loop {
                match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                    Pkt::Flush => break,
                    Pkt::Data(line) => {
                        if updates.len() >= limits.most_commands || lines.offset() > MAX_CONTROL_BYTES {
                            return Err(wire_budget(lines.offset()));
                        }
                        let (cmd_part, caps_part) = split_capabilities(line);
                        if let Some(caps) = caps_part {
                            if !updates.is_empty() || caps.contains(&0) {
                                return Err(pkt_err(lines.offset()));
                            }
                            for cap in caps.split(|&b| b == b' ') {
                                match cap {
                                    b"report-status" | b"report-status-v2" => want_report_status = true,
                                    b"side-band-64k" => want_sideband = true,
                                    b"atomic" => want_atomic = true,
                                    _ => {}
                                }
                            }
                        }
                        // `<40-hex-old> <40-hex-new> <refname>`
                        let mut fields = cmd_part.splitn(3, |&b| b == b' ');
                        let bad = || pkt_err(lines.offset());
                        let old = fields.next().ok_or_else(bad)?;
                        let new = fields.next().ok_or_else(bad)?;
                        let name = fields.next().ok_or_else(bad)?;
                        if old.len() != 40 || new.len() != 40 || name.is_empty() {
                            return Err(pkt_err(lines.offset()));
                        }
                        let old_oid = Oid::parse_hex(old).ok_or_else(bad)?;
                        let new_oid = Oid::parse_hex(new).ok_or_else(bad)?;
                        let ref_str = wire_text(name, lines.offset() - line.len() + cmd_part.len() - name.len())?;
                        if !valid_ref_name(ref_str.as_bytes()) || !names.0.try_insert(ref_str).map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))? {
                            return Err(pkt_err(lines.offset()));
                        }
                        if new_oid != ZERO_OID {
                            any_non_delete = true;
                        }
                        let cas_old = if plant.has(GitEnginePlant::SkipCasOldOidCheck) {
                            None
                        } else {
                            Some(old_oid)
                        };
                        updates.try_push(RefUpdate {
                            name: owned_wire_text(ref_str, alloc)?,
                            old: cas_old,
                            new: new_oid,
                        })
                            .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                    }
                    Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
                }
            }

            let pack_slice = request.get(lines.offset()..).ok_or_else(|| pkt_err(lines.offset()))?;
            if !any_non_delete && !pack_slice.is_empty() {
                return Err(pkt_err(lines.offset()));
            }
            let mut handled = PushHandled::default();
            let mut unpack_ok = true;
            let mut unpack_err_msg: &[u8] = b"";

            if !pack_slice.is_empty() {
                if crate::offset(pack_slice.len()) > limits.most_pack_bytes {
                    return Err(wire_budget(lines.offset()));
                }
                match unpack_pack_into_store_planted(pack_slice, store, limits.pack_limits(), alloc, plant) {
                    Ok(stats) => handled.unpack = stats,
                    Err(e) => {
                        unpack_ok = false;
                        unpack_err_msg = b"unpack error invalid packfile\n";
                        handled.unpack_error = Some(e);
                    }
                }
            }
            if unpack_ok && any_non_delete {
                // One bounded walk verifies every new tip and its dependencies
                // before even a non-atomic push can publish a ref.
                let mut closure = Scratch::new();
                let mut boundary = Scratch::new();
                if let Err(e) = collect_with_boundary(
                    store, &[], &[], &updates, None, limits, &mut closure, &mut boundary,
                ) {
                    unpack_ok = false;
                    unpack_err_msg = b"unpack error invalid target object\n";
                    handled.unpack_error = Some(e);
                }
            }

            let mut report_raw = CodecVec::new_in(alloc);
            if unpack_ok {
                pkt::data(b"unpack ok\n", &mut report_raw).map_err(|why| packet_error(report_raw.len(), why))?;
                let statuses = store.apply_ref_updates(&updates, want_atomic, alloc)?;
                if statuses.len() != updates.len() {
                    return Err(pkt_err(lines.offset()));
                }
                for (u, st) in updates.iter().zip(statuses.iter()) {
                    match st {
                        RefUpdateStatus::Ok => {
                            handled.updated_refs += 1;
                            // If HEAD is unborn and points to a newly created branch, HEAD resolves automatically.
                            // If repo had no HEAD yet, point HEAD at the first created branch.
                            if store.read_head(alloc)?.is_none()
                                && u.name.as_str().starts_with("refs/heads/")
                                && u.new != ZERO_OID
                            {
                                store.write_head(&RefTarget::Symbolic(owned_wire_text(
                                    u.name.as_str(),
                                    alloc)?))?;
                            }
                            pkt::line(&[b"ok ", u.name.as_str().as_bytes(), b"\n"], &mut report_raw)
                                .map_err(|why| packet_error(report_raw.len(), why))?;
                        }
                        RefUpdateStatus::CasMismatch { .. } => {
                            handled.rejected_refs += 1;
                            pkt::line(
                                &[b"ng ", u.name.as_str().as_bytes(), b" non-fast-forward or stale old oid\n"],
                                &mut report_raw,
                            )
                            .map_err(|why| packet_error(report_raw.len(), why))?;
                        }
                        RefUpdateStatus::InvalidName => {
                            handled.rejected_refs += 1;
                            pkt::line(
                                &[b"ng ", u.name.as_str().as_bytes(), b" invalid ref name\n"],
                                &mut report_raw,
                            )
                            .map_err(|why| packet_error(report_raw.len(), why))?;
                        }
                        RefUpdateStatus::RejectedAtomic => {
                            handled.rejected_refs += 1;
                            pkt::line(
                                &[b"ng ", u.name.as_str().as_bytes(), b" atomic push failed\n"],
                                &mut report_raw,
                            )
                            .map_err(|why| packet_error(report_raw.len(), why))?;
                        }
                    }
                }
            } else {
                handled.rejected_refs = crate::narrow(updates.len(), wire_budget(lines.offset()))?;
                pkt::data(unpack_err_msg, &mut report_raw).map_err(|why| packet_error(report_raw.len(), why))?;
                for u in updates.iter() {
                    pkt::line(&[b"ng ", u.name.as_str().as_bytes(), b" unpacker error\n"], &mut report_raw)
                        .map_err(|why| packet_error(report_raw.len(), why))?;
                }
            }
            pkt::flush(&mut report_raw).map_err(|why| packet_error(report_raw.len(), why))?;

            if want_report_status {
                if want_sideband {
                    write_sideband(1, &report_raw, out, alloc)?;
                } else {
                    append_wire(out, &report_raw, alloc)?;
                }
            }
            Ok(handled)
        }
    }
}

// ---------------------------------------------------------------------------
// Git Wire Client (Protocol v2 ls-refs + fetch/clone + v1 receive-pack push)
// ---------------------------------------------------------------------------

/// One reference parsed from a remote `ls-refs` or `receive-pack` advertisement.
#[derive(PartialEq, Eq, Debug)]
pub struct RemoteRef<'a> {
    pub name: Text<'a>,
    pub oid: Option<Oid>,
    pub symref_target: Option<Text<'a>>,
    pub peeled: Option<Oid>,
}

/// Result of one ref reported by a remote `receive-pack` server.
#[derive(PartialEq, Eq, Debug)]
pub struct PushRefReport<'a> {
    pub name: Text<'a>,
    pub ok: bool,
    pub message: Option<Text<'a>>,
}

/// Parsed response from a remote `receive-pack` push.
#[derive(PartialEq, Eq, Debug)]
pub struct PushReport<'a> {
    pub unpack_ok: bool,
    pub unpack_message: Text<'a>,
    pub refs: Scratch<'a, PushRefReport<'a>>,
}

/// Parsed `receive-pack` server capability advertisement.
#[derive(PartialEq, Eq, Debug)]
pub struct ReceivePackAdvert<'a> {
    pub refs: Scratch<'a, RemoteRef<'a>>,
    pub report_status: bool,
    pub delete_refs: bool,
    pub ofs_delta: bool,
    pub sideband_64k: bool,
    pub atomic: bool,
}

/// Sans-IO Git client speaking Protocol v2 (`ls-refs`, `fetch`) and Push v1 (`receive-pack`).
pub struct WireClient;

impl WireClient {
    /// Collect fetch wants or haves once per object, retaining advertisement order.
    pub fn unique_tips<'a>(tips: impl Iterator<Item = Oid>) -> Result<Scratch<'a, Oid>, GitError>
    using alloc: Alloc<'a> {
        let mut seen = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
        let mut out = Scratch::new();
        for tip in tips {
            if seen.0.try_insert(tip).map_err(|err| packet_error(out.len(), PktWhy::Alloc(err.why)))? {
                out.try_push(tip).map_err(|err| packet_error(out.len(), PktWhy::Alloc(err.why)))?;
            }
        }
        Ok(out)
    }

    /// Builds a Protocol v2 `ls-refs` request body.
    pub fn encode_ls_refs(prefixes: &[&str], alloc: Alloc<'_>, dest: &mut Vec<u8>) -> Result<(), GitError> {
        dest.clear();
        let mut packets = CodecVec::new_in(alloc);
        let out = &mut packets;
        if prefixes.len() > WireLimits::SHIPPED.most_commands {
            return Err(wire_budget(0));
        }
        pkt::data(b"command=ls-refs\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::line(&[SERVER_AGENT, b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"object-format=sha1\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::delim(out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"peel\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"symrefs\n", out).map_err(|why| packet_error(out.len(), why))?;
        for p in prefixes {
            if p.len() > crate::MAX_PATH_BYTES {
                return Err(wire_budget(0));
            }
            pkt::line(&[b"ref-prefix ", p.as_bytes(), b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
            if out.len() + 4 > MAX_CONTROL_BYTES {
                return Err(wire_budget(0));
            }
        }
        pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        append_wire(dest, out, alloc)
    }

    /// Parses a Protocol v2 `ls-refs` response into structured [`RemoteRef`] entries.
    pub fn parse_ls_refs<'a>(
        body: &[u8],
    ) -> Result<Scratch<'a, RemoteRef<'a>>, GitError> using alloc: Alloc<'a> {
        if body.len() > MAX_CONTROL_BYTES {
            return Err(wire_budget(0));
        }
        let mut lines = Lines::new(body);
        let mut out = Scratch::new();
        let mut saw_head = false;
        loop {
            match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                Pkt::Flush => break,
                Pkt::Data(line) => {
                    let t = pkt::text(line);
                    let mut parts = t.split(|&b| b == b' ');
                    let first = parts.next().ok_or_else(|| pkt_err(lines.offset()))?;
                    let oid = if first == b"unborn" {
                        None
                    } else {
                        Some(Oid::parse_hex(first).filter(|oid| *oid != ZERO_OID).ok_or_else(|| pkt_err(lines.offset()))?)
                    };
                    let name_b = parts.next().ok_or_else(|| pkt_err(lines.offset()))?;
                    let name_at = lines.offset() - line.len() + first.len() + 1;
                    let name_s = wire_text(name_b, name_at)?;
                    // The server emits HEAD separately from its bounded refs list.
                    if name_s == "HEAD" {
                        if saw_head {
                            return Err(pkt_err(lines.offset()));
                        }
                        saw_head = true;
                    } else if out.len() - usize::from(saw_head) >= WireLimits::SHIPPED.most_commands {
                        return Err(wire_budget(lines.offset()));
                    } else if !valid_ref_name(name_b) {
                        return Err(pkt_err(lines.offset()));
                    }
                    let mut symref_target = None;
                    let mut peeled = None;
                    let mut attr_end = name_at + name_b.len();
                    for attr in parts {
                        attr_end += 1 + attr.len();
                        if let Some(sym) = attr.strip_prefix(b"symref-target:") {
                            let s = wire_text(sym, attr_end - sym.len())?;
                            if symref_target.is_some() || !valid_ref_name(sym) {
                                return Err(pkt_err(lines.offset()));
                            }
                            symref_target = Some(owned_wire_text(s, alloc)?);
                        } else if let Some(hex) = attr.strip_prefix(b"peeled:") {
                            if peeled.is_some() || oid.is_none() {
                                return Err(pkt_err(lines.offset()));
                            }
                            peeled = Some(Oid::parse_hex(hex).filter(|oid| *oid != ZERO_OID).ok_or_else(|| pkt_err(lines.offset()))?);
                        }
                    }
                    out.try_push(RemoteRef {
                        name: owned_wire_text(name_s, alloc)?,
                        oid,
                        symref_target,
                        peeled,
                    })
                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                }
                Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
            }
        }
        if lines.offset() != body.len() {
            return Err(pkt_err(lines.offset()));
        }
        Ok(out)
    }

    /// Options for Protocol v2 `fetch` requests (`deepen`, partial-clone `filter`, `thin-pack`).
    pub fn encode_fetch_with_opts(
        wants: &[Oid],
        haves: &[Oid],
        deepen: Option<u32>,
        filter: Option<&str>,
        thin_pack: bool,
        alloc: Alloc<'_>,
        out: &mut Vec<u8>,
    ) -> Result<(), GitError> {
        out.clear();
        let mut packets = CodecVec::new_in(alloc);
        Self::fetch_packets(wants, haves, deepen, filter, thin_pack, &mut packets)?;
        append_wire(out, &packets, alloc)
    }

    fn fetch_packets(
        wants: &[Oid],
        haves: &[Oid],
        deepen: Option<u32>,
        filter: Option<&str>,
        thin_pack: bool,
        out: &mut CodecVec<u8, impl Allocator>,
    ) -> Result<(), GitError> {
        out.clear();
        if wants.len() > WireLimits::SHIPPED.most_wants || haves.len() > WireLimits::SHIPPED.most_haves {
            return Err(wire_budget(0));
        }
        pkt::data(b"command=fetch\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::line(&[SERVER_AGENT, b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"object-format=sha1\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::delim(out).map_err(|why| packet_error(out.len(), why))?;
        if thin_pack {
            pkt::data(b"thin-pack\n", out).map_err(|why| packet_error(out.len(), why))?;
        }
        pkt::data(b"ofs-delta\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::data(b"no-progress\n", out).map_err(|why| packet_error(out.len(), why))?;
        if let Some(spec) = filter.filter(|s| !s.is_empty()) {
            pkt::line(&[b"filter ", spec.as_bytes(), b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        }
        for w in wants {
            pkt::line(&[b"want ", &w.hex(), b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        }
        for h in haves {
            pkt::line(&[b"have ", &h.hex(), b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        }
        if let Some(d) = deepen {
            let mut digits = [0u8; 10];
            let depth = crate::index32(d.max(1));
            let decimal = format_usize_dec(depth, &mut digits);
            pkt::line(&[b"deepen ", decimal, b"\n"], out).map_err(|why| packet_error(out.len(), why))?;
        }
        pkt::data(b"done\n", out).map_err(|why| packet_error(out.len(), why))?;
        pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;
        Ok(())
    }

    /// Builds a Protocol v2 `fetch` request body for `wants` with optional `haves` and `deepen`.
    pub fn encode_fetch(
        wants: &[Oid],
        haves: &[Oid],
        deepen: Option<u32>,
        out: &mut CodecVec<u8, impl Allocator>,
    ) -> Result<(), GitError> {
        Self::fetch_packets(wants, haves, deepen, None, false, out)
    }

    /// Parses a Protocol v2 `fetch` response and unpacks its packfile directly into `store`.
    pub fn parse_fetch_and_unpack<'a, S: ObjectStore<'a> + ?Sized>(
        body: &[u8],
        store: &mut S,
        limits: WireLimits,
        alloc: Alloc<'a>,
    ) -> Result<UnpackStats, GitError> {
        let limits = limits.bounded();
        let mut pack = CodecVec::new_in(alloc);
        blaze_git_fetch::fetched_pack(body, limits.most_pack_bytes, &mut pack)
            .map_err(|why| packet_error(0, why))?;
        unpack_pack_into_store_planted(&pack, store, limits.pack_limits(), alloc, NoPlant)
    }

    /// Parses a `git-receive-pack` advertisement (Smart HTTP or Stream).
    pub fn parse_receive_pack_advert<'a>(
        body: &[u8],
    ) -> Result<ReceivePackAdvert<'a>, GitError> using alloc: Alloc<'a> {
        if body.len() > MAX_CONTROL_BYTES {
            return Err(wire_budget(0));
        }
        let mut lines = Lines::new(body);
        let mut first = lines.expect_line().map_err(|why| packet_error(lines.offset(), why))?;
        if matches!(first, Pkt::Data(line) if pkt::text(line) == b"# service=git-receive-pack") {
            if lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? != Pkt::Flush {
                return Err(pkt_err(lines.offset()));
            }
            first = lines.expect_line().map_err(|why| packet_error(lines.offset(), why))?;
        }

        let mut advert = ReceivePackAdvert {
            refs: Scratch::new(),
            report_status: false,
            delete_refs: false,
            ofs_delta: false,
            sideband_64k: false,
            atomic: false,
        };

        let mut cur = first;
        let mut is_first = true;
        loop {
            match cur {
                Pkt::Flush => break,
                Pkt::Data(line) => {
                    let (ref_part, caps_part) = if is_first {
                        is_first = false;
                        split_capabilities(line)
                    } else {
                        (pkt::text(line), None)
                    };
                    if let Some(caps) = caps_part {
                        for cap in caps.split(|&b| b == b' ') {
                            match cap {
                                b"report-status" => advert.report_status = true,
                                b"delete-refs" => advert.delete_refs = true,
                                b"ofs-delta" => advert.ofs_delta = true,
                                b"side-band-64k" => advert.sideband_64k = true,
                                b"atomic" => advert.atomic = true,
                                _ => {}
                            }
                        }
                    }
                    // Shallow boundaries and alternate object hints aren't advertised refs.
                    if let Some(hex) = ref_part.strip_prefix(b"shallow ") {
                        if hex.len() != 40 || !Oid::parse_hex(hex).is_some_and(|oid| oid != ZERO_OID) {
                            return Err(pkt_err(lines.offset()));
                        }
                    } else if ref_part.len() >= 42 && ref_part.get(40) == Some(&b' ') {
                        let oid = ref_part.get(..40).and_then(Oid::parse_hex)
                            .ok_or_else(|| pkt_err(lines.offset()))?;
                        let name = ref_part.get(41..).ok_or_else(|| pkt_err(lines.offset()))?;
                        let name_s = wire_text(name, lines.offset() - line.len() + 41)?;
                        if name_s == "capabilities^{}" {
                            if oid != ZERO_OID || caps_part.is_none() {
                                return Err(pkt_err(lines.offset()));
                            }
                        } else if name_s == ".have" {
                            if oid == ZERO_OID {
                                return Err(pkt_err(lines.offset()));
                            }
                        } else {
                            if oid == ZERO_OID || (name_s != "HEAD" && !valid_ref_name(name_s.as_bytes())) {
                                return Err(pkt_err(lines.offset()));
                            }
                            if advert.refs.len() >= WireLimits::SHIPPED.most_commands {
                                return Err(wire_budget(lines.offset()));
                            }
                            advert.refs.try_push(RemoteRef {
                                name: owned_wire_text(name_s, alloc)?,
                                oid: Some(oid),
                                symref_target: None,
                                peeled: None,
                            })
                                .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                        }
                    } else {
                        return Err(pkt_err(lines.offset()));
                    }
                }
                Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
            }
            cur = lines.expect_line().map_err(|why| packet_error(lines.offset(), why))?;
        }
        if lines.offset() != body.len() {
            return Err(pkt_err(lines.offset()));
        }
        Ok(advert)
    }

    /// Builds a complete `git-receive-pack` push request (ref-update pkt-lines + PACK v2).
    pub fn encode_push_request<'a, S: ObjectStore<'a> + ?Sized>(
        store: &S,
        advert: &ReceivePackAdvert<'_>,
        updates: &[RefUpdate<'_>],
        atomic: bool,
        limits: WireLimits,
        pack_opts: PackWriteOpts,
        alloc: Alloc<'a>,
        dest: &mut Vec<u8>,
    ) -> Result<(), GitError> {
        dest.clear();
        let mut packets = CodecVec::new_in(alloc);
        let out = &mut packets;
        let limits = limits.bounded();
        with alloc = alloc {
            let mut caps = Scratch::new();
            caps.try_reserve(64 + SERVER_AGENT.len()).map_err(|why| GitError::allocation(GitFile::Wire, 0, why))?;
            if advert.report_status {
                caps.extend_from_slice(b"report-status");
            }
            if advert.sideband_64k {
                if !caps.is_empty() {
                    caps.push(b' ');
                }
                caps.extend_from_slice(b"side-band-64k");
            }
            if advert.ofs_delta {
                if !caps.is_empty() {
                    caps.push(b' ');
                }
                caps.extend_from_slice(b"ofs-delta");
            }
            if atomic && advert.atomic {
                if !caps.is_empty() {
                    caps.push(b' ');
                }
                caps.extend_from_slice(b"atomic");
            }
            if !caps.is_empty() {
                caps.push(b' ');
            }
            caps.extend_from_slice(SERVER_AGENT);

            let mut wants = Scratch::new();
            if updates.len() > limits.most_commands {
                return Err(wire_budget(0));
            }
            for (i, u) in updates.iter().enumerate() {
                if !valid_ref_name(u.name.as_str().as_bytes()) {
                    return Err(GitError { file: GitFile::Ref, at: 0, kind: ErrorKind::Malformed });
                }
                let old = u.old.unwrap_or(ZERO_OID);
                if u.new != ZERO_OID {
                    wants.try_push(u.new)
                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                }
                if i == 0 {
                    pkt::line(
                        &[&old.hex(), b" ", &u.new.hex(), b" ", u.name.as_str().as_bytes(), b"\0", &caps, b"\n"],
                        out,
                    )
                    .map_err(|why| packet_error(out.len(), why))?;
                } else {
                    pkt::line(
                        &[&old.hex(), b" ", &u.new.hex(), b" ", u.name.as_str().as_bytes(), b"\n"],
                        out,
                    )
                    .map_err(|why| packet_error(out.len(), why))?;
                }
                if out.len() + 4 > MAX_CONTROL_BYTES {
                    return Err(wire_budget(0));
                }
            }
            pkt::flush(out).map_err(|why| packet_error(out.len(), why))?;

            append_wire(dest, out, alloc)?;
            if !wants.is_empty() {
                let mut haves = Scratch::new();
                for r in &advert.refs {
                    if let Some(o) = r.oid {
                        if haves.len() >= limits.most_haves {
                            return Err(wire_budget(0));
                        }
                        haves.try_push(o)
                            .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                    }
                }
                let mut closure = Scratch::new();
                collect_closure(store, &wants, &haves, None, limits, &mut closure)?;
                let mut pack_bytes = Scratch::new();
                let mut opts = pack_opts;
                opts.use_ofs_delta = pack_opts.use_ofs_delta && advert.ofs_delta;
                write_pack_bounded(store, &closure, opts, alloc, &mut pack_bytes, NoPlant, limits.most_pack_bytes)?;
                append_wire(dest, &pack_bytes, alloc)?;
            }
            Ok(())
        }
    }

    /// Parses a `git-receive-pack` push response (`report-status`, raw or side-band-64k).
    pub fn parse_push_response<'a>(
        body: &[u8],
        sideband: bool,
    ) -> Result<PushReport<'a>, GitError> using alloc: Alloc<'a> {
        if body.len() > MAX_CONTROL_BYTES {
            return Err(wire_budget(0));
        }
        let mut inner = CodecVec::new_in(alloc);
        let raw = if sideband {
            let mut lines = Lines::new(body);
            pkt::sideband(&mut lines, 1 << 20, &mut inner).map_err(|why| packet_error(lines.offset(), why))?;
            inner.as_slice()
        } else {
            body
        };

        let mut lines = Lines::new(raw);
        let Pkt::Data(first) = lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? else {
            return Err(pkt_err(lines.offset()));
        };
        let message = pkt::text(first).strip_prefix(b"unpack ").ok_or_else(|| pkt_err(lines.offset()))?;
        let unpack_ok = message == b"ok";
        let unpack_message = owned_wire_text(
            wire_text(message, lines.offset() - first.len() + b"unpack ".len())?,
            alloc)?;
        let mut refs = Scratch::new();
        let mut names = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);

        loop {
            match lines.expect_line().map_err(|why| packet_error(lines.offset(), why))? {
                Pkt::Flush => break,
                Pkt::Data(line) => {
                    if refs.len() >= WireLimits::SHIPPED.most_commands {
                        return Err(wire_budget(lines.offset()));
                    }
                    let t = wire_text(pkt::text(line), lines.offset() - line.len())?;
                    let (name, ok, message) = if let Some(name) = t.strip_prefix("ok ") {
                        (name, true, None)
                    } else if let Some(rest) = t.strip_prefix("ng ") {
                        let (name, msg) = rest.split_once(' ').ok_or_else(|| pkt_err(lines.offset()))?;
                        (name, false, Some(owned_wire_text(msg, alloc)?))
                    } else {
                        return Err(pkt_err(lines.offset()));
                    };
                    if !valid_ref_name(name.as_bytes()) || !names.0.try_insert(name).map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))? {
                        return Err(pkt_err(lines.offset()));
                    }
                    refs.try_push(PushRefReport { name: owned_wire_text(name, alloc)?, ok, message })
                        .map_err(|err| GitError::allocation(GitFile::Wire, 0, err.why))?;
                }
                Pkt::Delim | Pkt::End => return Err(pkt_err(lines.offset())),
            }
        }
        if lines.offset() != raw.len() || (unpack_ok && refs.is_empty()) {
            return Err(pkt_err(lines.offset()));
        }
        Ok(PushReport { unpack_ok, unpack_message, refs })
    }
}

// ---------------------------------------------------------------------------
// Sans-IO Smart HTTP/1.1 Server Router (handles GET/POST + chunked encoding)
// ---------------------------------------------------------------------------

/// Parsed HTTP/1.1 request produced by [`parse_http_request`].
pub struct HttpRequest<'a> {
    pub method: Text<'a>,
    pub target: Text<'a>,
    pub git_protocol_v2: bool,
    pub body: Scratch<'a, u8>,
}

/// Outcome of feeding bytes to [`parse_http_request`].
pub enum HttpParse<'a> {
    /// Need more bytes from the socket before a complete request is available.
    Incomplete,
    /// Complete HTTP/1.1 request parsed (with `consumed` bytes taken from input).
    Complete { req: HttpRequest<'a>, consumed: usize },
}

/// Parses one HTTP/1.1 request (supporting both `Content-Length` and `Transfer-Encoding: chunked`,
/// which real `git push` sends!).
pub fn parse_http_request<'a>(
    bytes: &[u8],
    max_body: usize,
) -> Result<HttpParse<'a>, GitError> using alloc: Alloc<'a> {
    let max_body = max_body.min(usize::try_from(WireLimits::SHIPPED.most_pack_bytes).unwrap_or(usize::MAX));
    let Some(hdr_end) = find_subslice(bytes, b"\r\n\r\n") else {
        if bytes.len() > 64 * 1024 {
            return Err(pkt_err(0));
        }
        return Ok(HttpParse::Incomplete);
    };
    if hdr_end > 64 * 1024 {
        return Err(wire_budget(0));
    }
    let header = bytes.get(..hdr_end).ok_or_else(|| pkt_err(0))?;
    let head_str = wire_text(header, 0)?;
    let mut lines = head_str.split("\r\n");
    let req_line = lines.next().ok_or_else(|| pkt_err(0))?;
    let mut parts = req_line.split(' ');
    let method = parts.next().ok_or_else(|| pkt_err(0))?;
    let target = parts.next().ok_or_else(|| pkt_err(0))?;
    if method.is_empty() || target.is_empty()
        || !matches!(parts.next(), Some("HTTP/1.1") | Some("HTTP/1.0")) || parts.next().is_some()
    {
        return Err(pkt_err(0));
    }

    let mut content_len: Option<usize> = None;
    let mut chunked = false;
    let mut git_protocol_v2 = false;

    for hdr in lines {
        let (k, v) = hdr.split_once(':').ok_or_else(|| pkt_err(0))?;
        if k.is_empty() || k.bytes().any(|b| b <= b' ' || b >= 127) || v.contains(['\r', '\n', '\0']) {
            return Err(pkt_err(0));
        }
        let v = v.trim_matches([' ', '\t']);
        if k.eq_ignore_ascii_case("content-length") {
            if chunked || content_len.is_some() || !v.as_bytes().iter().all(u8::is_ascii_digit) {
                return Err(pkt_err(0));
            }
            content_len = Some(v.parse::<usize>().map_err(|error| number_error(0, error))?);
        } else if k.eq_ignore_ascii_case("transfer-encoding") {
            if chunked || content_len.is_some() || !v.eq_ignore_ascii_case("chunked") {
                return Err(pkt_err(0));
            }
            chunked = true;
        } else if k.eq_ignore_ascii_case("git-protocol") && v.split(':').any(|s| s == "version=2") {
            git_protocol_v2 = true;
        }
    }

    let body_start = hdr_end + 4;
    let rest = bytes.get(body_start..).ok_or_else(|| pkt_err(body_start))?;
    let mut body = Scratch::new();

    let consumed = if chunked {
        let mut pos = 0usize;
        loop {
            let pending = rest.get(pos..).ok_or_else(|| pkt_err(pos))?;
            let Some(crlf) = find_subslice(pending, b"\r\n") else {
                if pending.len() > 64 * 1024 {
                    return Err(wire_budget(pos));
                }
                return Ok(HttpParse::Incomplete);
            };
            if crlf > 64 * 1024 {
                return Err(wire_budget(pos));
            }
            let size_bytes = pending.get(..crlf).ok_or_else(|| pkt_err(pos))?;
            let size_line = wire_text(size_bytes, body_start + pos)?;
            let size_hex = size_line.split(';').next().ok_or_else(|| pkt_err(pos))?;
            if !size_hex.as_bytes().iter().all(u8::is_ascii_hexdigit) {
                return Err(pkt_err(pos));
            }
            let chunk_len = usize::from_str_radix(size_hex, 16)
                .map_err(|error| number_error(body_start + pos, error))?;
            pos += crlf + 2;
            if chunk_len == 0 {
                // Consume final `\r\n` after 0-chunk (and any optional trailers).
                let trailers = rest.get(pos..).ok_or_else(|| pkt_err(pos))?;
                if trailers.starts_with(b"\r\n") {
                    pos += 2;
                } else if let Some(end) = find_subslice(trailers, b"\r\n\r\n") {
                    if end > 64 * 1024 {
                        return Err(wire_budget(pos));
                    }
                    pos += end + 4;
                } else if trailers.len() > 64 * 1024 {
                    return Err(wire_budget(pos));
                } else {
                    return Ok(HttpParse::Incomplete);
                }
                break;
            }
            if chunk_len > max_body - body.len() {
                return Err(wire_budget(pos));
            }
            let end = pos.checked_add(chunk_len).ok_or_else(|| wire_budget(pos))?;
            let next = end.checked_add(2).ok_or_else(|| wire_budget(pos))?;
            let Some(terminator) = rest.get(end..next) else {
                return Ok(HttpParse::Incomplete);
            };
            if terminator != b"\r\n" {
                return Err(pkt_err(end));
            }
            append_wire(&mut body, rest.get(pos..end).ok_or_else(|| pkt_err(pos))?, alloc)?;
            pos = next;
        }
        body_start + pos
    } else if let Some(len) = content_len {
        if len > max_body {
            return Err(wire_budget(body_start));
        }
        let Some(payload) = rest.get(..len) else {
            return Ok(HttpParse::Incomplete);
        };
        append_wire(&mut body, payload, alloc)?;
        body_start + len
    } else {
        body_start
    };

    Ok(HttpParse::Complete {
        req: HttpRequest {
            method: owned_wire_text(method, alloc)?,
            target: owned_wire_text(target, alloc)?,
            git_protocol_v2,
            body,
        },
        consumed,
    })
}

/// Routes a parsed Smart HTTP request against `store`, writing the complete HTTP/1.1 response
/// (status line, headers, `Content-Length`, body) into `out` (cleared first).
pub fn handle_smart_http<'a, S: RepoStore<'a> + ?Sized>(
    req: &HttpRequest<'_>,
    store: &mut S,
    limits: WireLimits,
    pack_opts: PackWriteOpts,
    out: &mut Vec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'a> {
    let mut payload = Scratch::new();
    let target = req.target.as_str();
    let (path, query) = match target.split_once('?') {
        Some((p, q)) => (p, q),
        None => (target, ""),
    };

    if req.method.as_str() == "GET" && path.ends_with("/info/refs") {
        if query.contains("service=git-upload-pack") {
            UploadPackServer::advertise(Transport::Http, alloc, &mut payload)?;
            write_http_response(
                200,
                "OK",
                "application/x-git-upload-pack-advertisement",
                &payload,
                out,
            )?;
            return Ok(());
        }
        if query.contains("service=git-receive-pack") {
            ReceivePackServer::advertise(Transport::Http, store, alloc, &mut payload)?;
            write_http_response(
                200,
                "OK",
                "application/x-git-receive-pack-advertisement",
                &payload,
                out,
            )?;
            return Ok(());
        }
        write_http_response(403, "Forbidden", "text/plain", b"dumb http unsupported\n", out)?;
        return Ok(());
    }

    if req.method.as_str() == "POST" && path.ends_with("/git-upload-pack") {
        UploadPackServer::handle_request(
            &req.body,
            store,
            limits,
            pack_opts,
            alloc,
            &mut payload,
        )?;
        write_http_response(200, "OK", "application/x-git-upload-pack-result", &payload, out)?;
        return Ok(());
    }

    if req.method.as_str() == "POST" && path.ends_with("/git-receive-pack") {
        ReceivePackServer::handle_push(&req.body, store, limits, alloc, &mut payload)?;
        write_http_response(200, "OK", "application/x-git-receive-pack-result", &payload, out)?;
        return Ok(());
    }

    write_http_response(404, "Not Found", "text/plain", b"not found\n", out)?;
    Ok(())
}

fn write_http_response(
    status: u16,
    reason: &str,
    content_type: &str,
    body: &[u8],
    out: &mut Vec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'_> {
    out.clear();
    let needed = body.len().checked_add(160)
        .and_then(|n| n.checked_add(reason.len()))
        .and_then(|n| n.checked_add(content_type.len()))
        .ok_or(wire_budget(0))?;
    out.try_reserve(needed).map_err(|why| packet_error(0, PktWhy::Alloc(why)))?;
    out.extend_from_slice(b"HTTP/1.1 ");
    let mut digits = [0; 20];
    out.extend_from_slice(format_usize_dec(usize::from(status), &mut digits));
    out.push(b' ');
    out.extend_from_slice(reason.as_bytes());
    out.extend_from_slice(b"\r\nContent-Type: ");
    out.extend_from_slice(content_type.as_bytes());
    out.extend_from_slice(b"\r\nCache-Control: no-cache\r\nContent-Length: ");
    out.extend_from_slice(format_usize_dec(body.len(), &mut digits));
    out.extend_from_slice(b"\r\nConnection: close\r\n\r\n");
    out.extend_from_slice(body);
    Ok(())
}

pub(crate) fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    let first = *needle.first()?;
    let last = haystack.len().checked_sub(needle.len())?;
    let mut pos = 0usize;
    while pos <= last {
        let off = blaze_memchr::memchr(first, haystack.get(pos..=last)?)?;
        let at = pos + off;
        if haystack.get(at..)?.starts_with(needle) {
            return Some(at);
        }
        pos = at + 1;
    }
    None
}
