//! Deterministic simulation tests (DST), property tests, and planted-bug oracle controls for
//! `storage`, `slab` (`BGOB`/`BGIX`/`BGRF`/`CGPH`), `merge` (ORT 3-way), `pack_write`, `wire`
//! (client + server + Smart HTTP), and `infect`/`disinfect`.

use blaze_git_fetch::{Kind as ObjectKind, Oid, PackLimits, store::Idx};
use blaze_own::{
    Alloc, Vec,
    planted::{NoPlant, Planted},
    testing::heap,
};
use blaze_sim::{Config, check};

use crate::{
    ErrorKind,
    commit_graph::CommitGraph,
    guarded::{Scratch, Text, format_scratch},
    infect::{InfectBuilder, build_bgit_image_from_store, disinfect_from_store},
    merge::{
        BlobMerge, ConflictKind, ConflictStyle, MergeLimits, MergeOpts, MergeStatus,
        find_merge_bases, merge_blobs, merge_blobs_planted, merge_commits, merge_trees,
    },
    pack_write::{
        PackWriteOpts, encode_delta, unpack_pack_into_store_planted, write_pack_from_store_planted,
        write_pack_index_v2,
    },
    plant::GitEnginePlant,
    slab::{
        SlabCompression, SlabIndex, SlabPayload, SlabReader, SlabWriter,
        build_commit_graph_from_store, decode_reftable, encode_reftable, encode_slab_index,
    },
    storage::{
        MemStore, ObjectStore, RefStore, RefTarget, RefUpdate, Signature, TreeBuildEntry,
        encode_commit_into, encode_tree_into,
    },
    wire::{
        HttpParse, ReceivePackServer, Transport, UploadPackServer, WireClient, WireLimits,
        handle_smart_http, parse_http_request,
    },
};

fn test_alloc() -> Alloc<'static> {
    heap().alloc()
}

#[test]
fn ssh_commit_requires_a_single_complete_signature() {
    use crate::ssh_sign::{Ed25519SigningKey, SshKeyError, sign_git_commit_ssh, verify_git_commit_ssh};

    let alloc = test_alloc();
    with alloc = alloc {
        let key = Ed25519SigningKey::from_seed([42; 32]);
        let mut signed = Scratch::new();
        sign_git_commit_ssh(b"tree 0123456789012345678901234567890123456789\n\nmessage", &key, &mut signed)
            .expect("sign");
        assert_eq!(verify_git_commit_ssh(&signed, alloc), Ok(*key.public_key()));
        let mut altered = Scratch::new();
        altered.extend_from_slice(b"gpgsig \n");
        altered.extend_from_slice(&signed);
        assert_eq!(verify_git_commit_ssh(&altered, alloc), Err(SshKeyError::Malformed));
        assert_eq!(sign_git_commit_ssh(&signed, &key, &mut altered), Err(SshKeyError::Malformed));
        // Replacing the final base64 pad with a zero sextet appends one
        // decoded byte after the otherwise intact signature field.
        let pad = signed.iter().position(|&b| b == b'=').expect("SSHSIG padding");
        signed[pad] = b'A';
        assert_eq!(verify_git_commit_ssh(&signed, alloc), Err(SshKeyError::Malformed));
        signed[pad] = b'=';
        signed.push(b'!');
        assert_eq!(verify_git_commit_ssh(&signed, alloc), Err(SshKeyError::CheckFailed));
    }
}

#[test]
fn openssh_private_key_checks_outer_public_key_and_envelope() {
    use crate::ssh_sign::{Ed25519SigningKey, SshKeyError};

    let alloc = test_alloc();
    with alloc = alloc {
        let key = Ed25519SigningKey::from_seed([42; 32]);
        let pem = key.encode_openssh_private_key("test", 1).expect("encode test key");
        let mut bytes = Scratch::from_slice_in(pem.as_str().as_bytes(), alloc);
        bytes.push(b'!');
        assert_eq!(Ed25519SigningKey::parse_openssh_private_key(&bytes, alloc), Err(SshKeyError::Malformed));
        // Base64 symbol 84 encodes the second byte of the outer public key
        // (byte 63), after a 70-column line break.
        let offset = b"-----BEGIN OPENSSH PRIVATE KEY-----\n".len() + 84 + 1;
        bytes[offset] = if bytes[offset] == b'A' { b'B' } else { b'A' };
        assert_eq!(
            Ed25519SigningKey::parse_openssh_private_key(&bytes[..bytes.len() - 1], alloc),
            Err(SshKeyError::CheckFailed),
        );
    }
}

fn sig() -> Signature<'static> {
    Signature { name: "Blaze", email: "dev@ix.dev", timestamp: 1_700_000_000, tz: "+0000" }
}

fn mk_blob<'a>(store: &mut MemStore<'a>, data: &[u8]) -> Oid {
    store.write_object(ObjectKind::Blob, data).expect("write blob")
}

fn mk_tree<'a>(store: &mut MemStore<'a>, entries: &[TreeBuildEntry<'_>], alloc: Alloc<'a>) -> Oid {
    with alloc = alloc {
        let mut buf = Scratch::new();
        encode_tree_into(entries, &mut buf).expect("encode tree");
        store.write_object(ObjectKind::Tree, &buf).expect("write tree")
    }
}

fn mk_commit<'a>(
    store: &mut MemStore<'a>,
    tree: Oid,
    parents: &[Oid],
    ts: i64,
    msg: &str,
    alloc: Alloc<'a>,
) -> Oid {
    let s = Signature { timestamp: ts, ..sig() };
    with alloc = alloc {
        let mut buf = Scratch::new();
        encode_commit_into(tree, parents, s, s, msg, &mut buf);
        store.write_object(ObjectKind::Commit, &buf).expect("write commit")
    }
}

// ---------------------------------------------------------------------------
// 1. Native .bgit Slab / Index / RefTable / CommitGraph DST + planted control
// ---------------------------------------------------------------------------

/// The invariant: every object written into a `BGOB` slab (Raw or AutoZstd) and indexed by `BGIX`
/// round-trips byte-for-byte with CRC-32 protection, and any single-byte corruption is refused.
fn run_slab_roundtrip_and_corruption<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();
    check(Config::cases(64), |tape| {
        let count = tape.int_in(1usize..=16, "object_count");
        let mode = if tape.coin("raw_only") {
            SlabCompression::RawOnly
        } else {
            SlabCompression::AutoZstd
        };
        let mut writer = SlabWriter::new(0, mode, alloc).unwrap();
        let mut expected = with alloc = alloc { Scratch::with_capacity(count) };

        for i in 0..count {
            let kind = match tape.below(4, "kind") {
                0 => ObjectKind::Blob,
                1 => ObjectKind::Tree,
                2 => ObjectKind::Commit,
                _ => ObjectKind::Tag,
            };
            let len = tape.int_in(0usize..=600, "len");
            let repeat = tape.coin("compressible");
            with alloc = alloc {
                let mut body = Scratch::with_capacity(len);
                for j in 0..len {
                    let b = if repeat {
                        b'A' + u8::try_from((j / 32) % 4).expect("two bits")
                    } else {
                        (i * 31 + j * 17).to_le_bytes()[0]
                    };
                    body.push(b);
                }
                let entry = writer.append(kind, &body).expect("append");
                expected.push((entry.oid, kind, body));
            }
        }

        let (mut slab_bytes, entries) = writer.into_parts();
        let mut idx_bytes = Scratch::new_in(alloc);
        let indexed = encode_slab_index(&entries, &mut idx_bytes).expect("encode index");
        assert!(indexed >= 1);

        let idx = SlabIndex::parse(&idx_bytes, 1024).expect("parse index");
        let reader = SlabReader::parse(&slab_bytes).expect("parse slab");
        let mut scratch = Scratch::new_in(alloc);

        for (oid, kind, body) in expected.iter() {
            let loc = idx.lookup(oid).expect("lookup oid");
            assert_eq!(crate::index32(loc.raw_len), body.len());
            let rec = reader
                .read_at_planted(loc.offset, 1 << 20, alloc, &mut scratch, plant)
                .expect("read slab record");
            assert_eq!(rec.oid, *oid);
            assert_eq!(rec.kind, *kind);
            let actual: &[u8] = match rec.payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => &scratch,
            };
            assert_eq!(actual, body.as_slice());
        }

        // Flip only the CRC so identity verification cannot mask a skipped checksum.
        let first_loc = idx.lookup(&expected[0].0).expect("first loc");
        let flip_at = usize::try_from(first_loc.offset).expect("offset inside slab") + crate::slab::RECORD_HEADER_LEN - 4;
        slab_bytes[flip_at] ^= 0x01;
        let corrupted = SlabReader::parse(&slab_bytes).expect("header intact");
        let res = corrupted.read_at_planted(first_loc.offset, 1 << 20, alloc, &mut scratch, plant);
        assert!(
            matches!(res, Err(e) if e.kind == ErrorKind::ChecksumMismatch),
            "expected ChecksumMismatch on corrupted slab record, got {res:?}"
        );
    });
}

#[test]
fn storage_rejects_ambiguous_tree_and_tag_headers() {
    let alloc = test_alloc();
    let mut buf = Scratch::new_in(alloc);
    let oid = Oid([1; 20]);
    let entries = [
        TreeBuildEntry { mode: 0o100644, name: b"a", oid },
        TreeBuildEntry { mode: 0o100644, name: b"a-b", oid },
        TreeBuildEntry { mode: 0o040000, name: b"a", oid },
    ];
    with alloc = alloc {
        assert!(encode_tree_into(&entries, &mut buf).is_err());
        assert!(buf.is_empty());
    }
    let body = b"object 1111111111111111111111111111111111111111\ntype blob\ntag a\ntag b\n\n";
    let tag = blaze_git_fetch::oid_of(ObjectKind::Tag, body);
    assert!(matches!(crate::storage::parse_tag(tag, body), Err(e) if e.kind == ErrorKind::Malformed));
    assert!(matches!(crate::storage::parse_tag(oid, body), Err(e) if e.kind == ErrorKind::ChecksumMismatch));
    let body = b"object 1111111111111111111111111111111111111111\ntype blob\ntag @\n\n";
    let tag = blaze_git_fetch::oid_of(ObjectKind::Tag, body);
    assert!(matches!(crate::storage::parse_tag(tag, body), Ok(parsed) if parsed.name == b"@"));
}

#[test]
fn slab_identity_framing_and_detached_index_proofs() {
    let alloc = test_alloc();
    let mut writer = SlabWriter::new(1, SlabCompression::RawOnly, alloc).unwrap();
    let entry = writer.append(ObjectKind::Blob, b"a").unwrap();
    assert!(writer.append_with_oid(entry.oid, ObjectKind::Blob, b"b").is_err());
    let (mut bytes, entries) = writer.into_parts();
    let mut out = Scratch::new_in(alloc);
    let torn = SlabReader::parse(&bytes[..bytes.len() - 1]).unwrap();
    assert!(torn.read_at(entry.offset, 1, alloc, &mut out).is_err());

    // Recomputing the CRC must not make stale object metadata valid.
    let start = usize::try_from(entry.offset).expect("offset inside slab");
    let body = start + crate::slab::RECORD_HEADER_LEN;
    bytes[body] = b'b';
    let mut crc = blaze_deflate::Crc32::new();
    crc.update(&bytes[start..body - 4]);
    crc.update(&bytes[body..body + 1]);
    bytes[body - 4..body].copy_from_slice(&crc.finish().to_le_bytes());
    let reader = SlabReader::parse(&bytes).unwrap();
    assert!(matches!(reader.read_at(entry.offset, 1, alloc, &mut out),
        Err(e) if e.kind == ErrorKind::ChecksumMismatch));
    let mut scanned = Scratch::new_in(alloc);
    assert!(reader.scan_headers(1, &mut scanned).is_err());
    assert!(scanned.is_empty());

    let mut idx = Scratch::new_in(alloc);
    encode_slab_index(&entries, &mut idx).unwrap();
    let proof = SlabIndex::parse_header_fast(&idx, 1).unwrap().proof();
    let mut other = entry;
    other.slab_id = 2;
    encode_slab_index(&[other], &mut idx).unwrap();
    assert!(SlabIndex::from_verified(&idx, proof).is_err());
}

#[test]
fn commit_graph_rejects_cycles_and_omits_shallow_parents() {
    let alloc = test_alloc();
    let oid = Oid([1; 20]);
    let mut item = crate::slab::GraphCommitInput {
        oid,
        tree: Oid([2; 20]),
        commit_time: 1,
        parents: Scratch::from_slice_in(&[oid], alloc),
    };
    let mut graph = Scratch::new_in(alloc);
    assert!(crate::slab::encode_commit_graph(core::slice::from_ref(&item), &mut graph).is_err());
    item.parents[0] = Oid([3; 20]);
    crate::slab::encode_commit_graph(&[item], &mut graph).unwrap();
    let parsed = CommitGraph::from_layers(&[&graph], alloc).unwrap();
    let tip = parsed.lookup(&oid).unwrap();
    assert_eq!(tip.generation, 1);
    let mut parents = Scratch::new_in(alloc);
    with alloc = alloc { parsed.parents_into(0, &tip, &mut parents).unwrap(); }
    assert!(parents.is_empty());
}

#[test]
fn reftable_allows_sixteen_symbolic_hops_and_distinguishes_cycles() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let tip = mk_blob(&mut store, b"target");
    let name = |i: u32| Text::from_guard(format_scratch(alloc, format_args!("refs/tags/{i}")));
    store.set_ref(name(16).as_str(), RefTarget::Direct(tip)).unwrap();
    for i in 0..16 {
        store.set_ref(name(i).as_str(), RefTarget::Symbolic(name(i + 1))).unwrap();
    }
    assert_eq!(store.resolve_ref("refs/tags/0").unwrap(), Some(tip));
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { store.list_refs_into("", &mut refs) }.unwrap();
    refs.push_in(crate::storage::RefEntry {
        name: name(17), target: RefTarget::Symbolic(name(17)), peeled: None,
    });
    let mut bytes = Scratch::new_in(alloc);
    encode_reftable(Some(&RefTarget::Symbolic(name(0))), &refs, &mut bytes).unwrap();
    let view = crate::slab::RefTableView::parse_fast(&bytes, 18).unwrap();
    assert_eq!(view.resolve("refs/tags/0").unwrap(), Some(tip));
    assert_eq!(view.resolve("HEAD").unwrap_err().kind, ErrorKind::DepthExceeded { most: 16 });
    assert_eq!(view.resolve("refs/tags/17").unwrap_err().kind, ErrorKind::RefCycle);
}

#[test]
fn slab_index_reftable_and_commit_graph_roundtrip() {
    run_slab_roundtrip_and_corruption(NoPlant);

    // Also test BGRF reftable + CGPH commit-graph round-trip!
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let b1 = mk_blob(&mut store, b"hello\n");
    let t1 = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"a.txt", oid: b1 }], alloc);
    let c1 = mk_commit(&mut store, t1, &[], 1_700_000_001, "init\n", alloc);
    let c2 = mk_commit(&mut store, t1, &[c1], 1_700_000_002, "second\n", alloc);
    store
        .write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc)))
        .expect("head");
    store.set_ref("refs/heads/main", RefTarget::Direct(c2)).expect("main");

    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc { store.list_refs_into("", &mut refs) }.expect("list");
    let head = store.read_head(alloc).expect("read head");
    let mut rt_bytes = Scratch::new_in(alloc);
    encode_reftable(head.as_ref(), &refs, &mut rt_bytes).expect("encode reftable");
    let decoded = decode_reftable(&rt_bytes, 1024, alloc).expect("decode reftable");
    assert_eq!(decoded.head, head);
    assert_eq!(decoded.refs.len(), 1);
    assert_eq!(decoded.refs[0].name.as_str(), "refs/heads/main");
    assert_eq!(decoded.refs[0].target, RefTarget::Direct(c2));
    let crc_at = rt_bytes.len() - 4;
    rt_bytes[crc_at] ^= 1;
    assert!(crate::slab::RefTableView::parse_fast(&rt_bytes, 1024).is_err());
    rt_bytes[crc_at - 4..crc_at].copy_from_slice(&0u32.to_le_bytes());
    let crc = blaze_deflate::crc32(&rt_bytes[..crc_at]);
    rt_bytes[crc_at..].copy_from_slice(&crc.to_le_bytes());
    assert!(crate::slab::RefTableView::parse_fast(&rt_bytes, 1024).is_err());

    let mut cg_bytes = Scratch::new_in(alloc);
    let n_cg = build_commit_graph_from_store(&store, &mut cg_bytes).expect("cgph");
    assert_eq!(n_cg, 2);
    let graph = CommitGraph::from_layers(&[&cg_bytes], alloc).expect("parse cgph");
    let g1 = graph.lookup(&c1).expect("c1 in graph");
    let g2 = graph.lookup(&c2).expect("c2 in graph");
    assert_eq!(g1.generation, 1);
    assert_eq!(g2.generation, 2);
    assert_eq!(g2.tree, t1);
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_slab_crc_check() {
    run_slab_roundtrip_and_corruption(GitEnginePlant::SkipSlabCrcCheck);
}

// ---------------------------------------------------------------------------
// 2. ORT 3-Way Merge Engine DST + planted control
// ---------------------------------------------------------------------------

/// The invariant: non-overlapping edits merge cleanly and commute; overlapping differing edits
/// ALWAYS report a conflict with markers.
fn run_blob_merge_oracle<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();
    let base = b"line1\nline2\nline3\nline4\nline5\n";
    let ours_non = b"OURS1\nline2\nline3\nline4\nline5\n";
    let theirs_non = b"line1\nline2\nline3\nline4\nTHEIRS5\n";
    let m1 = merge_blobs_planted(base, ours_non, theirs_non, MergeOpts::DEFAULT, alloc, plant);
    let m2 = merge_blobs_planted(base, theirs_non, ours_non, MergeOpts::DEFAULT, alloc, plant);
    assert_eq!(m1, m2);
    match m1 {
        BlobMerge::Clean(b) => assert_eq!(b.as_slice(), b"OURS1\nline2\nline3\nline4\nTHEIRS5\n"),
        other => panic!("expected clean merge, got {other:?}"),
    }

    // Identical overlapping edit converges cleanly!
    let both_same = b"line1\nSAME2\nline3\nline4\nline5\n";
    assert!(matches!(
        merge_blobs_planted(base, both_same, both_same, MergeOpts::DEFAULT, alloc, plant),
        BlobMerge::Clean(ref b) if b.as_slice() == both_same
    ));

    // Differing overlapping edit MUST conflict!
    let ours_c = b"line1\nOURS2\nline3\nline4\nline5\n";
    let theirs_c = b"line1\nTHEIRS2\nline3\nline4\nline5\n";
    let res = merge_blobs_planted(
        base,
        ours_c,
        theirs_c,
        MergeOpts { conflict_style: ConflictStyle::Diff3, ..MergeOpts::DEFAULT },
        alloc,
        plant,
    );
    match res {
        BlobMerge::Conflicted(bytes) => {
            let text = core::str::from_utf8(&bytes).expect("utf8");
            assert!(text.contains("<<<<<<< ours\nOURS2\n||||||| base\nline2\n=======\nTHEIRS2\n>>>>>>> theirs\n"));
        }
        other => panic!("expected Conflicted, got {other:?}"),
    }
}

#[test]
fn zero_diff_budget_reports_a_whole_file_conflict() {
    let mut opts = MergeOpts::DEFAULT;
    opts.limits.most_diff_d = 0;
    let merged = merge_blobs(b"a\n", b"b\n", b"c\n", opts, test_alloc());
    assert!(matches!(merged, BlobMerge::Conflicted(_)));
    // Disjoint insertions and disjoint deletions each need one edit per side.
    let inserted = merge_blobs(b"b\n", b"a\nb\n", b"b\nc\n", opts, test_alloc());
    assert!(matches!(inserted, BlobMerge::Conflicted(_)));
    let deleted = merge_blobs(b"a\nb\nc\n", b"b\nc\n", b"a\nb\n", opts, test_alloc());
    assert!(matches!(deleted, BlobMerge::Conflicted(_)));
}

#[test]
fn merge_base_shared_frontier_spends_one_visit_per_commit() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let tree = mk_tree(&mut store, &[], alloc);
    let root = mk_commit(&mut store, tree, &[], 1, "root\n", alloc);
    let a = mk_commit(&mut store, tree, &[root], 2, "a\n", alloc);
    let b = mk_commit(&mut store, tree, &[root], 3, "b\n", alloc);
    let c = mk_commit(&mut store, tree, &[root], 4, "c\n", alloc);
    let ours = mk_commit(&mut store, tree, &[a, b, c, root], 5, "ours\n", alloc);
    let theirs = mk_commit(&mut store, tree, &[c, b, a], 6, "theirs\n", alloc);

    // The root counts on discovery even though it becomes stale before its turn.
    let limits = MergeLimits { most_commits: 6, ..MergeLimits::SHIPPED };
    let tight = MergeLimits { most_commits: 5, ..limits };
    assert!(matches!(
        find_merge_bases(&store, None, ours, theirs, tight, alloc),
        Err(crate::GitError { kind: ErrorKind::BudgetExceeded, .. })
    ));
    let bases = find_merge_bases(&store, None, ours, theirs, limits, alloc).expect("merge bases");
    assert_eq!(bases.as_slice(), &[c, b, a]);
}

#[test]
fn merge_blobs_ort_trees_lca_renames_and_crisscross() {
    run_blob_merge_oracle(NoPlant);

    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);

    // Build an untouched subtree `untouched/` and a modified file `src/main.rs` plus a rename!
    let big = mk_blob(&mut store, b"untouched content\n");
    let untouched_tree = mk_tree(
        &mut store,
        &[TreeBuildEntry { mode: 0o100644, name: b"keep.txt", oid: big }],
        alloc,
    );
    let main_base = mk_blob(&mut store, b"fn a() {}\nfn b() {}\nfn c() {}\n");
    let ren_base = mk_blob(&mut store, b"rename me v1\n");
    let root_base = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: untouched_tree },
            TreeBuildEntry { mode: 0o100644, name: b"main.rs", oid: main_base },
            TreeBuildEntry { mode: 0o100644, name: b"old.txt", oid: ren_base },
        ],
        alloc,
    );
    let c_base = mk_commit(&mut store, root_base, &[], 100, "base\n", alloc);

    // Ours edits top of main.rs and renames old.txt -> new.txt (same OID).
    let main_ours = mk_blob(&mut store, b"fn a_ours() {}\nfn b() {}\nfn c() {}\n");
    let root_ours = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: untouched_tree },
            TreeBuildEntry { mode: 0o100644, name: b"main.rs", oid: main_ours },
            TreeBuildEntry { mode: 0o100644, name: b"new.txt", oid: ren_base },
        ],
        alloc,
    );
    let c_ours = mk_commit(&mut store, root_ours, &[c_base], 200, "ours\n", alloc);

    // Theirs edits bottom of main.rs and modifies old.txt!
    let main_theirs = mk_blob(&mut store, b"fn a() {}\nfn b() {}\nfn c_theirs() {}\n");
    let ren_theirs = mk_blob(&mut store, b"rename me v2\n");
    let root_theirs = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: untouched_tree },
            TreeBuildEntry { mode: 0o100644, name: b"main.rs", oid: main_theirs },
            TreeBuildEntry { mode: 0o100644, name: b"old.txt", oid: ren_theirs },
        ],
        alloc,
    );
    let c_theirs = mk_commit(&mut store, root_theirs, &[c_base], 300, "theirs\n", alloc);

    // Build commit-graph and run ORT commit merge!
    let mut cg_bytes = Scratch::new_in(alloc);
    build_commit_graph_from_store(&store, &mut cg_bytes).expect("cg");
    let graph = CommitGraph::from_layers(&[&cg_bytes], alloc).expect("parse cg");

    let bases = find_merge_bases(&store, Some(&graph), c_ours, c_theirs, MergeLimits::SHIPPED, alloc)
        .expect("lca");
    assert_eq!(bases.as_slice(), &[c_base]);

    let merged = merge_commits(&mut store, Some(&graph), c_ours, c_theirs, MergeOpts::DEFAULT, alloc)
        .expect("merge commits");
    assert_eq!(merged.status, MergeStatus::MergedClean);
    assert!(merged.conflicts.is_empty());
    assert_eq!(merged.stats.blobs_merged, 1);
    assert_eq!(merged.stats.renames_detected, 1);

    // Verify merged tree has merged main.rs, renamed new.txt with theirs content, and untouched tree!
    let tree_buf = with alloc = alloc {
        let mut buf = Scratch::new();
        assert_eq!(store.read_object_into(&merged.tree, &mut buf).unwrap(), Some(ObjectKind::Tree));
        buf
    };
    let mut iter = crate::objects::TreeIter::new(merged.tree, &tree_buf);
    let mut found_main = None;
    let mut found_new = None;
    let mut found_untouched = None;
    while let Some(e) = iter.next_entry().unwrap() {
        match e.name {
            b"main.rs" => found_main = Some(e.oid),
            b"new.txt" => assert_eq!(found_new.replace(e.oid), None),
            b"untouched" => found_untouched = Some(e.oid),
            other => panic!("unexpected entry {:?}", core::str::from_utf8(other)),
        }
    }
    assert_eq!(found_untouched, Some(untouched_tree));
    assert_eq!(found_new, Some(ren_theirs));
    with alloc = alloc {
        let mut main_out = Scratch::new();
        store.read_object_into(&found_main.unwrap(), &mut main_out).unwrap();
        assert_eq!(main_out.as_slice(), b"fn a_ours() {}\nfn b() {}\nfn c_theirs() {}\n");
    }

    // Fast-forward & AlreadyUpToDate checks.
    let ff = merge_commits(&mut store, Some(&graph), c_base, c_ours, MergeOpts::DEFAULT, alloc).unwrap();
    assert_eq!(ff.status, MergeStatus::FastForward);
    assert_eq!(ff.tree, root_ours);
    let up = merge_commits(&mut store, Some(&graph), c_ours, c_base, MergeOpts::DEFAULT, alloc).unwrap();
    assert_eq!(up.status, MergeStatus::AlreadyUpToDate);
    assert_eq!(up.tree, root_ours);

    // Binary conflict & Directory/File conflict checks.
    let bin_b = mk_blob(&mut store, b"\x00\x01\x02");
    let bin_o = mk_blob(&mut store, b"\x00\x01\x99");
    let bin_t = mk_blob(&mut store, b"\x00\x01\x88");
    assert_eq!(merge_blobs(b"\x00a", b"\x00b", b"\x00c", MergeOpts::DEFAULT, alloc), BlobMerge::BinaryConflict);
    let tb = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"x", oid: bin_b }], alloc);
    let to = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"x", oid: bin_o }], alloc);
    let tt = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o040000, name: b"x", oid: untouched_tree }], alloc);
    let mut root_only = MergeOpts::DEFAULT;
    root_only.limits.most_tree_depth = 0;
    let df = merge_trees(&mut store, Some(tb), Some(to), Some(tt), root_only, alloc).unwrap();
    assert_eq!(df.status, MergeStatus::Conflicted);
    assert_eq!(df.conflicts.len(), 1);
    assert_eq!(df.conflicts[0].kind, ConflictKind::DirectoryFile);
    let _ = bin_t;
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_three_way_conflict() {
    run_blob_merge_oracle(GitEnginePlant::SkipThreeWayConflict);
}

// ---------------------------------------------------------------------------
// 3. PACK v2 + Wire Protocol Server & Client + Smart HTTP DST + planted controls
// ---------------------------------------------------------------------------

fn run_pack_and_wire_roundtrip<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();

    let mut server = MemStore::new(alloc);
    let b1 = mk_blob(&mut server, b"hello world from blaze git engine!\nrepeat line 1\nrepeat line 2\nrepeat line 3\nrepeat line 4\n");
    let b2 = mk_blob(&mut server, b"hello world from blaze git engine!\nrepeat line 1\nMODIFIED line 2\nrepeat line 3\nrepeat line 4\n");
    // Verify delta encoder compresses b1 -> b2 cleanly!
    with alloc = alloc {
        let mut delta = Scratch::new();
        let mut b1_bytes = Scratch::new();
        let mut b2_bytes = Scratch::new();
        server.read_object_into(&b1, &mut b1_bytes).unwrap();
        server.read_object_into(&b2, &mut b2_bytes).unwrap();
        assert!(encode_delta(&b1_bytes, &b2_bytes, &mut delta).unwrap());
    }

    let t1 = mk_tree(&mut server, &[TreeBuildEntry { mode: 0o100644, name: b"f.txt", oid: b1 }], alloc);
    let c1 = mk_commit(&mut server, t1, &[], 1_700_000_010, "c1\n", alloc);
    let t2 = mk_tree(&mut server, &[TreeBuildEntry { mode: 0o100644, name: b"f.txt", oid: b2 }], alloc);
    let c2 = mk_commit(&mut server, t2, &[c1], 1_700_000_020, "c2\n", alloc);

    server.write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc))).unwrap();
    server.set_ref("refs/heads/main", RefTarget::Direct(c2)).unwrap();

    // 1. PACK v2 + .idx v2 generation & validation by blaze-git-fetch::store::Idx!
    let oids = with alloc = alloc {
        let mut oids = Scratch::new();
        server.list_oids_into(&mut oids).unwrap();
        // A second listing must leave the first run intact.
        let count = oids.len();
        server.list_oids_into(&mut oids).unwrap();
        assert_eq!(&oids[..count], &oids[count..]);
        oids.truncate(count);
        oids
    };
    let mut pack_bytes = Scratch::new_in(alloc);
    let written = write_pack_from_store_planted(
        &server,
        &oids,
        PackWriteOpts::FAST,
        alloc,
        &mut pack_bytes,
        plant,
    )
    .expect("write pack");
    let mut idx_bytes = Scratch::new_in(alloc);
    write_pack_index_v2(&pack_bytes, &written, &mut idx_bytes).expect("write idx");
    let parsed_idx = Idx::parse(&idx_bytes, 1024).expect("parse idx");
    parsed_idx.verify_checksum().expect("idx checksum");
    parsed_idx.verify_ordering().expect("idx ordering");

    let mut unpacked_store = MemStore::new(alloc);
    let stats = unpack_pack_into_store_planted(
        &pack_bytes,
        &mut unpacked_store,
        PackLimits { most_cache: 0, ..PackLimits::SHIPPED },
        alloc,
        NoPlant,
    )
    .expect("unpack pack");
    assert!(stats.deltas_resolved > 0);
    assert_eq!(crate::index32(stats.objects_unpacked), oids.len());

    // 2. UploadPackServer <-> WireClient (v2 advertise, ls-refs, clone fetch, shallow fetch)
    let mut advert = Scratch::new_in(alloc);
    UploadPackServer::advertise(Transport::Http, alloc, &mut advert).expect("advertise");
    blaze_git_fetch::check_advertisement(&advert).expect("valid v2 advertisement");

    let mut ls_req = Scratch::new_in(alloc);
    WireClient::encode_ls_refs(&["refs/heads/", "HEAD"], alloc, &mut ls_req).expect("encode ls-refs");
    let mut ls_resp = Scratch::new_in(alloc);
    UploadPackServer::handle_request(
        &ls_req,
        &server,
        WireLimits::SHIPPED,
        PackWriteOpts::FAST,
        alloc,
        &mut ls_resp,
    )
    .expect("handle ls-refs");
    let remote_refs = with alloc = alloc { WireClient::parse_ls_refs(&ls_resp) }.expect("parse ls-refs");
    let tips = with alloc = alloc { WireClient::unique_tips([c2, c1, c2].into_iter()) }.unwrap();
    assert_eq!(tips.as_slice(), &[c2, c1]);
    assert!(remote_refs.iter().any(|r| r.name.as_str() == "HEAD" && r.oid == Some(c2)));
    assert!(remote_refs.iter().any(|r| r.name.as_str() == "refs/heads/main" && r.oid == Some(c2)));

    let mut fetch_req = Scratch::new_in(alloc);
    WireClient::encode_fetch_with_opts(&[c2], &[], None, None, false, alloc, &mut fetch_req).expect("encode fetch");
    let mut fetch_resp = Scratch::new_in(alloc);
    UploadPackServer::handle_request_planted(
        &fetch_req,
        &server,
        WireLimits::SHIPPED,
        PackWriteOpts::FAST,
        alloc,
        &mut fetch_resp,
        plant,
    )
    .expect("handle fetch");

    let mut client = MemStore::new(alloc);
    let fstats = WireClient::parse_fetch_and_unpack(
        &fetch_resp,
        &mut client,
        WireLimits::SHIPPED,
        alloc,
    )
    .expect("unpack fetched pack");
    assert_eq!(fstats.objects_unpacked, 6);
    assert!(client.has_object(&c1));
    assert!(client.has_object(&c2));

    // 3. ReceivePackServer <-> WireClient (push new commit + atomic CAS rejection control!)
    let b3 = mk_blob(&mut client, b"pushed from client!\n");
    let t3 = mk_tree(&mut client, &[TreeBuildEntry { mode: 0o100644, name: b"f.txt", oid: b3 }], alloc);
    let c3 = mk_commit(&mut client, t3, &[c2], 1_700_000_030, "c3\n", alloc);

    let mut rp_advert_bytes = Scratch::new_in(alloc);
    ReceivePackServer::advertise(Transport::Http, &server, alloc, &mut rp_advert_bytes).unwrap();
    let rp_advert = with alloc = alloc { WireClient::parse_receive_pack_advert(&rp_advert_bytes) }.unwrap();
    assert!(rp_advert.report_status && rp_advert.sideband_64k && rp_advert.atomic);

    // First try a STALE old-OID push (`c1` instead of `c2`): MUST be rejected by CAS!
    let stale_updates = [RefUpdate {
        name: Text::from_str_in("refs/heads/main", alloc),
        old: Some(c1),
        new: c3,
    }];
    let mut stale_req = Scratch::new_in(alloc);
    WireClient::encode_push_request(
        &client,
        &rp_advert,
        &stale_updates,
        true,
        WireLimits::SHIPPED,
        PackWriteOpts::FAST,
        alloc,
        &mut stale_req,
    )
    .unwrap();
    let mut stale_resp = Scratch::new_in(alloc);
    let stale_handled = ReceivePackServer::handle_push_planted(
        &stale_req,
        &mut server,
        WireLimits::SHIPPED,
        alloc,
        &mut stale_resp,
        plant,
    )
    .unwrap();
    assert_eq!(stale_handled.rejected_refs, 1, "stale CAS push must be rejected");
    assert_eq!(server.resolve_ref("refs/heads/main").unwrap(), Some(c2));

    // Now push with the right old OID (`c2 -> c3`)!
    let good_updates = [RefUpdate {
        name: Text::from_str_in("refs/heads/main", alloc),
        old: Some(c2),
        new: c3,
    }];
    let mut push_req = Scratch::new_in(alloc);
    WireClient::encode_push_request(
        &client,
        &rp_advert,
        &good_updates,
        true,
        WireLimits::SHIPPED,
        PackWriteOpts::FAST,
        alloc,
        &mut push_req,
    )
    .unwrap();
    let mut push_resp = Scratch::new_in(alloc);
    let handled = ReceivePackServer::handle_push_planted(
        &push_req,
        &mut server,
        WireLimits::SHIPPED,
        alloc,
        &mut push_resp,
        plant,
    )
    .unwrap();
    assert_eq!(handled.updated_refs, 1);
    assert_eq!(server.resolve_ref("refs/heads/main").unwrap(), Some(c3));

    let report = with alloc = alloc { WireClient::parse_push_response(&push_resp, true) }.unwrap();
    assert!(report.unpack_ok);
    assert_eq!(report.refs.len(), 1);
    assert!(report.refs[0].ok);

    // 4. Smart HTTP chunked request parsing & routing!
    let hex_len = format_scratch(alloc, format_args!("{:x}\r\n", ls_req.len()));
    let http_raw = with alloc = alloc {
        let mut raw = Scratch::new();
        raw.extend_from_slice(
            b"POST /repo.git/git-upload-pack HTTP/1.1\r\nHost: localhost\r\nGit-Protocol: version=2\r\nTransfer-Encoding: chunked\r\n\r\n",
        );
        raw.extend_from_slice(hex_len.0.as_bytes());
        raw.extend_from_slice(&ls_req);
        raw.extend_from_slice(b"\r\n0\r\n\r\n");
        raw
    };

    with alloc = alloc {
        let partial = parse_http_request(&http_raw[..http_raw.len() - 1], 1 << 20).unwrap();
        assert!(matches!(partial, HttpParse::Incomplete));
    }
    let parsed = with alloc = alloc { parse_http_request(&http_raw, 1 << 20) }.unwrap();
    let req = match parsed {
        HttpParse::Complete { req, .. } => req,
        HttpParse::Incomplete => panic!("expected complete chunked http request"),
    };
    assert!(req.git_protocol_v2);
    assert_eq!(req.body.as_slice(), ls_req.as_slice());
    with alloc = alloc {
        let mut http_resp = Scratch::new();
        handle_smart_http(&req, &mut server, WireLimits::SHIPPED, PackWriteOpts::FAST, &mut http_resp)
            .unwrap();
        assert!(http_resp.starts_with(b"HTTP/1.1 200 OK\r\n"));
    }
}

#[test]
fn pack_metadata_must_match_written_bytes() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let oid = mk_blob(&mut store, b"verified");
    let mut chunk = crate::pack_write::encode_pack_chunk(&store, &[oid], PackWriteOpts::FAST, alloc).unwrap();
    let mut pack = Scratch::new_in(alloc);
    let mut entries = crate::pack_write::assemble_pack_from_chunks(
        &[(&chunk.bytes, &chunk.entries)], 1, alloc, &mut pack,
    ).unwrap();
    let mut idx = Scratch::new_in(alloc);
    write_pack_index_v2(&pack, &entries, &mut idx).unwrap();
    entries[0].crc32 ^= 1;
    assert!(write_pack_index_v2(&pack, &entries, &mut idx).is_err());
    entries[0].crc32 ^= 1;
    entries[0].oid.0[0] ^= 1;
    assert!(write_pack_index_v2(&pack, &entries, &mut idx).is_err());
    entries[0].oid = oid;
    let last = pack.len() - 1;
    pack[last] ^= 1;
    assert!(write_pack_index_v2(&pack, &entries, &mut idx).is_err());
    chunk.entries[0].offset = u64::MAX;
    assert!(crate::pack_write::assemble_pack_from_chunks(
        &[(&chunk.bytes, &chunk.entries)], 1, alloc, &mut pack,
    ).is_err());
}

#[test]
fn undeltified_nested_trees_need_no_delta_depth() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let child = mk_tree(&mut store, &[], alloc);
    let root = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o040000, name: b"dir", oid: child }], alloc);
    let mut pack = Scratch::new_in(alloc);
    let opts = PackWriteOpts { use_ofs_delta: false, ..PackWriteOpts::FAST };
    write_pack_from_store_planted(&store, &[root, child], opts, alloc, &mut pack, NoPlant).unwrap();
    let mut dual = crate::merkle::SimDualStore::new(alloc);
    let limits = PackLimits { most_depth: 0, ..PackLimits::SHIPPED };
    let stats = crate::pack_write::unpack_pack_into_dual_store(&pack, &mut dual, limits, alloc).unwrap();
    assert_eq!(stats.trees_unpacked, 2);
}

#[test]
fn dual_pack_requires_the_declared_child_kind() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let blob = mk_blob(&mut store, b"file");
    let tree = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o040000, name: b"dir", oid: blob }], alloc);
    let mut pack = Scratch::new_in(alloc);
    write_pack_from_store_planted(&store, &[tree, blob], PackWriteOpts::FAST, alloc, &mut pack, NoPlant).unwrap();
    let mut dual = crate::merkle::SimDualStore::new(alloc);
    let error = crate::pack_write::unpack_pack_into_dual_store(
        &pack, &mut dual, PackLimits::SHIPPED, alloc,
    ).unwrap_err();
    assert_eq!(error.kind, ErrorKind::WrongObjectKind { want: ObjectKind::Tree, got: ObjectKind::Blob });
}

#[test]
fn pack_wire_server_client_and_smart_http_work() {
    run_pack_and_wire_roundtrip(NoPlant);
}

#[test]
fn wire_requires_complete_reports_and_exact_http_framing() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut report = Vec::new_in(alloc);
        blaze_git_fetch::pkt::data(b"unpack ok\n", &mut report).unwrap();
        blaze_git_fetch::pkt::data(b"ok refs/heads/main\n", &mut report).unwrap();
        assert!(WireClient::parse_push_response(&report, false).is_err());
        blaze_git_fetch::pkt::flush(&mut report).unwrap();
        assert!(WireClient::parse_push_response(&report, false).unwrap().unpack_ok);
        blaze_git_fetch::pkt::flush(&mut report).unwrap();
        assert!(WireClient::parse_push_response(&report, false).is_err());
        assert!(WireClient::parse_ls_refs(b"00000000").is_err());

        let mut advert = Vec::new_in(alloc);
        let oid = Oid([1; 20]);
        blaze_git_fetch::pkt::line(&[&oid.hex(), b" refs/heads/main\0atomic\n"], &mut advert).unwrap();
        blaze_git_fetch::pkt::line(&[&oid.hex(), b" .have\n"], &mut advert).unwrap();
        blaze_git_fetch::pkt::line(&[b"shallow ", &oid.hex(), b"\n"], &mut advert).unwrap();
        blaze_git_fetch::pkt::flush(&mut advert).unwrap();
        let parsed = WireClient::parse_receive_pack_advert(&advert).unwrap();
        assert!(parsed.atomic);
        assert_eq!(parsed.refs.len(), 1);
        assert_eq!(parsed.refs[0].name.as_str(), "refs/heads/main");

        let both = b"POST / HTTP/1.1\r\nContent-Length: 0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
        assert!(parse_http_request(both, 16).is_err());
        let broken = b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx!!0\r\n\r\n";
        assert!(parse_http_request(broken, 16).is_err());
        let request = b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\nX: 1\r\n\r\n";
        assert!(matches!(parse_http_request(&request[..request.len() - 1], 16), Ok(HttpParse::Incomplete)));
        let HttpParse::Complete { req, consumed } = parse_http_request(request, 16).unwrap() else {
            panic!("complete chunk and trailers");
        };
        assert_eq!(consumed, request.len());
        assert_eq!(req.body.as_slice(), b"x");
    }
}

#[test]
fn wire_graph_accounts_for_tree_tips_blobs_and_shorter_parent_paths() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let blob = mk_blob(&mut store, b"body");
    let tree = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"f", oid: blob }], alloc);
    let a = mk_commit(&mut store, tree, &[], 1, "a", alloc);
    let b = mk_commit(&mut store, tree, &[a], 2, "b", alloc);
    let c = mk_commit(&mut store, tree, &[b], 3, "c", alloc);
    let invalid = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"file", oid: tree }], alloc);
    with alloc = alloc {
        let limits = WireLimits::SHIPPED;
        let mut out = Scratch::new();
        crate::wire::collect_closure(&store, &[blob], &[tree], None, limits, &mut out).unwrap();
        assert!(out.is_empty());
        let tiny = WireLimits { most_objects: 1, ..limits };
        let err = crate::wire::collect_closure(&store, &[tree], &[], None, tiny, &mut out).unwrap_err();
        assert_eq!(err.kind, ErrorKind::BudgetExceeded);
        crate::wire::collect_closure(&store, &[b, c], &[], Some(2), limits, &mut out).unwrap();
        assert!(out.contains(&a));
        let err = crate::wire::collect_closure(&store, &[invalid], &[tree], None, limits, &mut out).unwrap_err();
        assert_eq!(err.kind, ErrorKind::WrongObjectKind { want: ObjectKind::Blob, got: ObjectKind::Tree });
    }
}

#[test]
fn push_pack_must_contain_or_resolve_the_command_target() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let blob = mk_blob(&mut store, b"unrelated");
    let mut pack = Scratch::new_in(alloc);
    write_pack_from_store_planted(&store, &[blob], PackWriteOpts::FAST, alloc, &mut pack, NoPlant).unwrap();
    let mut request = Vec::new_in(alloc);
    let missing = Oid([1; 20]);
    let mut response = Scratch::new_in(alloc);
    let mut server = MemStore::new(alloc);
    let incomplete = mk_commit(&mut server, missing, &[], 1, "missing tree", alloc);
    for target in [missing, incomplete] {
        request.clear();
        blaze_git_fetch::pkt::line(
            &[&Oid([0; 20]).hex(), b" ", &target.hex(), b" refs/heads/main\0report-status\n"],
            &mut request,
        ).unwrap();
        blaze_git_fetch::pkt::flush(&mut request).unwrap();
        request.extend_from_slice(&pack);
        let handled = ReceivePackServer::handle_push(
            &request, &mut server, WireLimits::SHIPPED, alloc, &mut response,
        ).unwrap();
        assert_eq!(handled.unpack_error.unwrap().kind, ErrorKind::ObjectMissing(missing));
        assert_eq!(server.resolve_ref("refs/heads/main").unwrap(), None);
    }
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_cas_old_oid_check() {
    run_pack_and_wire_roundtrip(GitEnginePlant::SkipCasOldOidCheck);
}

#[test]
#[should_panic]
fn the_oracle_catches_corrupt_pack_trailer() {
    run_pack_and_wire_roundtrip(GitEnginePlant::CorruptPackTrailer);
}

// ---------------------------------------------------------------------------
// 4. infect & disinfect full round-trip test
// ---------------------------------------------------------------------------

#[test]
fn infect_and_disinfect_preserve_every_object_and_ref() {
    let alloc = test_alloc();
    let mut orig = MemStore::new(alloc);
    let b1 = mk_blob(&mut orig, b"alpha\nbeta\ngamma\n");
    let t1 = mk_tree(&mut orig, &[TreeBuildEntry { mode: 0o100644, name: b"README.md", oid: b1 }], alloc);
    let c1 = mk_commit(&mut orig, t1, &[], 1_700_000_100, "initial\n", alloc);
    orig.write_head(&RefTarget::Symbolic(Text::from_str_in("refs/heads/main", alloc))).unwrap();
    orig.set_ref("refs/heads/main", RefTarget::Direct(c1)).unwrap();

    // Disinfect `orig` to standard `.git` files, then `infect` those `.git` files into `.bgit`!
    let legacy = disinfect_from_store(&orig, PackWriteOpts::FAST, alloc).expect("disinfect");
    let mut builder = InfectBuilder::new(PackLimits::SHIPPED, alloc);
    builder.feed_packfile(&legacy.pack_bytes).expect("feed pack");
    builder.feed_head(legacy.head_bytes.as_str().as_bytes()).expect("feed head");
    builder.feed_packed_refs(legacy.packed_refs_bytes.as_str().as_bytes()).expect("feed refs");
    let infected = builder.finish(SlabCompression::AutoZstd).expect("finish infect");

    assert_eq!(infected.stats.unique_objects_out, 3);
    assert_eq!(infected.stats.commits_in_graph, 1);
    assert_eq!(infected.stats.refs_out, 1);

    // Verify the infected BGOB + BGIX + BGRF + CGPH read back identically!
    let idx = SlabIndex::parse(&infected.index_bytes, 1024).unwrap();
    let reader = SlabReader::parse(&infected.slab_bytes).unwrap();
    let mut out = Scratch::new_in(alloc);
    let loc = idx.lookup(&b1).expect("blob in bgix");
    let (oid, kind) = reader.read_into(loc.offset, 1 << 20, alloc, &mut out).unwrap();
    assert_eq!(oid, b1);
    assert_eq!(kind, ObjectKind::Blob);
    assert_eq!(out.as_slice(), b"alpha\nbeta\ngamma\n");

    let rt = decode_reftable(&infected.reftable_bytes, 1024, alloc).unwrap();
    assert_eq!(rt.refs.len(), 1);
    assert_eq!(rt.refs[0].target, RefTarget::Direct(c1));

    let cg = CommitGraph::from_layers(&[&infected.commit_graph_bytes], alloc).unwrap();
    assert_eq!(cg.lookup(&c1).unwrap().tree, t1);

    // Also verify build_bgit_image_from_store matches!
    let direct = build_bgit_image_from_store(&orig, SlabCompression::RawOnly, alloc).unwrap();
    assert_eq!(direct.stats.unique_objects_out, 3);
}

#[test]
fn parallel_slab_records_and_chunked_pack_match_reference() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let mut oids = with alloc = alloc {
        let mut oids = Scratch::with_capacity(24);
        let mut body = Scratch::new();
        for i in 0..24u8 {
            body.clear();
            for _ in 0..20 {
                body.extend_from_slice(b"compressible line repeated for zstd + delta testing ");
                body.push(b'a' + i);
                body.push(b'\n');
            }
            oids.push(store.write_object(ObjectKind::Blob, &body).unwrap());
        }
        oids
    };
    oids.sort_unstable();

    // 1. Standalone `encode_slab_record_with_oid` must match `SlabWriter` byte-for-byte!
    let mut seq_writer = SlabWriter::new(0, SlabCompression::AutoZstd, alloc).unwrap();
    let mut par_bytes = Scratch::new_in(alloc);
    crate::slab::write_slab_header(&mut par_bytes).unwrap();
    let mut obj_buf = Scratch::new_in(alloc);
    for &oid in oids.iter() {
        let kind = with alloc = alloc { store.read_object_into(&oid, &mut obj_buf) }.unwrap().unwrap();
        seq_writer.append_with_oid(oid, kind, &obj_buf).unwrap();
        crate::slab::encode_slab_record_with_oid(
            oid,
            kind,
            &obj_buf,
            SlabCompression::AutoZstd,
            &mut par_bytes,
        )
        .unwrap();
    }
    let (seq_bytes, seq_entries) = seq_writer.into_parts();
    assert_eq!(par_bytes.as_slice(), seq_bytes.as_slice());

    // `SlabIndex::parse_header_fast` agrees with full `SlabIndex::parse`.
    let mut idx_bytes = Scratch::new_in(alloc);
    encode_slab_index(&seq_entries, &mut idx_bytes).unwrap();
    let full = SlabIndex::parse(&idx_bytes, 1024).unwrap();
    let fast = SlabIndex::parse_header_fast(&idx_bytes, 1024).unwrap();
    assert_eq!(full.len(), fast.len());
    for &oid in oids.iter() {
        assert_eq!(full.lookup(&oid), fast.lookup(&oid));
    }

    // 2. Multi-chunk PACK v2 assembly unpacks and indexes identically!
    let mid = oids.len() / 2;
    let c1 = crate::pack_write::encode_pack_chunk(&store, &oids[..mid], PackWriteOpts::FAST, alloc)
        .unwrap();
    let c2 = crate::pack_write::encode_pack_chunk(&store, &oids[mid..], PackWriteOpts::FAST, alloc)
        .unwrap();
    let mut assembled_pack = Scratch::new_in(alloc);
    let written = crate::pack_write::assemble_pack_from_chunks(
        &[(&c1.bytes, &c1.entries), (&c2.bytes, &c2.entries)],
        1024,
        alloc,
        &mut assembled_pack,
    )
    .unwrap();
    let mut pidx_bytes = Scratch::new_in(alloc);
    write_pack_index_v2(&assembled_pack, &written, &mut pidx_bytes).unwrap();
    let pidx = Idx::parse(&pidx_bytes, 1024).unwrap();
    pidx.verify_checksum().unwrap();
    pidx.verify_ordering().unwrap();

    let mut dst = MemStore::new(alloc);
    let stats = crate::pack_write::unpack_pack_into_store(
        &assembled_pack,
        &mut dst,
        PackLimits::SHIPPED,
        alloc,
    )
    .unwrap();
    assert_eq!(crate::index32(stats.objects_unpacked), oids.len());
    with alloc = alloc {
        let mut a_buf = Scratch::new();
        let mut b_buf = Scratch::new();
        for &oid in oids.iter() {
            assert_eq!(
                store.read_object_into(&oid, &mut a_buf).unwrap(),
                dst.read_object_into(&oid, &mut b_buf).unwrap()
            );
            assert_eq!(a_buf.as_slice(), b_buf.as_slice());
        }
    }
}

// ---------------------------------------------------------------------------
// 6. LazyVfs CoW overlay, O(dirty) status, write_tree, BGOV manifest, and NFSv3 wire protocol
// ---------------------------------------------------------------------------

use crate::{
    FileStatus, UntrackedMode,
    nfs3::Nfs3Conn,
    vfs::{LazyVfs, ROOT_INO, VfsKind, VfsOpts, decode_overlay_status, encode_overlay_status},
};

#[test]
fn lazy_vfs_preserves_unloaded_moves_and_gitlinks() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let file = mk_blob(&mut store, b"preserve");
    let dir = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o100644, name: b"file", oid: file }], alloc);
    let link = TreeBuildEntry { mode: 0o160000, name: b"module", oid: Oid([3; 20]) };
    let base = mk_tree(&mut store, &[TreeBuildEntry { mode: 0o040000, name: b"old", oid: dir }, link], alloc);
    let mut vfs = LazyVfs::new(Some(base), VfsOpts::DEFAULT, alloc);
    vfs.rename(ROOT_INO, "old", ROOT_INO, "new", 1, &store).unwrap();
    let expected = mk_tree(&mut store, &[
        TreeBuildEntry { mode: 0o160000, name: b"module", oid: Oid([3; 20]) },
        TreeBuildEntry { mode: 0o040000, name: b"new", oid: dir },
    ], alloc);
    assert_eq!(vfs.write_tree(&mut store).unwrap(), expected);
    let (new, _) = vfs.lookup(ROOT_INO, "new", &store).unwrap();
    assert_eq!(vfs.lookup(new, "..", &store).unwrap().0, ROOT_INO);
    assert_eq!(vfs.lookup(ROOT_INO, "..", &store).unwrap().0, ROOT_INO);
    assert!(vfs.rename(ROOT_INO, "new", new, "nested", 2, &store).is_err());
    let (ino, _) = vfs.lookup(new, "file", &store).unwrap();
    assert!(vfs.lookup(ino, ".", &store).is_err());
    let generation = vfs.overlay_generation();
    assert_eq!(vfs.write(ino, 42, b"", 3, &store).unwrap().size, 8);
    assert_eq!(vfs.overlay_generation(), generation);
    assert_eq!(vfs.write_tree(&mut store).unwrap(), expected);

    let (replacement, _) = vfs.mkdir(ROOT_INO, "old", 4, &store).unwrap();
    let (_, entries) = vfs.dirty_status(UntrackedMode::All, &store, alloc).unwrap();
    assert!(entries.iter().any(|e| e.path.as_str() == "old/file" && e.worktree == FileStatus::Deleted));
    vfs.rmdir(ROOT_INO, "old", 5, &store).unwrap();
    assert!(vfs.getattr(replacement, &store).is_err());
    assert!(vfs.rename(new, "file", replacement, "lost", 6, &store).is_err());
    assert_eq!(vfs.lookup(new, "file", &store).unwrap().0, ino);
    assert!(vfs.symlink(ROOT_INO, "escape", b"../file", 7, &store).is_err());
    let (link, _) = vfs.symlink(new, "link", b"../file", 7, &store).unwrap();
    assert!(vfs.rename(new, "link", ROOT_INO, "escape", 8, &store).is_err());
    assert_eq!(vfs.lookup(new, "link", &store).unwrap().0, link);
    assert!(vfs.lookup(ROOT_INO, "escape", &store).is_err());
    let mut target = Scratch::new_in(alloc);
    with alloc = alloc { vfs.readlink(link, &store, &mut target).unwrap(); }
    assert_eq!(target.as_slice(), b"../file");
    assert!(vfs.symlink(new, ".GitModules", b"file", 9, &store).is_err());
    assert!(vfs.mkdir(new, ".GitModules", 9, &store).is_err());
    assert!(vfs.rename(new, "link", new, ".GitModules", 9, &store).is_err());
    assert!(vfs.create(new, ".GitModules", 0o100644, true, 9, &store).is_ok());
    assert!(vfs.write_tree(&mut store).is_ok());
}

#[test]
fn lazy_vfs_reports_renamed_gitlinks_as_leaves() {
    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);
    let base = mk_tree(&mut store, &[
        TreeBuildEntry { mode: 0o160000, name: b"a", oid: Oid([1; 20]) },
        TreeBuildEntry { mode: 0o160000, name: b"b", oid: Oid([2; 20]) },
    ], alloc);
    let mut vfs = LazyVfs::new(Some(base), VfsOpts::DEFAULT, alloc);
    vfs.rename(ROOT_INO, "a", ROOT_INO, "b", 1, &store).unwrap();
    let (_, entries) = vfs.dirty_status(UntrackedMode::All, &store, alloc).unwrap();
    assert!(entries.iter().any(|e| e.path.as_str() == "b" && e.worktree == FileStatus::Modified));
    vfs.rename(ROOT_INO, "b", ROOT_INO, "c", 2, &store).unwrap();
    for mode in [UntrackedMode::Normal, UntrackedMode::All] {
        let (_, entries) = vfs.dirty_status(mode, &store, alloc).unwrap();
        assert!(entries.iter().any(|e| e.path.as_str() == "c" && e.worktree == FileStatus::Untracked));
    }
}

#[test]
fn lazy_vfs_cow_status_write_tree_and_nfs3_protocol_roundtrip() {

    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);

    let b_readme = mk_blob(&mut store, b"hello lazy vfs\n");
    let b_src = mk_blob(&mut store, b"fn main() {}\n");
    let b_untouched = mk_blob(&mut store, b"never hydrated\n");
    let b_link = mk_blob(&mut store, b"README.md");

    let t_src = mk_tree(
        &mut store,
        &[TreeBuildEntry { mode: 0o100644, name: b"main.rs", oid: b_src }],
        alloc,
    );
    let t_untouched = mk_tree(
        &mut store,
        &[TreeBuildEntry { mode: 0o100644, name: b"deep.txt", oid: b_untouched }],
        alloc,
    );
    let root_tree = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o100644, name: b"README.md", oid: b_readme },
            TreeBuildEntry { mode: 0o120000, name: b"doc-link", oid: b_link },
            TreeBuildEntry { mode: 0o040000, name: b"src", oid: t_src },
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: t_untouched },
        ],
        alloc,
    );

    // 1. O(1) lazy mount: 0 trees hydrated, 0 blobs read!
    let mut vfs = LazyVfs::new(Some(root_tree), VfsOpts::DEFAULT, alloc);
    assert_eq!(vfs.stats().trees_hydrated, 0);
    assert_eq!(vfs.stats().blobs_read_from_store, 0);

    // 2. Lookup + stat uses `object_size` without inflating blobs!
    let (_readme_ino, readme_attr) = vfs.lookup(ROOT_INO, "README.md", &store).unwrap();
    assert_eq!(readme_attr.kind, VfsKind::File);
    assert_eq!(readme_attr.size, 15);
    assert_eq!(vfs.stats().trees_hydrated, 1); // ONLY root hydrated; `src` and `untouched` untouched!
    assert_eq!(vfs.stats().blobs_read_from_store, 0);

    let (link_ino, link_attr) = vfs.lookup(ROOT_INO, "doc-link", &store).unwrap();
    assert_eq!(link_attr.kind, VfsKind::Symlink);
    with alloc = alloc {
        let mut link_out = Scratch::new();
        vfs.readlink(link_ino, &store, &mut link_out).unwrap();
        assert_eq!(link_out.as_slice(), b"README.md");
    }

    // A page owns its names across subsequent reads and edits.
    let (page, eof) = vfs.readdir(ROOT_INO, 2, 1, &store).unwrap();
    assert!(!eof);
    assert_eq!(page.len(), 1);
    assert_eq!(page[0].cookie, 3);
    let (rest, eof) = vfs.readdir(ROOT_INO, page[0].cookie, usize::MAX, &store).unwrap();
    assert!(eof);
    assert_eq!(rest.len(), 3);
    assert_eq!(rest[0].name.as_str(), "doc-link");

    // 3. Copy-on-Write edit, revert-to-clean check, create, mkdir, remove, rename.
    let (src_ino, _) = vfs.lookup(ROOT_INO, "src", &store).unwrap();
    let (main_ino, _) = vfs.lookup(src_ino, "main.rs", &store).unwrap();
    vfs.write(main_ino, 0, b"fn main() { 42 }\n", 1_700_000_100, &store).unwrap();
    let (fresh_ino, _) = vfs.create(ROOT_INO, "new.txt", 0o644, true, 1_700_000_101, &store).unwrap();
    vfs.write(fresh_ino, 0, b"brand new\n", 1_700_000_101, &store).unwrap();
    vfs.remove(ROOT_INO, "README.md", 1_700_000_102, &store).unwrap();
    assert_eq!(page[0].name.as_str(), "README.md");

    // `untouched/` was NEVER hydrated — and `dirty_status` must NOT hydrate it!
    let hydrated_before = vfs.stats().trees_hydrated;
    assert_eq!(hydrated_before, 2); // root + src only!
    let (counts, entries) = vfs.dirty_status(UntrackedMode::Normal, &store, alloc).unwrap();
    assert_eq!(vfs.stats().trees_hydrated, hydrated_before);
    assert_eq!(counts.deleted, 1);
    assert_eq!(counts.modified, 1);
    assert_eq!(counts.untracked, 1);
    assert_eq!(entries.len(), 3);
    assert_eq!(entries[0].path.as_str(), "README.md");
    assert_eq!(entries[0].worktree, FileStatus::Deleted);
    assert_eq!(entries[1].path.as_str(), "new.txt");
    assert_eq!(entries[1].worktree, FileStatus::Untracked);
    assert_eq!(entries[2].path.as_str(), "src/main.rs");
    assert_eq!(entries[2].worktree, FileStatus::Modified);

    // 4. `BGOV` v1 manifest round-trip & CRC corruption refusal.
    let mut bgov = Scratch::new_in(alloc);
    with alloc = alloc {
        encode_overlay_status(
            vfs.overlay_generation(),
            Some("main"),
            Some(root_tree),
            counts,
            &entries,
            &mut bgov,
        );
    }
    let decoded = decode_overlay_status(&bgov, alloc).unwrap();
    assert_eq!(decoded.branch.as_ref().map(|s| s.as_str()), Some("main"));
    assert_eq!(decoded.entries.len(), 3);
    // Flip a byte -> CRC-32 must reject!
    bgov[10] ^= 0xff;
    assert!(decode_overlay_status(&bgov, alloc).is_err());
    // A valid CRC does not authorize bytes beyond the declared entry list.
    bgov[10] ^= 0xff;
    let end = bgov.len() - 4;
    with alloc = alloc {
        bgov.insert_shift(end, 0);
    }
    let crc = blaze_deflate::crc32(&bgov[..end + 1]);
    bgov[end + 1..].copy_from_slice(&crc.to_le_bytes());
    assert!(decode_overlay_status(&bgov, alloc).is_err());

    // 5. `write_tree` materializes ONLY dirty subtrees (reuses `t_untouched` OID directly!).
    let new_root = vfs.write_tree(&mut store).unwrap();
    assert_ne!(new_root, root_tree);
    let new_root_raw = with alloc = alloc {
        let mut buf = Scratch::new();
        assert_eq!(store.read_object_into(&new_root, &mut buf).unwrap(), Some(ObjectKind::Tree));
        buf
    };
    let mut found_untouched_oid = None;
    let mut iter = crate::objects::TreeIter::new(new_root, &new_root_raw);
    while let Some(te) = iter.next_entry().unwrap() {
        if te.name == b"untouched" {
            found_untouched_oid = Some(te.oid);
        }
    }
    assert_eq!(found_untouched_oid, Some(t_untouched));

    // 6. SunRPC/XDR + MOUNTv3 + NFSv3 wire protocol round-trip over fragmented TCP (7-byte chunks).
    let mut conn = Nfs3Conn::new(alloc);
    let mut rpc_req = with alloc = alloc { Scratch::new() };
    let mut push_call = |xid: u32, prog: u32, vers: u32, proc_id: u32, args: &[u8]| {
        with alloc = alloc {
            let mut body = Scratch::new();
            for w in [xid, 0u32, 2, prog, vers, proc_id, 0, 0, 0, 0] {
                body.extend_from_slice(&w.to_be_bytes());
            }
            body.extend_from_slice(args);
            let rm = 0x8000_0000u32 | u32::try_from(body.len()).expect("small RPC message");
            rpc_req.extend_from_slice(&rm.to_be_bytes());
            rpc_req.extend_from_slice(&body);
        }
    };

    // Call 1: MOUNTv3 MNT("/")
    push_call(101, 100_005, 3, 1, b"\0\0\0\x01/\0\0\0");

    // Call 2: NFSv3 READ on `new.txt` (fresh_ino)
    let mut read_args = [0; 24];
    read_args[..4].copy_from_slice(&8u32.to_be_bytes());
    read_args[4..12].copy_from_slice(&fresh_ino.to_be_bytes());
    read_args[20..].copy_from_slice(&64u32.to_be_bytes()); // count
    push_call(102, 100_003, 3, 6, &read_args);

    // Feed 7 bytes at a time to exercise TCP fragmentation!
    let mut replies = Scratch::new_in(alloc);
    for chunk in rpc_req.chunks(7) {
        conn.feed_bytes(chunk);
        with alloc = alloc {
            conn.poll(&mut vfs, &store, 1_700_000_200, &mut replies).unwrap();
        }
    }
    // Parse both framed SunRPC replies and verify XIDs + payload bytes `"brand new\n"`.
    assert!(replies.len() > 40);
    let r1_len = crate::index32(u32::from_be_bytes(replies[0..4].try_into().unwrap()) & 0x7fff_ffff);
    let r1 = &replies[4..4 + r1_len];
    assert_eq!(u32::from_be_bytes(r1[0..4].try_into().unwrap()), 101); // XID 101
    assert_eq!(u32::from_be_bytes(r1[20..24].try_into().unwrap()), 0); // ACCEPT_SUCCESS
    assert_eq!(u32::from_be_bytes(r1[24..28].try_into().unwrap()), 0); // MNT3_OK

    let r2_off = 4 + r1_len;
    let r2_len = crate::index32(u32::from_be_bytes(replies[r2_off..r2_off + 4].try_into().unwrap()) & 0x7fff_ffff);
    let r2 = &replies[r2_off + 4..r2_off + 4 + r2_len];
    assert_eq!(u32::from_be_bytes(r2[0..4].try_into().unwrap()), 102); // XID 102
    assert_eq!(u32::from_be_bytes(r2[20..24].try_into().unwrap()), 0); // ACCEPT_SUCCESS
    assert_eq!(u32::from_be_bytes(r2[24..28].try_into().unwrap()), 0); // NFS3_OK
    assert!(r2.windows(10).any(|w| w == b"brand new\n"));
}

// ---------------------------------------------------------------------------
// 7. Worktree BGWT manifest, tracked-branch auto-merge/auto-delete, and FS 3-way planner
// ---------------------------------------------------------------------------

#[test]
fn malformed_ref_import_preserves_staged_refs() {
    let mut builder = InfectBuilder::new(PackLimits::SHIPPED, test_alloc());
    let packed = b"1111111111111111111111111111111111111111 refs/heads/main\n2222222222222222222222222222222222222222 refs/heads/bad.lock\n";
    assert!(builder.feed_packed_refs(packed).is_err());
    assert_eq!(builder.store().ref_count(), 0);
    assert!(builder.feed_packed_refs(b"^1111111111111111111111111111111111111111\n").is_err());
    assert!(builder.feed_loose_ref("config", b"1111111111111111111111111111111111111111").is_err());
    for name in ["refs/heads/../x", "refs/heads/a\\b", "refs/heads/a@{b", "refs/heads/a.lock/x"] {
        assert!(builder.feed_loose_ref(name, b"1111111111111111111111111111111111111111").is_err());
    }
    assert_eq!(builder.store().ref_count(), 0);
}

#[test]
fn worktree_bgwt_sync_auto_merge_auto_delete_and_fs_three_way_plan() {
    use crate::worktree::{
        DiskFile, FsAction, FsConflictKind, WorktreeRecord, WorktreeSyncDecision, decode_worktrees,
        encode_worktrees, evaluate_worktree_sync, plan_worktree_fs_update,
    };

    let alloc = test_alloc();
    let mut store = MemStore::new(alloc);

    let b_base = mk_blob(&mut store, b"line1\nline2\nline3\nline4\nline5\n");
    let b_keep = mk_blob(&mut store, b"untouched\n");
    let t_sub = mk_tree(
        &mut store,
        &[TreeBuildEntry { mode: 0o100644, name: b"keep.txt", oid: b_keep }],
        alloc,
    );
    let t0 = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o100644, name: b"shared.txt", oid: b_base },
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: t_sub },
        ],
        alloc,
    );
    let c0 = mk_commit(&mut store, t0, &[], 1_700_000_000, "base\n", alloc);
    store.set_ref("refs/heads/main", RefTarget::Direct(c0)).unwrap();
    store.set_ref("refs/heads/feat", RefTarget::Direct(c0)).unwrap();

    // 1. BGWT v1 manifest round-trip & CRC corruption rejection.
    let mut rec = WorktreeRecord {
        name: Text::from_str_in("wt-feat", alloc),
        path: Text::from_str_in("/tmp/a-b", alloc),
        branch: Text::from_str_in("refs/heads/feat", alloc),
        track_branch: Text::from_str_in("refs/heads/main", alloc),
        base_commit: c0,
        head_commit: c0,
        head_tree: t0,
        is_vfs: false,
        auto_delete_on_merge: true,
    };
    let mut bgwt = with alloc = alloc { encode_worktrees(core::slice::from_ref(&rec)) }.unwrap();
    let decoded = with alloc = alloc { decode_worktrees(&bgwt, 64) }.unwrap();
    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0], rec);
    let body_len = bgwt.len() - 4;
    for (index, value) in [(body_len - 1, 0x80), (16, b'/'), (8, 0)] {
        let mut invalid = Scratch::from_slice_in(&bgwt, alloc);
        invalid[index] = value;
        let crc = blaze_deflate::crc32(&invalid[..body_len]);
        invalid[body_len..].copy_from_slice(&crc.to_le_bytes());
        let rejected = with alloc = alloc { decode_worktrees(&invalid, 64) };
        assert_eq!(rejected.unwrap_err().kind, ErrorKind::Malformed);
    }
    bgwt[12] ^= 0xff;
    let corrupt = with alloc = alloc { decode_worktrees(&bgwt, 64) };
    assert_eq!(corrupt.unwrap_err().kind, ErrorKind::ChecksumMismatch);

    // A valid checksum but a missing second record must release the first record's strings.
    bgwt[12] ^= 0xff;
    bgwt[8..12].copy_from_slice(&2u32.to_le_bytes());
    let end = bgwt.len() - 4;
    let crc = blaze_deflate::crc32(&bgwt[..end]);
    bgwt[end..].copy_from_slice(&crc.to_le_bytes());
    let counting = blaze_own::Erased::new(blaze_own::testing::Counting::new(heap()));
    let truncated = with alloc = counting.handle() { decode_worktrees(&bgwt, 64) };
    assert_eq!(truncated.unwrap_err().kind, ErrorKind::Malformed);
    assert!(counting.inner().allocations() > 0);
    counting.inner().assert_empty();

    // 2. `main` advances to c1 while `feat` is still at `base_commit` -> must FastForward, NOT delete!
    let b_main_1 = mk_blob(&mut store, b"line1\nline2\nline3\nline4\nline5_from_main\n");
    let b_added = mk_blob(&mut store, b"new from main\n");
    let t1 = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o100644, name: b"added.txt", oid: b_added },
            TreeBuildEntry { mode: 0o100644, name: b"shared.txt", oid: b_main_1 },
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: t_sub },
        ],
        alloc,
    );
    let c1 = mk_commit(&mut store, t1, &[c0], 1_700_000_100, "main update\n", alloc);
    store.set_ref("refs/heads/main", RefTarget::Direct(c1)).unwrap();

    let d1 = evaluate_worktree_sync(&rec, &mut store, None, MergeOpts::DEFAULT, alloc).unwrap();
    assert!(matches!(d1, WorktreeSyncDecision::FastForward { new_commit, .. } if new_commit == c1));

    // 3. Filesystem-aware 3-way projection: local disk edited line1 of `shared.txt`, upstream edited line5!
    let disk_shared = b"line1_from_disk\nline2\nline3\nline4\nline5\n";
    let plan = plan_worktree_fs_update(
        &store,
        t0,
        t1,
        |rel| {
            if rel == "shared.txt" {
                Some(DiskFile { mode: 0o100644, bytes: Scratch::from_slice_in(disk_shared, alloc) })
            } else {
                None
            }
        },
        MergeOpts::DEFAULT,
        alloc,
    )
    .unwrap();
    assert!(plan.is_clean());
    assert_eq!(plan.subtrees_skipped, 1); // `untouched/` skipped in O(1)!
    assert_eq!(plan.auto_merged_files, 1);
    assert_eq!(plan.actions.len(), 2);
    assert!(plan.actions.iter().any(|a| matches!(
        a,
        FsAction::WriteFile { path, bytes, .. }
            if path.as_str() == "shared.txt"
                && bytes.as_slice() == b"line1_from_disk\nline2\nline3\nline4\nline5_from_main\n"
    )));
    assert!(plan.actions.iter().any(|a| matches!(
        a,
        FsAction::WriteFile { path, .. } if path.as_str() == "added.txt"
    )));

    // 4. Conflicting local edit on line5 -> reports ContentConflict without clobbering!
    let plan_conflict = plan_worktree_fs_update(
        &store,
        t0,
        t1,
        |rel| {
            if rel == "shared.txt" {
                Some(DiskFile {
                    mode: 0o100644,
                    bytes: Scratch::from_slice_in(
                        b"line1\nline2\nline3\nline4\nline5_from_disk_conflict\n",
                        alloc,
                    ),
                })
            } else {
                None
            }
        },
        MergeOpts::DEFAULT,
        alloc,
    )
    .unwrap();
    assert!(!plan_conflict.is_clean());
    assert_eq!(plan_conflict.conflicts.len(), 1);
    assert_eq!(plan_conflict.conflicts[0].kind, FsConflictKind::ContentConflict);

    // Identical bytes in a locally substituted symlink must not be overwritten as a file.
    let type_change = plan_worktree_fs_update(
        &store,
        t0,
        t1,
        |rel| {
            if rel == "shared.txt" {
                Some(DiskFile {
                    mode: 0o120000,
                    bytes: Scratch::from_slice_in(b"line1\nline2\nline3\nline4\nline5\n", alloc),
                })
            } else {
                None
            }
        },
        MergeOpts::DEFAULT,
        alloc,
    ).unwrap();
    assert_eq!(type_change.conflicts[0].kind, FsConflictKind::ContentConflict);

    let outside = mk_blob(&mut store, b"../outside");
    let unsafe_tree = mk_tree(
        &mut store,
        &[TreeBuildEntry { mode: 0o120000, name: b"link", oid: outside }],
        alloc,
    );
    assert!(plan_worktree_fs_update(&store, t0, unsafe_tree, |_| None, MergeOpts::DEFAULT, alloc).is_err());

    // 5. `feat` makes its own commit c2, then `main` merges `feat` in c3 -> MergedIntoTracked (auto-delete)!
    let b_feat = mk_blob(&mut store, b"feat work\n");
    let t_feat = mk_tree(
        &mut store,
        &[
            TreeBuildEntry { mode: 0o100644, name: b"feat.txt", oid: b_feat },
            TreeBuildEntry { mode: 0o100644, name: b"shared.txt", oid: b_base },
            TreeBuildEntry { mode: 0o040000, name: b"untouched", oid: t_sub },
        ],
        alloc,
    );
    let c2 = mk_commit(&mut store, t_feat, &[c0], 1_700_000_200, "feat commit\n", alloc);
    store.set_ref("refs/heads/feat", RefTarget::Direct(c2)).unwrap();
    rec.head_commit = c2;
    rec.head_tree = t_feat;

    // While diverged from c1, `evaluate_worktree_sync` returns `AutoMerge`!
    let d_div = evaluate_worktree_sync(&rec, &mut store, None, MergeOpts::DEFAULT, alloc).unwrap();
    assert!(matches!(
        d_div,
        WorktreeSyncDecision::AutoMerge { status: MergeStatus::MergedClean, .. }
    ));

    // Now merge `feat` (c2) into `main` (c1) -> c3!
    let c3 = mk_commit(&mut store, t1, &[c1, c2], 1_700_000_300, "merge feat into main\n", alloc);
    store.set_ref("refs/heads/main", RefTarget::Direct(c3)).unwrap();
    let d_merged = evaluate_worktree_sync(&rec, &mut store, None, MergeOpts::DEFAULT, alloc).unwrap();
    assert!(matches!(
        d_merged,
        WorktreeSyncDecision::MergedIntoTracked { branch_oid, track_oid }
            if branch_oid == c2 && track_oid == c3
    ));

    // Fast-forward merge: `main` fast-forwards directly to `c2` (so `branch_oid == track_oid != base_commit`) -> MergedIntoTracked!
    store.set_ref("refs/heads/main", RefTarget::Direct(c2)).unwrap();
    let d_ff_merged = evaluate_worktree_sync(&rec, &mut store, None, MergeOpts::DEFAULT, alloc).unwrap();
    assert!(matches!(
        d_ff_merged,
        WorktreeSyncDecision::MergedIntoTracked { branch_oid, track_oid }
            if branch_oid == c2 && track_oid == c2
    ));

    // Brand-new branch with 0 commits (`branch_oid == track_oid == base_commit`) -> UpToDate (never falsely deleted!).
    rec.base_commit = c2;
    let d_fresh = evaluate_worktree_sync(&rec, &mut store, None, MergeOpts::DEFAULT, alloc).unwrap();
    assert!(matches!(d_fresh, WorktreeSyncDecision::UpToDate));
}
