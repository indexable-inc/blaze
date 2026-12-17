//! Deterministic simulation tests (DST) and planted-bug oracle controls (Rule 43 `dst-not-review`,
//! Rule 53 `invariants-are-stated`) for:
//! 1. Bijective SHA-1 <-> BLAKE3 DAG round-trip (`merkle`, 2-pass `pack_write`, `ssh_sign`, linear `VfsTx`)
//! 2. `MerkleVfs::diff_trees` vs naive full-tree flatten oracle (+ 3-way merge & ustar tar export)
//! 3. `BGWL` v1 WAL + `BGOB` v2 / `BGIX` v2 compaction + `BGWS` v1 crash-recovery tearing unsynced bytes

use blaze_git_fetch::{Kind as ObjectKind, Oid, PackLimits, oid_of};
use blaze_hash::{BuildKeyHasher, cap::{Map, Set}};
use blaze_own::{
    Alloc,
    cap::{String as CapString, Vec as CapVec},
    planted::{NoPlant, Planted},
    testing::heap,
};
use blaze_sim::{Config, check};

use crate::{
    ErrorKind,
    guarded::{Guarded, Scratch, guard},
    merge::{MergeOpts, copy_bytes},
    merkle::{
        B3Id, DualAsGitStore, DualId, DualObjectStore, FILE_DOMAIN, SimDualStore, empty_tree_b3,
        empty_tree_dual, encode_git_tree_from_b3, file_b3,
    },
    merkle_vfs::{MerkleDiffKind, MerkleVfs, VfsTx},
    objects::TreeIter,
    pack_write::{
        PackWriteOpts, export_pack_from_dual_store, unpack_pack_into_dual_store_planted,
        unpack_pack_into_store, write_pack_from_store_planted,
    },
    plant::GitEnginePlant,
    slab::{SlabCompression, SlabPayload},
    ssh_sign::{Ed25519SigningKey, SshKeyError, verify_git_commit_ssh},
    storage::{
        MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit_into, encode_tree_into,
        git_tree_name_cmp,
    },
    wal::{
        DualIndex, SlabV2Reader, WAL_HEADER_LEN, WalEntry, WalReader, WorkspaceSuperblock,
        compact_wal_to_slab_v2, encode_record_v2, wal_header,
    },
};

fn test_alloc() -> Alloc<'static> {
    heap().alloc()
}

fn test_sig(ts: i64) -> Signature<'static> {
    Signature { name: "Blaze VFS", email: "vfs@ix.dev", timestamp: ts, tz: "+0000" }
}

#[test]
fn nfs_write_requires_an_exact_record_before_mutation() {
    use crate::{nfs3::handle_rpc_call, vfs::{LazyVfs, ROOT_INO, VfsOpts}};

    let alloc = test_alloc();
    let store = MemStore::new(alloc);
    let mut vfs = LazyVfs::new(None, VfsOpts::DEFAULT, alloc);
    let (ino, _) = vfs.create(ROOT_INO, "f", 0o644, true, 1, &store).unwrap();
    let mut reply = Scratch::new_in(alloc);
    let mut call = [0u8; 80];
    // CALL, RPC v2, NFS v3 WRITE, two AUTH_NONE fields, file handle,
    // zero offset, count 1, UNSTABLE, opaque one-byte payload.
    call[8..12].copy_from_slice(&2u32.to_be_bytes());
    call[12..16].copy_from_slice(&100_003u32.to_be_bytes());
    call[16..20].copy_from_slice(&3u32.to_be_bytes());
    call[20..24].copy_from_slice(&7u32.to_be_bytes());
    call[40..44].copy_from_slice(&8u32.to_be_bytes());
    call[44..52].copy_from_slice(&ino.to_be_bytes());
    call[63] = 1;
    call[71] = 1;
    call[72] = b'a';
    for (at, byte, len) in [(63, 2, 76), (67, 3, 76), (68, 255, 76), (75, 1, 76), (75, 0, 80), (75, 0, 75)] {
        let mut bad = call;
        bad[at] = byte;
        with alloc = alloc {
            handle_rpc_call(&bad[..len], &mut vfs, &store, 2, &mut reply);
        }
        assert_eq!(reply.len(), 24);
        assert_eq!(&reply[20..], &4u32.to_be_bytes()); // GARBAGE_ARGS
        assert_eq!(vfs.getattr(ino, &store).unwrap().size, 0);
    }
    with alloc = alloc {
        handle_rpc_call(&call[..76], &mut vfs, &store, 2, &mut reply);
    }
    assert_eq!(&reply[24..28], &0u32.to_be_bytes());
    // The committed field immediately precedes the eight-byte write verifier.
    assert_eq!(&reply[reply.len() - 12..reply.len() - 8], &0u32.to_be_bytes()); // UNSTABLE
    assert_eq!(vfs.getattr(ino, &store).unwrap().size, 1);

    // SETATTR size=0 with the ctime from before WRITE must leave the byte intact.
    let mut truncate = [0u8; 96];
    truncate[..52].copy_from_slice(&call[..52]);
    truncate[23] = 2;
    truncate[67] = 1; // size follows
    truncate[87] = 1; // guard follows
    truncate[91] = 1; // old ctime
    with alloc = alloc {
        handle_rpc_call(&truncate, &mut vfs, &store, 3, &mut reply);
    }
    assert_eq!(&reply[24..28], &10002u32.to_be_bytes()); // NOT_SYNC
    assert_eq!(vfs.getattr(ino, &store).unwrap().size, 1);

    // UNCHECKED CREATE with no size attribute must preserve the existing data.
    let mut create = [0u8; 88];
    create[..44].copy_from_slice(&call[..44]);
    create[23] = 8;
    create[44..52].copy_from_slice(&ROOT_INO.to_be_bytes());
    create[55] = 1;
    create[56] = b'f';
    with alloc = alloc {
        handle_rpc_call(&create, &mut vfs, &store, 4, &mut reply);
    }
    assert_eq!(&reply[24..28], &0u32.to_be_bytes());
    assert_eq!(vfs.getattr(ino, &store).unwrap().size, 1);
}

// ---------------------------------------------------------------------------
// 1. Bijective SHA-1 <-> BLAKE3 DAG Round-Trip DST + Planted Controls
// ---------------------------------------------------------------------------

/// The invariant: every Git DAG (blobs, nested trees with tricky Git sort pairs `a`/`a-b`/`a/x`,
/// executables, symlinks, submodules, merge commits, signed/extra-header commits, annotated tags)
/// survives PACK v2 -> 2-pass `DualObjectStore` ingest -> `MerkleVfs` edits + linear `VfsTx`
/// signed commits -> zero-rehash PACK v2 export with exact SHA-1 bijection, canonical Git tree
/// ordering, verbatim commit/tag headers, and Blaze `FILE_DOMAIN` leaf BLAKE3 equality.
fn run_bijective_dag_roundtrip<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();
    check(Config::cases(48), |tape| {
        let mut git_src = MemStore::new(alloc);
        let mut all_src_oids = with alloc = alloc { Scratch::new() };

        // Build tricky blobs (empty, text, binary, symlink target).
        let n_blobs = tape.int_in(3usize..=6, "blobs");
        let mut blob_oids = with alloc = alloc { Scratch::new() };
        let mut blob_bodies = with alloc = alloc { Scratch::new() };
        for i in 0..n_blobs {
            let len = if i == 0 { 0 } else { tape.int_in(1usize..=120, "blob_len") };
            with alloc = alloc {
                let mut body = Scratch::with_capacity(len);
                for j in 0..len {
                    body.push((i * 37 + j * 13 + tape.index(16, "b")).to_le_bytes()[0]);
                }
                let oid = git_src.write_object(ObjectKind::Blob, &body).expect("write blob");
                blob_oids.push(oid);
                blob_bodies.push(body);
                all_src_oids.push(oid);
            }
        }

        // Build nested subdirectory `a/` with tricky sibling names `a-b` and `a.txt` so
        // `git_tree_name_cmp` puts `a-b` BEFORE dir `a` (since '-' = 0x2d < '/' = 0x2f)!
        let mut sub_tree_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            encode_tree_into(
                &[
                    TreeBuildEntry { mode: 0o100644, name: b"x.rs", oid: blob_oids[1] },
                    TreeBuildEntry { mode: 0o100755, name: b"run.sh", oid: blob_oids[2] },
                ],
                &mut sub_tree_buf,
            )
            .expect("encode sub tree");
        }
        let sub_tree_oid = git_src.write_object(ObjectKind::Tree, &sub_tree_buf).expect("sub tree");
        with alloc = alloc { all_src_oids.push(sub_tree_oid); }

        let submod_oid = Oid([0x42u8; 20]);
        let mut root_tree_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            encode_tree_into(
                &[
                    TreeBuildEntry { mode: 0o100644, name: b"a-b", oid: blob_oids[0] },
                    TreeBuildEntry { mode: 0o040000, name: b"a", oid: sub_tree_oid },
                    TreeBuildEntry { mode: 0o120000, name: b"link", oid: blob_oids[1] },
                    TreeBuildEntry { mode: 0o160000, name: b"submod", oid: submod_oid },
                ],
                &mut root_tree_buf,
            )
            .expect("encode root tree");
        }
        let root_tree_oid = git_src.write_object(ObjectKind::Tree, &root_tree_buf).expect("root tree");
        with alloc = alloc { all_src_oids.push(root_tree_oid); }

        // Commit 1 (initial) + Commit 2 (extra headers: encoding + gpgsig) + Commit 3 (merge).
        let mut c1_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            encode_commit_into(root_tree_oid, &[], test_sig(1_700_000_001), test_sig(1_700_000_001), "init\n", &mut c1_buf);
        }
        let c1_oid = git_src.write_object(ObjectKind::Commit, &c1_buf).expect("c1");
        with alloc = alloc { all_src_oids.push(c1_oid); }

        // Commit 2 with extra headers (`encoding` + multiline `gpgsig`).
        let mut c2_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            c2_buf.extend_from_slice(b"tree ");
            c2_buf.extend_from_slice(&root_tree_oid.hex());
            c2_buf.extend_from_slice(b"\nparent ");
            c2_buf.extend_from_slice(&c1_oid.hex());
            c2_buf.extend_from_slice(b"\nauthor Blaze <vfs@ix.dev> 1700000002 +0000\n");
            c2_buf.extend_from_slice(b"committer Blaze <vfs@ix.dev> 1700000002 +0000\n");
            c2_buf.extend_from_slice(b"encoding ISO-8859-1\n");
            c2_buf.extend_from_slice(b"gpgsig -----BEGIN SSH SIGNATURE-----\n U1NIU0lH\n -----END SSH SIGNATURE-----\n");
            c2_buf.extend_from_slice(b"\nsigned commit\n");
        }
        let c2_oid = git_src.write_object(ObjectKind::Commit, &c2_buf).expect("c2");
        with alloc = alloc { all_src_oids.push(c2_oid); }

        // Merge commit (2 parents: c2 and c1).
        let mut c3_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            encode_commit_into(
                root_tree_oid,
                &[c2_oid, c1_oid],
                test_sig(1_700_000_003),
                test_sig(1_700_000_003),
                "merge\n",
                &mut c3_buf,
            );
        }
        let c3_oid = git_src.write_object(ObjectKind::Commit, &c3_buf).expect("c3");
        with alloc = alloc { all_src_oids.push(c3_oid); }

        // Annotated tag pointing to c3.
        let mut tag_buf = Scratch::new_in(alloc);
        with alloc = alloc {
            tag_buf.extend_from_slice(b"object ");
            tag_buf.extend_from_slice(&c3_oid.hex());
            tag_buf.extend_from_slice(b"\ntype commit\ntag v1.0\ntagger Blaze <vfs@ix.dev> 1700000004 +0000\n\nrelease\n");
        }
        let tag_oid = git_src.write_object(ObjectKind::Tag, &tag_buf).expect("tag");
        with alloc = alloc { all_src_oids.push(tag_oid); }

        // Emit Git PACK v2 in reverse order (tag -> commits -> trees -> blobs) to stress 2-pass ingest!
        all_src_oids.reverse();
        let mut pack_in = Scratch::new_in(alloc);
        write_pack_from_store_planted(&git_src, &all_src_oids, PackWriteOpts::FAST, alloc, &mut pack_in, NoPlant)
            .expect("write src pack");

        // 2-pass streaming ingest into DualObjectStore!
        let mut dual_store = SimDualStore::new(alloc);
        let stats = unpack_pack_into_dual_store_planted(
            &pack_in,
            &mut dual_store,
            PackLimits::SHIPPED,
            alloc,
            plant,
        )
        .expect("dual unpack");
        assert!(stats.blobs_unpacked >= 1);
        assert!(stats.trees_unpacked >= 2);
        assert_eq!(stats.commits_unpacked, 3);
        assert_eq!(stats.tags_unpacked, 1);

        // Verify leaf blob B3Id == Blaze FILE_DOMAIN bit-for-bit!
        for (oid, body) in blob_oids.iter().zip(blob_bodies.iter()) {
            let b3 = dual_store.sha1_to_b3(oid).expect("blob in dual store");
            assert_eq!(b3, file_b3(body.as_slice()));
            assert_eq!(b3.0, blaze_blake3::derive_key(FILE_DOMAIN, body.as_slice()));
        }

        // Verify c2 verbatim extra headers survived!
        let c2_b3 = dual_store.sha1_to_b3(&c2_oid).expect("c2 present");
        let mut c2_roundtrip = Scratch::new_in(alloc);
        let k = with alloc = alloc { dual_store.read_git_body_by_b3(&c2_b3, &mut c2_roundtrip) }
            .expect("read c2");
        assert_eq!(k, Some(ObjectKind::Commit));
        assert_eq!(c2_roundtrip.as_slice(), c2_buf.as_slice(), "commit extra headers must survive verbatim");

        // Perform a CoW Merkle edit (via put_file_planted) + linear signed VfsTx commit!
        let root_b3 = dual_store.sha1_to_b3(&root_tree_oid).expect("root tree b3");
        let edited_root = MerkleVfs::put_file_planted(
            &mut dual_store,
            root_b3,
            "a/new.rs",
            0o100644,
            b"pub fn hi() -> u32 { 42 }\n",
            alloc,
            plant,
        )
        .expect("put_file_planted");

        // Verify edited_root's SHA-1 actually equals oid_of(Tree, encoded_git_tree)!
        let mut edited_git_tree = Scratch::new_in(alloc);
        {
            let mut tree_buf = Scratch::new_in(alloc);
            let view = with alloc = alloc { dual_store.read_tree_b3_into(&edited_root.b3, &mut tree_buf) }
                .expect("read edited tree")
                .expect("present");
            with alloc = alloc { encode_git_tree_from_b3(&view, &mut edited_git_tree) }
                .expect("encode git tree");
            // Check canonical Git tree sort order invariant!
            let mut iter = TreeIter::new(edited_root.sha1, &edited_git_tree);
            let mut prev: Option<(&[u8], bool)> = None;
            while let Some(e) = iter.next_entry().expect("tree iter") {
                if let Some((pn, pd)) = prev {
                    assert!(
                        git_tree_name_cmp(pn, pd, e.name, e.is_dir())
                            == core::cmp::Ordering::Less,
                        "tree entries violated git_tree_name_cmp order"
                    );
                }
                prev = Some((e.name, e.is_dir()));
            }
        }
        assert_eq!(
            edited_root.sha1,
            oid_of(ObjectKind::Tree, &edited_git_tree),
            "edited tree SHA-1 must match canonical Git tree hash"
        );

        // Also test linear VfsTx + native Ed25519 SSHSIG commit signing!
        let mut seed = [0u8; 32];
        for (idx, b) in (0u8..).zip(seed.iter_mut()) {
            *b = idx.wrapping_mul(7).wrapping_add(u8::try_from(tape.below(255, "k")).expect("draw below 255"));
        }
        let signing_key = Ed25519SigningKey::from_seed(seed);
        let c3_b3 = dual_store.sha1_to_b3(&c3_oid).expect("c3 b3");
        let mut tx = VfsTx::begin(
            DualId { b3: c3_b3, sha1: c3_oid },
            edited_root,
            "refs/heads/main",
            alloc,
        );
        tx.put_file(&mut dual_store, "notes/readme.md", 0o100644, b"# virtual-first\n", alloc)
            .expect("tx put");
        let committed = tx
            .commit(
                &mut dual_store,
                test_sig(1_700_000_010),
                test_sig(1_700_000_010),
                "signed tx commit\n",
                Some(&signing_key),
                alloc,
            )
            .expect("tx commit");
        assert!(committed.signed);

        // Verify the Ed25519 SSH signature using `blaze_ed25519::verify`!
        let mut signed_commit_bytes = Scratch::new_in(alloc);
        assert_eq!(
            with alloc = alloc { dual_store.read_git_body_by_b3(&committed.commit.b3, &mut signed_commit_bytes) }
                .expect("read signed commit"),
            Some(ObjectKind::Commit)
        );
        let verified_pk = verify_git_commit_ssh(&signed_commit_bytes, alloc)
            .expect("Ed25519 SSHSIG must verify via blaze-ed25519");
        assert_eq!(&verified_pk, signing_key.public_key());

        // Export ALL objects from DualObjectStore via zero-rehash PACK v2 and unpack into fresh MemStore!
        let mut dual_ids = Scratch::new_in(alloc);
        with alloc = alloc { dual_store.list_dual_ids(&mut dual_ids) }.expect("list dual");
        let export_oids = with alloc = alloc {
            let mut oids = Scratch::with_capacity(dual_ids.len());
            oids.extend_from_iter(dual_ids.iter().map(|d| d.sha1));
            oids
        };
        let mut pack_out = Scratch::new_in(alloc);
        export_pack_from_dual_store(&dual_store, &export_oids, PackWriteOpts::FAST, alloc, &mut pack_out)
            .expect("export pack");

        let mut git_dst = MemStore::new(alloc);
        unpack_pack_into_store(&pack_out, &mut git_dst, PackLimits::SHIPPED, alloc)
            .expect("unpack exported pack into Git MemStore");

        // Oracle: every single exported object matches Oid::of AND original Git objects are bit-identical!
        let mut body_check = Scratch::new_in(alloc);
        let mut orig_check = Scratch::new_in(alloc);
        for &oid in all_src_oids.iter() {
            let k1 = with alloc = alloc { git_src.read_object_into(&oid, &mut orig_check) }
                .expect("src").expect("present");
            let k2 = with alloc = alloc { git_dst.read_object_into(&oid, &mut body_check) }
                .expect("dst").expect("present");
            assert_eq!(k1, k2);
            assert_eq!(orig_check.as_slice(), body_check.as_slice());
            assert_eq!(oid_of(k2, &body_check), oid);
        }
        assert!(git_dst.has_object(&committed.commit.sha1));
    });
}

#[test]
fn object_lists_preserve_the_callers_prefix() {
    let alloc = test_alloc();
    let store = SimDualStore::new(alloc);
    let tree = empty_tree_dual();
    let mut ids = Scratch::from_slice_in(&[tree, DualId::ZERO], alloc);
    let mut oids = Scratch::from_slice_in(&[tree.sha1, DualId::ZERO.sha1], alloc);
    with alloc = alloc {
        store.list_dual_ids(&mut ids).expect("list dual IDs");
        DualAsGitStore::new(&store).list_oids_into(&mut oids).expect("list Git IDs");
    }
    assert_eq!(ids.as_slice(), &[tree, DualId::ZERO, tree]);
    assert_eq!(oids.as_slice(), &[tree.sha1, DualId::ZERO.sha1, tree.sha1]);
}

#[test]
fn bijective_sha1_blake3_dag_roundtrip_dst() {
    run_bijective_dag_roundtrip(NoPlant);
}

#[test]
#[should_panic]
fn the_oracle_catches_wrong_tree_sort_order() {
    run_bijective_dag_roundtrip(GitEnginePlant::WrongTreeSortOrder);
}

#[test]
#[should_panic]
fn the_oracle_catches_drop_commit_extra_headers() {
    run_bijective_dag_roundtrip(GitEnginePlant::DropCommitExtraHeaders);
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_sha1_recompute_on_tree_edit() {
    run_bijective_dag_roundtrip(GitEnginePlant::SkipSha1RecomputeOnTreeEdit);
}

#[test]
fn openssh_private_key_roundtrip_and_refuses_encrypted_or_hardware_keys() {
    let alloc = test_alloc();
    with alloc = alloc {
        let key = Ed25519SigningKey::from_seed([0x5au8; 32]);
        let pem = key.encode_openssh_private_key("blaze@test", 0x1122_3344).expect("encode private key");
        let parsed = Ed25519SigningKey::parse_openssh_private_key(pem.as_str().as_bytes(), alloc)
            .expect("round-trip unencrypted openssh key");
        assert_eq!(parsed.public_key(), key.public_key());
        assert_eq!(parsed.seed(), key.seed());

        let pub_line = key.encode_openssh_public_key("blaze@test").expect("encode public key");
        assert!(pub_line.as_str().starts_with("ssh-ed25519 AAAA"));

        // Encrypted private key header (`aes256-ctr` + `bcrypt`) must be refused without blocking!
        let mut enc_raw = Scratch::new();
        enc_raw.extend_from_slice(b"openssh-key-v1\0");
        for s in [b"aes256-ctr".as_slice(), b"bcrypt".as_slice(), b"".as_slice()] {
            enc_raw.extend_from_slice(&u32::try_from(s.len()).expect("small blob").to_be_bytes());
            enc_raw.extend_from_slice(s);
        }
        enc_raw.extend_from_slice(&1u32.to_be_bytes());
        let mut pub_blob = Scratch::new();
        pub_blob.extend_from_slice(&(11u32).to_be_bytes());
        pub_blob.extend_from_slice(b"ssh-ed25519");
        pub_blob.extend_from_slice(&(32u32).to_be_bytes());
        pub_blob.extend_from_slice(key.public_key());
        enc_raw.extend_from_slice(&u32::try_from(pub_blob.len()).expect("small blob").to_be_bytes());
        enc_raw.extend_from_slice(&pub_blob);
        enc_raw.extend_from_slice(&0u32.to_be_bytes());

        let b64 = crate::ssh_sign::encode_base64(&enc_raw).expect("bounded SSH key");
        let enc_pem = crate::guarded::format_scratch(
            alloc,
            format_args!(
                "-----BEGIN OPENSSH PRIVATE KEY-----\n{}\n-----END OPENSSH PRIVATE KEY-----\n",
                core::str::from_utf8(&b64).expect("ASCII base64"),
            ),
        );
        assert_eq!(
            Ed25519SigningKey::parse_openssh_private_key(enc_pem.0.as_str().as_bytes(), alloc),
            Err(SshKeyError::EncryptedPassphraseRequired)
        );
    }
}

// ---------------------------------------------------------------------------
// 2. Merkle Diff Oracle DST + 3-Way Merge + Tar Export + Planted Control
// ---------------------------------------------------------------------------

/// The reference model: flattens a `B3Tree` completely into sorted `(path, mode, b3)` rows.
struct FlatRow<'a>(Guarded<'a, CapString>, u32, B3Id);

fn naive_flatten_b3_tree<'a>(
    store: &SimDualStore<'a>,
    root: B3Id,
    prefix: &str,
    out: &mut CapVec<FlatRow<'a>>,
) using alloc: Alloc<'a> {
    if root == empty_tree_b3() {
        return;
    }
    let mut buf = Scratch::new();
    let Some(view) = store.read_tree_b3_into(&root, &mut buf).expect("read tree") else {
        return;
    };
    for i in 0..view.len() {
        let e = view.entry(i).expect("entry");
        let name = core::str::from_utf8(e.name).expect("utf8");
        let mut full = guard(CapString::with_capacity(prefix.len() + 1 + name.len()), alloc);
        if !prefix.is_empty() {
            full.0.push_str(prefix);
            full.0.push('/');
        }
        full.0.push_str(name);
        if e.is_dir() {
            naive_flatten_b3_tree(store, e.child_b3, full.0.as_str(), out);
        } else {
            out.push(FlatRow(full, e.mode, e.child_b3));
        }
    }
}

const PATHS: [&str; 9] = [
    "a",
    "a-b",
    "a/x.rs",
    "a/y.rs",
    "dir/sub/f1.txt",
    "dir/sub/f2.txt",
    "dir/other.sh",
    "root.toml",
    "sym",
];

/// The refinement: `MerkleVfs::diff_trees(A, B)` equals the naive full-tree flatten diff over
/// arbitrary random edits, mode flips, deletes, renames, and file<->dir swaps.
fn run_merkle_diff_oracle<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();
    check(Config::cases(80), |tape| {
        let mut store = SimDualStore::new(alloc);
        let mut root_a = empty_tree_dual();

        // Populate tree A.
        let n_init = tape.int_in(1usize..=6, "init_ops");
        for _ in 0..n_init {
            let p = PATHS[tape.index(PATHS.len(), "init_path")];
            let mode = match tape.below(3, "init_mode") {
                0 => 0o100644,
                1 => 0o100755,
                _ => 0o120000,
            };
            let content_id = u8::try_from(tape.below(8, "init_content")).expect("draw below 8");
            let body = [b'a' + content_id, b'\n'];
            if let Ok(next) = MerkleVfs::put_file(&mut store, root_a.b3, p, mode, &body, alloc) {
                root_a = next;
            }
        }

        // Mutate tree A into tree B with random edits, mode changes, deletes, renames, file<->dir swaps!
        let mut root_b = root_a;
        let n_mut = tape.int_in(1usize..=8, "mut_ops");
        for _ in 0..n_mut {
            match tape.below(4, "op") {
                0 => {
                    // Put or modify content / mode (including pure mode-only flip on identical content!).
                    let p = PATHS[tape.index(PATHS.len(), "put_path")];
                    let mode = if tape.coin("exec") { 0o100755 } else { 0o100644 };
                    let content_id = u8::try_from(tape.below(8, "mut_content")).expect("draw below 8");
                    let body = [b'a' + content_id, b'\n'];
                    if let Ok(next) = MerkleVfs::put_file(&mut store, root_b.b3, p, mode, &body, alloc) {
                        root_b = next;
                    }
                }
                1 => {
                    // Explicit mode-only flip on an existing file (guarantees planted bug control hits!).
                    let p = PATHS[tape.index(PATHS.len(), "flip_path")];
                    let mut existing = Scratch::new_in(alloc);
                    let result = with alloc = alloc {
                        MerkleVfs::read_file(&store, root_b.b3, p, &mut existing)
                    };
                    if let Ok(Some(ent)) = result {
                        let new_mode = if ent.mode == 0o100644 { 0o100755 } else { 0o100644 };
                        if let Ok(next) = MerkleVfs::put_file(&mut store, root_b.b3, p, new_mode, &existing, alloc) {
                            root_b = next;
                        }
                    }
                }
                2 => {
                    // Delete path (triggers empty-dir pruning!).
                    let p = PATHS[tape.index(PATHS.len(), "rm_path")];
                    if let Ok(next) = MerkleVfs::remove_path(&mut store, root_b.b3, p, true, alloc) {
                        root_b = next;
                    }
                }
                _ => {
                    // Rename path!
                    let src = PATHS[tape.index(PATHS.len(), "mv_src")];
                    let dst = PATHS[tape.index(PATHS.len(), "mv_dst")];
                    if let Ok(next) = MerkleVfs::rename_path(&mut store, root_b.b3, src, dst, alloc) {
                        root_b = next;
                    }
                }
            }
        }

        // Run fast MerkleVfs::diff_trees_planted.
        let fast_diff = with alloc = alloc {
            let mut fast_diff = Scratch::new();
            MerkleVfs::diff_trees_planted(&store, root_a.b3, root_b.b3, &mut fast_diff, plant)
                .expect("diff_trees");
            fast_diff
        };

        // Compute naive full-tree flatten reference diff!
        with alloc = alloc {
        let mut flat_a = Scratch::new();
        let mut flat_b = Scratch::new();
        naive_flatten_b3_tree(&store, root_a.b3, "", &mut flat_a);
        naive_flatten_b3_tree(&store, root_b.b3, "", &mut flat_b);
        flat_a.sort_unstable_by(|x, y| x.0.0.as_str().cmp(y.0.0.as_str()));
        flat_b.sort_unstable_by(|x, y| x.0.0.as_str().cmp(y.0.0.as_str()));

        let mut expected = Scratch::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < flat_a.len() || j < flat_b.len() {
            let ord = match (i < flat_a.len(), j < flat_b.len()) {
                (true, true) => flat_a[i].0.0.as_str().cmp(flat_b[j].0.0.as_str()),
                (true, false) => core::cmp::Ordering::Less,
                (false, true) => core::cmp::Ordering::Greater,
                (false, false) => break,
            };
            match ord {
                core::cmp::Ordering::Less => {
                    expected.push((
                        flat_a[i].0.0.as_str(),
                        MerkleDiffKind::Removed,
                        flat_a[i].1,
                        0,
                        Some(flat_a[i].2),
                        None,
                    ));
                    i += 1;
                }
                core::cmp::Ordering::Greater => {
                    expected.push((
                        flat_b[j].0.0.as_str(),
                        MerkleDiffKind::Added,
                        0,
                        flat_b[j].1,
                        None,
                        Some(flat_b[j].2),
                    ));
                    j += 1;
                }
                core::cmp::Ordering::Equal => {
                    if flat_a[i].2 != flat_b[j].2 || flat_a[i].1 != flat_b[j].1 {
                        let kind = if (flat_a[i].1 & 0o170000) != (flat_b[j].1 & 0o170000) {
                            MerkleDiffKind::TypeChanged
                        } else if flat_a[i].2 == flat_b[j].2 {
                            MerkleDiffKind::ModeChanged
                        } else {
                            MerkleDiffKind::Modified
                        };
                        expected.push((
                            flat_a[i].0.0.as_str(),
                            kind,
                            flat_a[i].1,
                            flat_b[j].1,
                            Some(flat_a[i].2),
                            Some(flat_b[j].2),
                        ));
                    }
                    i += 1;
                    j += 1;
                }
            }
        }

        assert_eq!(fast_diff.len(), expected.len(), "diff entry count mismatch");
        for (got, want) in fast_diff.iter().zip(expected.iter()) {
            assert_eq!(got.path.as_str(), want.0);
            assert_eq!(got.kind, want.1);
            assert_eq!(got.old_mode, want.2);
            assert_eq!(got.new_mode, want.3);
            assert_eq!(got.old_b3, want.4);
            assert_eq!(got.new_b3, want.5);
        }
        }
    });
}

#[test]
fn merkle_diff_matches_naive_flatten_oracle_dst() {
    run_merkle_diff_oracle(NoPlant);
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_diff_when_mode_changed() {
    run_merkle_diff_oracle(GitEnginePlant::SkipDiffWhenModeChanged);
}

#[test]
fn merkle_tree_requires_unique_names_exact_layout_and_representable_totals() {
    use crate::merkle::{B3TreeBuildEntry, B3TreeView, B3_TREE_HEADER_LEN, blob_dual_id, encode_b3_tree};
    let alloc = test_alloc();
    with alloc = alloc {
        let mut buf = Scratch::new();
        let id = blob_dual_id(b"x");
        let file = B3TreeBuildEntry {
            mode: 0o100644, name: b"a", child_b3: id.b3, child_sha1: id.sha1,
            subtree_files: 1, subtree_bytes: 1,
        };
        let sibling = B3TreeBuildEntry { name: b"a-b", ..file };
        let dir = B3TreeBuildEntry {
            mode: 0o040000, name: b"a", child_b3: empty_tree_b3(), child_sha1: empty_tree_dual().sha1,
            subtree_files: 0, subtree_bytes: 0,
        };
        assert!(encode_b3_tree(&[file, sibling, dir], &mut buf).is_err());
        let large = B3TreeBuildEntry { subtree_bytes: u64::MAX, ..sibling };
        assert_eq!(encode_b3_tree(&[file, large], &mut buf).unwrap_err().kind, ErrorKind::BudgetExceeded);
        let valid = encode_b3_tree(&[file], &mut buf).unwrap();
        assert_eq!(B3TreeView::parse(&buf).unwrap().compute_b3().unwrap(), valid.b3);
        buf[B3_TREE_HEADER_LEN + 10] = 1;
        assert!(B3TreeView::parse(&buf).is_err());
        buf[B3_TREE_HEADER_LEN + 10] = 0;
        buf.push(0);
        assert!(B3TreeView::parse(&buf).is_err());
    }
}

#[test]
fn merkle_dual_write_validates_both_ids_and_commit_headers_before_deduplication() {
    use crate::merkle::{B3CommitView, build_b3_commit};
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    with alloc = alloc {
        let mut buf = Scratch::new();
        let id = build_b3_commit(empty_tree_dual(), &[], test_sig(1), test_sig(1), "m", &mut buf).unwrap();
        store.write_raw_dual(id, ObjectKind::Commit, &buf).unwrap();
        let wrong = DualId { sha1: empty_tree_dual().sha1, ..id };
        assert!(store.write_raw_dual(wrong, ObjectKind::Commit, &buf).is_err());
        buf[34] = 1;
        assert!(B3CommitView::parse(&buf).is_err());
        buf[34] = 0;
        buf.push(b'x');
        assert!(store.write_raw_dual(id, ObjectKind::Commit, &buf).is_err());
        assert_eq!(store.b3_to_sha1(&id.b3), Some(id.sha1));
    }
}

#[test]
fn merkle_symlinks_resolve_relative_to_their_containing_directory() {
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    let root = MerkleVfs::put_file(&mut store, empty_tree_b3(), "link", 0o120000, b"./README", alloc).unwrap();
    let nested = MerkleVfs::put_file(&mut store, root.b3, "dir/link", 0o120000, b"../README", alloc).unwrap();
    assert!(MerkleVfs::rename_path(&mut store, nested.b3, "dir/link", "escape", alloc).is_err());
    assert!(MerkleVfs::lookup(&store, nested.b3, "dir/link", alloc).unwrap().is_some());
    assert!(MerkleVfs::put_file(&mut store, root.b3, "link", 0o120000, b"../README", alloc).is_err());
    // The first component may resolve to the root, even from a nested directory.
    assert!(MerkleVfs::put_file(&mut store, root.b3, "dir/link", 0o120000, b"alias/../x", alloc).is_err());
}

#[test]
fn merkle_directory_moves_preserve_contents_and_reject_invalid_paths() {
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    let root = MerkleVfs::put_file(&mut store, empty_tree_b3(), "a/x", 0o100644, b"x", alloc).unwrap();
    for path in ["/a", "a/", "a//x", "a/..", "a/.GiT", "a/.BGit", "a/.GitModules/x", "a\\x", "a\0x", "C:/x"] {
        assert!(MerkleVfs::lookup(&store, root.b3, path, alloc).is_err());
    }
    let path = "a/.GitModules";
    for mode in [0o100644, 0o100755] {
        let tree = MerkleVfs::put_file(&mut store, root.b3, path, mode, b"x", alloc).unwrap();
        assert_eq!(MerkleVfs::lookup(&store, tree.b3, path, alloc).unwrap().unwrap().mode, mode);
    }
    assert!(MerkleVfs::put_file(&mut store, root.b3, path, 0o120000, b"x", alloc).is_err());
    assert!(MerkleVfs::mkdir(&mut store, root.b3, path, alloc).is_err());
    assert!(MerkleVfs::rename_path(&mut store, root.b3, "a", ".gitmodules", alloc).is_err());
    let root = MerkleVfs::mkdir(&mut store, root.b3, "b", alloc).unwrap();
    let moved = MerkleVfs::rename_path(&mut store, root.b3, "a", "b", alloc).unwrap();
    assert!(MerkleVfs::lookup(&store, moved.b3, "b/x", alloc).unwrap().is_some());
    let synced = MerkleVfs::sync_path_between_trees(&mut store, moved.b3, root.b3, "b", alloc).unwrap();
    assert!(MerkleVfs::lookup(&store, synced.b3, "b/x", alloc).unwrap().is_some());
    assert!(MerkleVfs::rename_path(&mut store, synced.b3, "a", "b", alloc).is_err());
}

#[test]
fn merkle_merge_refuses_a_missing_blob() {
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    let base = empty_tree_b3();
    let ours = MerkleVfs::put_file(&mut store, base, "x", 0o100644, b"ours", alloc).unwrap();
    let missing = crate::merkle::blob_dual_id(b"theirs");
    let entry = crate::merkle::B3TreeBuildEntry {
        mode: 0o100644,
        name: b"x",
        child_b3: missing.b3,
        child_sha1: missing.sha1,
        subtree_files: 1,
        subtree_bytes: 6,
    };
    let theirs = store.write_tree(&[entry], alloc).unwrap();
    let result = MerkleVfs::merge_trees(&mut store, base, ours.b3, theirs.b3, MergeOpts::DEFAULT, alloc);
    assert!(matches!(result, Err(crate::vfs::VfsError::Io(e)) if e.kind == ErrorKind::Missing));
}

#[test]
fn merkle_merge_groups_directory_and_file_before_dotted_sibling() {
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    let base = MerkleVfs::put_file(&mut store, empty_tree_b3(), "a.txt", 0o100644, b"base", alloc)
        .expect("base");
    let ours = MerkleVfs::put_file(&mut store, base.b3, "a/x", 0o100644, b"child", alloc)
        .expect("directory");
    let theirs = MerkleVfs::put_file(&mut store, base.b3, "a", 0o100644, b"file", alloc)
        .expect("file");
    let merged = MerkleVfs::merge_trees(&mut store, base.b3, ours.b3, theirs.b3, MergeOpts::DEFAULT, alloc)
        .expect("merge");
    assert_eq!(merged.conflicts.len(), 1);
    assert_eq!(merged.conflicts[0].path(), "a");
    assert_eq!(merged.tree.b3, ours.b3);
}

#[test]
fn merkle_merge_and_ustar_tar_export_work() {
    let alloc = test_alloc();
    let mut store = SimDualStore::new(alloc);
    let base = MerkleVfs::put_file(&mut store, empty_tree_b3(), "src/lib.rs", 0o100644, b"a\nb\nc\n", alloc)
        .expect("base");
    let base = MerkleVfs::put_file(&mut store, base.b3, "unchanged/big.txt", 0o100644, b"keep\n", alloc)
        .expect("base2");
    let ours = MerkleVfs::put_file(&mut store, base.b3, "src/lib.rs", 0o100644, b"A\nb\nc\n", alloc)
        .expect("ours");
    let theirs = MerkleVfs::put_file(&mut store, base.b3, "src/lib.rs", 0o100644, b"a\nb\nC\n", alloc)
        .expect("theirs");

    let merged = MerkleVfs::merge_trees(&mut store, base.b3, ours.b3, theirs.b3, MergeOpts::DEFAULT, alloc)
        .expect("merge_trees");
    assert!(merged.is_clean());
    assert_eq!(merged.blobs_merged, 1);

    let mut content = Scratch::new_in(alloc);
    with alloc = alloc {
        MerkleVfs::read_file(&store, merged.tree.b3, "src/lib.rs", &mut content).expect("read").expect("merged file");
    }
    assert_eq!(content.as_slice(), b"A\nb\nC\n");

    // Export pure sans-IO POSIX ustar tar and verify header magic, checksum, and EOF blocks!
    let mut tar_bytes = Scratch::new_in(alloc);
    let entries = with alloc = alloc {
        MerkleVfs::export_tar(&store, merged.tree.b3, &mut tar_bytes).expect("export_tar")
    };
    assert!(entries >= 4); // 2 dirs + 2 files
    assert_eq!(tar_bytes.len() % 512, 0);
    assert_eq!(&tar_bytes[257..263], b"ustar\0");
    assert!(tar_bytes[tar_bytes.len() - 1024..].iter().all(|&b| b == 0));
}

// ---------------------------------------------------------------------------
// 3. Crash-Recovery WAL + BGWS Superblock + Compaction DST + Planted Controls
// ---------------------------------------------------------------------------

/// Simulated crashable disk holding separate `durable` (synced) and `live` (unsynced) byte images
/// for `wal.bgwl`, `slab-NNNN.bgob`, `index.bgix`, and `vfs.bgws` (`BGWS` v1).
struct SimCrashDisk<'a> {
    alloc: Alloc<'a>,
    live_wal: Scratch<'a, u8>,
    durable_wal: Scratch<'a, u8>,
    live_bgws: Scratch<'a, u8>,
    durable_bgws: Scratch<'a, u8>,
    live_index: Option<Scratch<'a, u8>>,
    durable_index: Option<Scratch<'a, u8>>,
    durable_slabs: Scratch<'a, (u16, Scratch<'a, u8>)>,
}

impl<'a> SimCrashDisk<'a> {
    fn new(alloc: Alloc<'a>) -> SimCrashDisk<'a> {
        let empty_ws = WorkspaceSuperblock::empty("refs/heads/main", crate::offset(WAL_HEADER_LEN), alloc);
        let mut bgws = Scratch::new_in(alloc);
        empty_ws.encode(&mut bgws).expect("encode init bgws");

        with alloc = alloc {
            let header = wal_header(0);
            SimCrashDisk {
                alloc,
                live_wal: copy_bytes(&header),
                durable_wal: copy_bytes(&header),
                live_bgws: copy_bytes(&bgws),
                durable_bgws: copy_bytes(&bgws),
                live_index: None,
                durable_index: None,
                durable_slabs: Scratch::new(),
            }
        }
    }

    fn sync_wal(&mut self) {
        self.durable_wal.clear();
        with alloc = self.alloc { self.durable_wal.extend_from_slice(&self.live_wal); }
    }

    fn commit_bgws_atomic(&mut self, bytes: &[u8]) {
        self.live_bgws.clear();
        self.durable_bgws.clear();
        with alloc = self.alloc {
            self.live_bgws.extend_from_slice(bytes);
            self.durable_bgws.extend_from_slice(bytes);
        }
    }

    /// Simulates sudden power loss: tears unsynced WAL bytes to a random prefix `[durable..live]`
    /// (and optionally corrupts the torn tail byte), reverting uncommitted metadata!
    fn crash_and_tear(&mut self, keep_unsynced_bytes: usize, corrupt_tail: bool) {
        let durable_len = self.durable_wal.len();
        let extra = self.live_wal.len().saturating_sub(durable_len);
        let torn_len = durable_len + keep_unsynced_bytes.min(extra);
        self.live_wal.truncate(torn_len);
        if corrupt_tail && torn_len > durable_len {
            self.live_wal[torn_len - 1] ^= 0xA5;
        }
        self.live_bgws.clear();
        let alloc = self.alloc;
        with alloc = alloc {
            self.live_bgws.extend_from_slice(&self.durable_bgws);
            self.live_index = self.durable_index.as_ref().map(|di| {
                with alloc = alloc { copy_bytes(di) }
            });
        }
    }
}

/// Read-only recovered view over a `SimCrashDisk`, implementing `DualObjectStore` for verification.
struct RecoveredCrashStore<'d, 'a, P: Planted<GitEnginePlant>> {
    disk: &'d SimCrashDisk<'a>,
    index: Option<DualIndex<'d>>,
    wal_valid_len: u64,
    wal_by_b3: Guarded<'a, Map<B3Id, WalEntry, BuildKeyHasher>>,
    wal_by_sha1: Guarded<'a, Map<Oid, B3Id, BuildKeyHasher>>,
    plant: P,
}

impl<'d, 'a, P: Planted<GitEnginePlant>> RecoveredCrashStore<'d, 'a, P> {
    fn open(disk: &'d SimCrashDisk<'a>, alloc: Alloc<'a>, plant: P) -> Result<(WorkspaceSuperblock<'a>, RecoveredCrashStore<'d, 'a, P>), crate::GitError> {
        let ws = WorkspaceSuperblock::decode(&disk.live_bgws, alloc)?;
        let wal = WalReader::parse(&disk.live_wal, ws.wal_valid_len)?;
        let (wal_by_b3, wal_by_sha1) = with alloc = alloc {
            let mut entries = Scratch::new();
            wal.scan_records_planted(&mut entries, plant)?;
            let mut by_b3 = guard(Map::with_capacity_and_hasher(entries.len(), BuildKeyHasher::default()), alloc);
            let mut by_sha1 = guard(Map::with_capacity_and_hasher(entries.len(), BuildKeyHasher::default()), alloc);
            for &e in entries.iter() {
                by_b3.0.insert(e.id.b3, e);
                by_sha1.0.insert(e.id.sha1, e.id.b3);
            }
            (by_b3, by_sha1)
        };
        let wal_valid_len = ws.wal_valid_len;
        let index = disk.live_index.as_ref()
            .map(|bytes| DualIndex::parse(bytes.as_slice(), 1_000_000))
            .transpose()?;
        Ok((ws, RecoveredCrashStore { disk, index, wal_valid_len, wal_by_b3, wal_by_sha1, plant }))
    }
}

impl<'a, P: Planted<GitEnginePlant>> DualObjectStore<'a> for RecoveredCrashStore<'_, 'a, P> {
    fn has_b3(&self, id: &B3Id) -> bool {
        self.wal_by_b3.0.contains_key(id) || self.index.is_some_and(|idx| idx.lookup_b3(id).is_some())
    }

    fn has_sha1(&self, oid: &Oid) -> bool {
        self.wal_by_sha1.0.contains_key(oid) || self.index.is_some_and(|idx| idx.lookup_sha1(oid).is_some())
    }

    fn b3_to_sha1(&self, id: &B3Id) -> Option<Oid> {
        if let Some(e) = self.wal_by_b3.0.get(id) {
            return Some(e.id.sha1);
        }
        self.index.and_then(|idx| idx.lookup_b3(id)).map(|r| r.id.sha1)
    }

    fn sha1_to_b3(&self, oid: &Oid) -> Option<B3Id> {
        if let Some(&b3) = self.wal_by_sha1.0.get(oid) {
            return Some(b3);
        }
        self.index.and_then(|idx| idx.lookup_sha1(oid)).map(|r| r.id.b3)
    }

    fn read_b3_cap<'s>(
        &'s self,
        id: &B3Id,
        out: &mut CapVec<u8>,
    ) -> Result<Option<(ObjectKind, SlabPayload<'s>)>, crate::GitError> using alloc: Alloc<'a> {
        if let Some(e) = self.wal_by_b3.0.get(id) {
            let wal = WalReader::parse(&self.disk.live_wal, self.wal_valid_len)?;
            let rec = wal.read_at_planted(e.offset, 16 << 20, alloc, out, self.plant)?;
            return Ok(Some((rec.kind, rec.payload)));
        }
        if let Some(row) = self.index.and_then(|idx| idx.lookup_b3(id)) {
            let (_, slab_bytes) = self.disk.durable_slabs.iter().find(|(sid, _)| *sid == row.slab_id)
                .ok_or(crate::GitError { file: crate::GitFile::Slab, at: row.offset, kind: ErrorKind::Missing })?;
            let reader = SlabV2Reader::parse(slab_bytes.as_slice())?;
            let rec = reader.read_at(row.offset, 16 << 20, alloc, out)?;
            if rec.id != row.id || rec.raw_len != row.raw_len {
                return Err(crate::GitError { file: crate::GitFile::Slab, at: row.offset, kind: ErrorKind::ChecksumMismatch });
            }
            return Ok(Some((rec.kind, rec.payload)));
        }
        Ok(None)
    }

    fn blob_len_b3(&self, id: &B3Id) -> Option<u64> {
        if let Some(e) = self.wal_by_b3.0.get(id) {
            return Some(u64::from(e.raw_len));
        }
        self.index.and_then(|idx| idx.lookup_b3(id)).map(|r| u64::from(r.raw_len))
    }

    fn write_raw_dual(&mut self, _id: DualId, _kind: ObjectKind, _canonical_body: &[u8]) -> Result<(), crate::GitError> {
        Err(crate::GitError { file: crate::GitFile::Wal, at: 0, kind: ErrorKind::UnexpectedReply })
    }

    fn list_dual_ids(&self, out: &mut CapVec<DualId>) -> Result<(), crate::GitError> using alloc: Alloc<'a> {
        let start = out.len();
        if let Some(index) = self.index {
            for i in 0..index.len() {
                let id = index.row(i).id;
                if !self.wal_by_b3.0.contains_key(&id.b3) {
                    out.push(id);
                }
            }
        }
        for (_, entry) in self.wal_by_b3.0.iter() {
            out.push(entry.id);
        }
        out[start..].sort_unstable();
        Ok(())
    }
}

/// Recursively verifies every reachable tree and blob in `root` is readable and matches its BLAKE3 digest!
fn verify_reachable_tree<'a, P: Planted<GitEnginePlant>>(
    store: &RecoveredCrashStore<'_, 'a, P>,
    root: B3Id,
    alloc: Alloc<'a>,
) {
    if root == empty_tree_b3() {
        return;
    }
    let mut tree_buf = Scratch::new_in(alloc);
    let view = with alloc = alloc { store.read_tree_b3_into(&root, &mut tree_buf) }
        .expect("read reachable tree")
        .expect("reachable tree must exist after crash");
    assert_eq!(view.compute_b3().expect("compute b3"), root);
    let mut blob_buf = Scratch::new_in(alloc);
    for i in 0..view.len() {
        let e = view.entry(i).expect("entry");
        if e.is_dir() {
            verify_reachable_tree(store, e.child_b3, alloc);
        } else {
            let (kind, payload) = with alloc = alloc { store.read_b3_cap(&e.child_b3, &mut blob_buf) }
                .expect("read reachable blob")
                .expect("reachable blob must exist after crash");
            assert_eq!(kind, ObjectKind::Blob);
            let bytes = match payload {
                SlabPayload::Borrowed(s) => s,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            assert_eq!(file_b3(bytes), e.child_b3, "recovered blob BLAKE3 digest mismatch");
        }
    }
}

const FILES: [&str; 5] = ["src/a.rs", "src/b.rs", "Cargo.toml", "notes/x.md", "bin/run.sh"];

#[test]
fn workspace_superblock_checks_ref_and_committed_alignment() {
    let alloc = test_alloc();
    let mut bytes = Scratch::new_in(alloc);
    let mut ws = WorkspaceSuperblock::empty("refs/heads/topic.lock", crate::offset(WAL_HEADER_LEN), alloc);
    assert!(ws.encode(&mut bytes).is_err());
    ws = WorkspaceSuperblock::empty("refs/heads/main", crate::offset(WAL_HEADER_LEN) + 1, alloc);
    assert!(ws.encode(&mut bytes).is_err());
    ws.wal_valid_len = crate::offset(WAL_HEADER_LEN);
    ws.encode(&mut bytes).expect("valid workspace");
    let end = bytes.len() - 4;
    bytes[234] |= u8::try_from(crate::wal::BGWS_FLAG_DETACHED).expect("flag in low byte");
    let crc = blaze_deflate::crc32(&bytes[..end]);
    bytes[end..].copy_from_slice(&crc.to_le_bytes());
    assert!(WorkspaceSuperblock::decode(&bytes, alloc).is_err());

    // Legacy v1 writers left DETACHED unset when head_ref was empty.
    let detached = WorkspaceSuperblock::empty("", crate::offset(WAL_HEADER_LEN), alloc);
    detached.encode(&mut bytes).unwrap();
    bytes[234] = 0;
    let end = bytes.len() - 4;
    let crc = blaze_deflate::crc32(&bytes[..end]);
    bytes[end..].copy_from_slice(&crc.to_le_bytes());
    assert_eq!(WorkspaceSuperblock::decode(&bytes, alloc).unwrap(), detached);
}

#[test]
fn wal_replay_verifies_identity_and_rolls_back_partial_results() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut wal = copy_bytes(&wal_header(0));
        let id = crate::merkle::blob_dual_id(b"blob");
        for _ in 0..2 {
            encode_record_v2(
                id, ObjectKind::Blob, b"blob", SlabCompression::RawOnly, crate::GitFile::Wal, &mut wal,
            ).expect("append blob");
        }
        let end = wal.len();
        let second = end - crate::wal::RECORD_V2_HEADER_LEN - 4;
        wal[end - 1] ^= 1;
        let mut covered = copy_bytes(&wal[second..second + 64]);
        covered.extend_from_slice(&wal[end - 4..]);
        let crc = blaze_deflate::crc32(&covered);
        wal[second + 64..second + 68].copy_from_slice(&crc.to_le_bytes());
        let mut entries = Scratch::new();
        let reader = WalReader::parse(&wal, crate::offset(end)).expect("WAL header");
        assert!(matches!(reader.scan_records(&mut entries), Err(e) if e.kind == ErrorKind::ChecksumMismatch));
        assert!(entries.is_empty());
        let prefix = WalReader::parse(&wal, crate::offset(second)).expect("committed prefix");
        prefix.scan_records(&mut entries).expect("ignore unsynced bytes");
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].id, id);
    }
}

#[test]
fn dual_index_rejects_rebound_proofs_and_invalid_row_numbers() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut wal = copy_bytes(&wal_header(0));
        encode_record_v2(
            crate::merkle::blob_dual_id(b"a"), ObjectKind::Blob, b"a",
            SlabCompression::RawOnly, crate::GitFile::Wal, &mut wal,
        ).expect("append blob");
        let reader = WalReader::parse(&wal, crate::offset(wal.len())).expect("WAL");
        let mut bytes = compact_wal_to_slab_v2(None, reader, 1, alloc).expect("compact").index_bytes;
        let proof = DualIndex::parse(&bytes, 1).expect("index").proof();
        let end = bytes.len() - 4;
        // The last SHA-1 row number precedes the sole 64-byte dense row.
        bytes[end - 68..end - 64].copy_from_slice(&1u32.to_le_bytes());
        assert!(DualIndex::from_verified(&bytes, proof).is_err());
        let crc = blaze_deflate::crc32(&bytes[..end]);
        bytes[end..].copy_from_slice(&crc.to_le_bytes());
        assert!(DualIndex::parse_header_fast(&bytes, 1).is_err());
        assert!(DualIndex::parse(&bytes, 1).is_err());
    }
}

#[test]
fn wal_compaction_rejects_reuse_of_last_indexed_slab() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut wal = copy_bytes(&wal_header(0));
        encode_record_v2(
            crate::merkle::blob_dual_id(b"first"), ObjectKind::Blob, b"first",
            SlabCompression::RawOnly, crate::GitFile::Wal, &mut wal,
        ).expect("append first blob");
        let reader = WalReader::parse(&wal, crate::offset(wal.len())).expect("first WAL");
        let first = compact_wal_to_slab_v2(None, reader, u16::MAX, alloc).expect("last free slab");
        let index = DualIndex::parse(&first.index_bytes, 1).expect("first index");
        let mut next = first.fresh_wal_bytes;
        encode_record_v2(
            crate::merkle::blob_dual_id(b"second"), ObjectKind::Blob, b"second",
            SlabCompression::RawOnly, crate::GitFile::Wal, &mut next,
        ).expect("append second blob");
        let reader = WalReader::parse(&next, crate::offset(next.len())).expect("second WAL");
        let result = compact_wal_to_slab_v2(Some(index), reader, u16::MAX, alloc);
        assert!(matches!(result, Err(e) if e.kind == ErrorKind::CasMismatch));
    }
}

/// The invariant: crashing and tearing unsynced bytes at any boundary between `BGWL` v1 WAL
/// appends, `BGWS` v1 atomic superblock flips, and `BGOB` v2 / `BGIX` v2 compactions ALWAYS
/// recovers cleanly to either the exact pre-op or post-op state with zero corrupt/missing objects,
/// and any single-bit corruption inside a committed WAL record is refused by CRC-32.
fn run_wal_crash_recovery_dst<P: Planted<GitEnginePlant>>(plant: P) {
    let alloc = test_alloc();

    check(Config::cases(48), |tape| {
        let mut disk = SimCrashDisk::new(alloc);
        let mut mem = SimDualStore::new(alloc);
        let mut committed_root = empty_tree_dual();
        let mut committed_gen = 0u64;
        let mut next_slab_id = 0u16;

        let n_steps = tape.int_in(2usize..=8, "steps");
        for step in 0..n_steps {
            let path = FILES[tape.index(FILES.len(), "path")];
            let len = tape.int_in(4usize..=200, "len");
            let mut body = Scratch::with_capacity_in(len, alloc);
            with alloc = alloc {
                for j in 0..len {
                    body.push(b'a' + u8::try_from((step * 17 + j) % 26).expect("alphabet index"));
                }
            }
            let mode = if path.ends_with(".sh") { 0o100755 } else { 0o100644 };

            // Capture newly written objects from `put_file` by diffing `mem` before/after!
            let mut before_ids = Scratch::new_in(alloc);
            with alloc = alloc { mem.list_dual_ids(&mut before_ids) }.expect("before");
            let before_set = with alloc = alloc {
                let mut set = guard(Set::with_capacity_and_hasher(before_ids.len(), BuildKeyHasher::default()), alloc);
                for d in &before_ids {
                    set.0.insert(d.b3);
                }
                set
            };

            let new_root = MerkleVfs::put_file(&mut mem, committed_root.b3, path, mode, &body, alloc)
                .expect("put_file");

            // Append every newly created object to `live_wal` (unsynced yet!).
            let mut after_ids = Scratch::new_in(alloc);
            with alloc = alloc { mem.list_dual_ids(&mut after_ids) }.expect("after");
            let mut obj_buf = with alloc = alloc { Scratch::new() };
            let comp = if tape.coin("zstd") {
                SlabCompression::AutoZstd
            } else {
                SlabCompression::RawOnly
            };
            for d in &after_ids {
                if before_set.0.contains(&d.b3) {
                    continue;
                }
                with alloc = alloc {
                    let kind = mem.read_canonical_into(&d.b3, &mut obj_buf).expect("read").expect("present");
                    encode_record_v2(*d, kind, &obj_buf, comp, crate::GitFile::Wal, &mut disk.live_wal)
                        .expect("wal append");
                }
            }
            let new_wal_len = crate::offset(disk.live_wal.len());

            // Decide whether power cuts BEFORE wal sync!
            let crash_before_sync = tape.coin("crash_before_sync");
            if plant.has(GitEnginePlant::UpdateSuperblockBeforeWalSync) {
                // Planted bug: persist BGWS BEFORE syncing WAL!
                let mut ws = WorkspaceSuperblock::decode(&disk.durable_bgws, alloc).expect("bgws");
                ws.generation += 1;
                ws.wal_valid_len = new_wal_len;
                ws.work_tree = new_root;
                let mut enc = Scratch::new_in(alloc);
                ws.encode(&mut enc).expect("encode");
                disk.commit_bgws_atomic(&enc);
                if crash_before_sync {
                    let tear = tape.index(32, "tear");
                    disk.crash_and_tear(tear, true);
                    let (rec_ws, rec_store) = RecoveredCrashStore::open(&disk, alloc, plant)
                        .expect("recovery must not fail after crash");
                    verify_reachable_tree(&rec_store, rec_ws.work_tree.b3, alloc);
                    continue;
                }
                disk.sync_wal();
                committed_root = new_root;
                committed_gen += 1;
            } else if crash_before_sync {
                // Proper order: WAL not synced yet -> BGWS NOT updated yet! Power cuts mid-append!
                let tear = tape.index(64, "tear");
                disk.crash_and_tear(tear, true);
                let (rec_ws, rec_store) = RecoveredCrashStore::open(&disk, alloc, plant)
                    .expect("recovery after pre-sync crash must succeed");
                assert_eq!(rec_ws.work_tree, committed_root);
                assert_eq!(rec_ws.generation, committed_gen);
                verify_reachable_tree(&rec_store, rec_ws.work_tree.b3, alloc);
                // Truncate torn unsynced tail back to `wal_valid_len` before continuing (as driver does).
                disk.live_wal.truncate(usize::try_from(rec_ws.wal_valid_len).expect("WAL length inside fixture"));
                disk.sync_wal();
                continue;
            } else {
                // Proper order: sync WAL first, THEN atomically flip BGWS!
                disk.sync_wal();
                let mut ws = WorkspaceSuperblock::decode(&disk.durable_bgws, alloc).expect("bgws");
                ws.generation += 1;
                ws.wal_valid_len = new_wal_len;
                ws.work_tree = new_root;
                let mut enc = Scratch::new_in(alloc);
                ws.encode(&mut enc).expect("encode");
                disk.commit_bgws_atomic(&enc);
                committed_root = new_root;
                committed_gen += 1;
            }

            // Periodically compact WAL -> BGOB v2 + BGIX v2 + fresh WAL!
            if tape.coin("compact") {
                let ws_cur = WorkspaceSuperblock::decode(&disk.durable_bgws, alloc).expect("bgws");
                let existing_idx = disk
                    .durable_index
                    .as_ref()
                    .map(|b| DualIndex::parse(b.as_slice(), 1_000_000).expect("parse idx"));
                let wal_reader = WalReader::parse(&disk.durable_wal, ws_cur.wal_valid_len).expect("wal");
                let compacted = compact_wal_to_slab_v2(existing_idx, wal_reader, next_slab_id, alloc)
                    .expect("compact");
                with alloc = alloc {
                    disk.durable_slabs.push((next_slab_id, copy_bytes(&compacted.slab_bytes)));
                    disk.live_index = Some(copy_bytes(&compacted.index_bytes));
                    disk.durable_index = Some(copy_bytes(&compacted.index_bytes));
                }
                next_slab_id += 1;
                disk.live_wal = with alloc = alloc { copy_bytes(&compacted.fresh_wal_bytes) };
                disk.sync_wal();
                let mut next_ws = ws_cur;
                next_ws.wal_valid_len = crate::offset(WAL_HEADER_LEN);
                let mut enc = Scratch::new_in(alloc);
                next_ws.encode(&mut enc).expect("encode");
                disk.commit_bgws_atomic(&enc);
            }

            // Verify recovery succeeds and entire reachable tree matches!
            let (rec_ws, rec_store) = RecoveredCrashStore::open(&disk, alloc, plant).expect("open");
            assert_eq!(rec_ws.work_tree, committed_root);
            verify_reachable_tree(&rec_store, rec_ws.work_tree.b3, alloc);
        }

        // Finally, inject a 1-bit silent bitflip inside a committed WAL record (if WAL non-empty)
        // and assert CRC-32 refuses it loudly!
        let ws_end = WorkspaceSuperblock::decode(&disk.durable_bgws, alloc).expect("bgws");
        if ws_end.wal_valid_len >= crate::offset(WAL_HEADER_LEN + crate::wal::RECORD_V2_HEADER_LEN) {
            // Flip the CRC itself so the independent dual-ID check cannot mask the plant.
            disk.live_wal[WAL_HEADER_LEN + 64] ^= 0x01;
            let res = RecoveredCrashStore::open(&disk, alloc, plant);
            assert!(
                matches!(res, Err(e) if e.kind == ErrorKind::ChecksumMismatch),
                "expected ChecksumMismatch on corrupted committed WAL record"
            );
        }
    });
}

#[test]
fn wal_and_superblock_crash_recovery_dst() {
    run_wal_crash_recovery_dst(NoPlant);
}

#[test]
#[should_panic]
fn the_oracle_catches_skip_wal_crc_check() {
    run_wal_crash_recovery_dst(GitEnginePlant::SkipWalCrcCheck);
}

#[test]
#[should_panic]
fn the_oracle_catches_update_superblock_before_wal_sync() {
    run_wal_crash_recovery_dst(GitEnginePlant::UpdateSuperblockBeforeWalSync);
}
