//! Virtual-First `bgit` CLI drivers (`bgit vfs`, `bgit tx`, `bgit squash`, `bgit key`) over
//! [`BgitVfsDiskStore`] + sans-IO [`MerkleVfs`] + linear [`VfsTx`] + native Ed25519 `SSHSIG`
//! commit signing.
//!
//! Zero OS working-tree projection by default; zero FUSE / FSKit / NFS dependency. Every
//! `bgit tx commit` and `bgit vfs commit` creates a **proper unsquashed Git commit** (`B3Commit`
//! + SHA-1 `Oid`, advancing `HEAD` + branch ref + `vfs.bgws` atomically) directly pushable to
//! GitHub, with non-interactive Ed25519 SSH commit signing by default.

use std::{
    fs,
    io::{self, Read as _, Write as _},
    path::{Path, PathBuf},
};

use blaze_git::{
    ShortOid,
    guarded::{Scratch, Text},
    infect::InfectBuilder,
    merkle::{
        B3CommitView, B3Id, DualId, DualObjectStore, blob_dual_id, empty_tree_b3, empty_tree_dual,
    },
    merkle_vfs::{MerkleDiffKind, MerkleVfs, VfsTx},
    pack_write::{PackWriteOpts, write_pack_from_store_planted},
    slab::SlabPayload,
    ssh_sign::{Ed25519SigningKey, SshKeyError},
    storage::{ObjectStore, RefStore, RefTarget},
    vfs::VfsError,
    wal::{BGWS_FLAG_TRANSACTION, WorkspaceSuperblock},
};
use blaze_git_fetch::{Kind as ObjectKind, Oid, PackLimits, oid_of, store::Commit};
use blaze_own::{Alloc, planted::NoPlant};
use bstd::cli::Matches;
use bstd::int::Int;
use bstd::safety::ScopeGuard;
use bstd::secret::{SecretBytes, zeroize_slice_volatile};

use crate::{
    IoStreams, check_dir, read_bounded, read_bounded_text,
    disk::{
        BgitVfsDiskStore, FileLock, acquire_lock, ensure_directory, locate_git_dir, locate_vfs_bgit_dir,
        resolve_common_git_dir, tree_entry_name, valid_ref_name,
        validate_worktree_path, worktree_target, write_file_atomic, write_file_atomic_mode,
    },
    index_io::{GitConfig, format_unified_diff, make_signature, resolve_identity, write_symlink_atomic},
    required_positional, resolve_path,
};

fn vfs_io_err(e: VfsError) -> io::Error {
    match e {
        VfsError::NoEnt => io::Error::new(io::ErrorKind::NotFound, "path not found in VFS"),
        VfsError::Exist => io::Error::new(io::ErrorKind::AlreadyExists, "path already exists in VFS"),
        VfsError::NotDir => io::Error::new(io::ErrorKind::NotADirectory, "path component is not a directory"),
        VfsError::IsDir => io::Error::new(io::ErrorKind::IsADirectory, "path is a directory"),
        VfsError::NotEmpty => io::Error::new(io::ErrorKind::DirectoryNotEmpty, "directory is not empty (use -r)"),
        VfsError::Inval => io::Error::new(io::ErrorKind::InvalidInput, "invalid VFS path"),
        VfsError::NameTooLong => io::Error::new(io::ErrorKind::InvalidInput, "path or component too long"),
        VfsError::ReadOnly => io::Error::new(io::ErrorKind::PermissionDenied, "VFS is read-only"),
        VfsError::NoSpc => io::Error::other("VFS storage budget exceeded"),
        VfsError::Io(ge) => io::Error::other(format!("{ge}")),
    }
}

// ---------------------------------------------------------------------------
// Non-interactive Ed25519 SSH commit signing (`~/.blaze/keys/commit-signing.ed25519`)
// ---------------------------------------------------------------------------

fn blaze_signing_key_paths() -> Option<(PathBuf, PathBuf)> {
    let home = std::env::var_os("HOME")?;
    let dir = PathBuf::from(home).join(".blaze").join("keys");
    let priv_p = dir.join("commit-signing.ed25519");
    let pub_p = dir.join("commit-signing.ed25519.pub");
    Some((priv_p, pub_p))
}

fn expand_tilde(raw: &str) -> PathBuf {
    if let Some(rest) = raw.strip_prefix("~/") {
        if let Some(home) = std::env::var_os("HOME") {
            return PathBuf::from(home).join(rest);
        }
    }
    PathBuf::from(raw)
}

/// Resolves a non-interactive Ed25519 signing key for automatic commit signing.
///
/// Guarantees:
/// - NEVER spawns an interactive GPG / pinentry / 1Password / Touch ID prompt.
/// - If the user's Git config requires an interactive prompt (passphrase, Touch ID / FIDO key,
///   1Password/Secretive helper, or OpenPGP daemon), prints a clear warning and returns `None`.
/// - If no signing key is configured at all, prints a one-line setup hint (`bgit key init` +
///   `gh ssh-key add --type signing`) and returns `None`.
pub(crate) fn resolve_non_interactive_signing_key<'a>(
    repo_root: &Path,
    no_sign: bool,
    alloc: Alloc<'a>,
    err: &mut dyn io::Write,
) -> io::Result<Option<Ed25519SigningKey>> {
    if no_sign {
        return Ok(None);
    }

    // 1. Inspect merged Git config for interactive signing requirements or explicit SSH key.
    {
        let cfg = GitConfig::load_merged(repo_root, alloc)?;
        if let Some(prog) = cfg.get("gpg.ssh.program") {
            let lower = prog.to_ascii_lowercase();
            if lower.contains("1password")
                || lower.contains("op-ssh-sign")
                || lower.contains("secretive")
                || lower.contains("yubikey")
            {
                writeln!(
                    err,
                    "warning: skipping automated commit signing: git config `gpg.ssh.program = {prog}` \
                     requires interactive approval (Touch ID / agent prompt). Run `bgit key init` to \
                     configure a dedicated non-interactive signing key."
                )?;
                return Ok(None);
            }
        }

        let fmt = cfg.get("gpg.format").unwrap_or("");
        let gpgsign_on = cfg
            .get("commit.gpgsign")
            .is_some_and(|v| v.eq_ignore_ascii_case("true") || v == "1");

        let signing_key = if fmt.eq_ignore_ascii_case("ssh") {
            cfg.get("user.signingkey")
        } else {
            None
        };
        if let Some(key_cfg) = signing_key {
            let trimmed = key_cfg.trim();
            if trimmed.starts_with("key::") {
                writeln!(
                    err,
                    "warning: skipping automated commit signing: `user.signingkey` is an inline public key \
                     requiring an external SSH agent. Run `bgit key init` for non-interactive signing."
                )?;
                return Ok(None);
            }
            let mut key_path = expand_tilde(trimmed);
            // Git often configures `user.signingkey = ~/.ssh/id_ed25519.pub`; inspect sibling private key.
            if key_path.extension().is_some_and(|e| e == "pub") {
                key_path.set_extension("");
            }
            {
                let pem = ScopeGuard::new(read_bounded(&key_path, 1 << 20)?, |mut bytes| {
                    zeroize_slice_volatile(&mut bytes);
                });
                match Ed25519SigningKey::parse_openssh_private_key(&pem, alloc) {
                    Ok(key) => return Ok(Some(key)),
                    Err(SshKeyError::EncryptedPassphraseRequired) => {
                        writeln!(
                            err,
                            "warning: skipping automated commit signing: SSH key `{}` is passphrase-encrypted \
                             (never prompting interactively). Run `bgit key init` for a dedicated non-interactive signing key.",
                            key_path.display()
                        )?;
                        return Ok(None);
                    }
                    Err(SshKeyError::HardwareKeyRequiresTouch) => {
                        writeln!(
                            err,
                            "warning: skipping automated commit signing: SSH key `{}` is a hardware/FIDO key \
                             requiring physical Touch ID/tap. Run `bgit key init` for a dedicated non-interactive signing key.",
                            key_path.display()
                        )?;
                        return Ok(None);
                    }
                    Err(SshKeyError::UnsupportedAlgorithm) => {
                        writeln!(
                            err,
                            "warning: skipping automated commit signing: SSH key `{}` is not Ed25519. \
                             Run `bgit key init` to create an Ed25519 signing key.",
                            key_path.display()
                        )?;
                        return Ok(None);
                    }
                    Err(e) => return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e:?}", key_path.display()))),
                }
            }
        } else if gpgsign_on && !fmt.eq_ignore_ascii_case("ssh") {
            writeln!(
                err,
                "warning: skipping automated commit signing: git config enables OpenPGP (`commit.gpgsign = true`), \
                 which may block on GPG pinentry/Touch ID. Run `bgit key init` for non-interactive SSH commit signing."
            )?;
            return Ok(None);
        }
    }

    // 2. Check Blaze's dedicated non-interactive Ed25519 signing key (`~/.blaze/keys/commit-signing.ed25519`).
    if let Some((priv_path, _)) = blaze_signing_key_paths() {
        if priv_path.try_exists()? {
            {
                let pem = ScopeGuard::new(read_bounded(&priv_path, 1 << 20)?, |mut bytes| {
                    zeroize_slice_volatile(&mut bytes);
                });
                match Ed25519SigningKey::parse_openssh_private_key(&pem, alloc) {
                    Ok(key) => return Ok(Some(key)),
                    Err(SshKeyError::EncryptedPassphraseRequired) => {
                        writeln!(
                            err,
                            "warning: skipping automated commit signing: `{}` is passphrase-encrypted.",
                            priv_path.display()
                        )?;
                        return Ok(None);
                    }
                    Err(e) => return Err(io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e:?}", priv_path.display()))),
                }
            }
        }
    }

    // 3. No signing key configured: print helpful one-line instruction and commit unsigned.
    writeln!(
        err,
        "note: committing unsigned (no non-interactive signing key configured). \
         Run `bgit key init` then `gh ssh-key add ~/.blaze/keys/commit-signing.ed25519.pub --type signing --title \"blaze\"` for GitHub-verified commits."
    )?;
    Ok(None)
}

/// Dispatches `bgit key <init|show>`.
pub(crate) fn cmd_key<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let sub = matches.command_path().get(2).copied().unwrap_or("show");
    let (priv_path, pub_path) = blaze_signing_key_paths().ok_or_else(|| {
        io::Error::new(io::ErrorKind::NotFound, "HOME environment variable is not set")
    })?;

    match sub {
        "init" => {
            let force = matches.flag("force");
            if priv_path.is_file() && !force {
                let pub_txt = read_bounded_text(&pub_path, 1 << 20)?;
                writeln!(
                    io.out,
                    "Signing key already exists at {} (pass --force to rotate).\n\
                     Public key:\n  {}\n\
                     Add to GitHub for verified commits:\n  \
                     gh ssh-key add {} --type signing --title \"blaze\"",
                    priv_path.display(),
                    pub_txt.trim(),
                    pub_path.display()
                )?;
                return Ok(());
            }
            let mut seed = SecretBytes::<32>::zeroed();
            let mut checkint_b = [0u8; 4];
            let mut urandom = fs::File::open("/dev/urandom")?;
            seed.expose_mut_with(|bytes| urandom.read_exact(bytes))?;
            urandom.read_exact(&mut checkint_b)?;
            let checkint = u32::from_be_bytes(checkint_b);

            let key = seed.expose_with(|bytes| Ed25519SigningKey::from_seed(*bytes));
            seed.zeroize_now();
            let comment = "blaze-bgit-signing";
            let priv_pem = with alloc = alloc { key.encode_openssh_private_key(comment, checkint) }
                .map_err(|e| io::Error::other(format!("encode OpenSSH private key: {e:?}")))?;
            let pub_line = with alloc = alloc { key.encode_openssh_public_key(comment) }
                .map_err(|e| io::Error::other(format!("encode OpenSSH public key: {e:?}")))?;

            if let Some(parent) = priv_path.parent() {
                ensure_directory(parent)?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt as _;
                    fs::set_permissions(parent, fs::Permissions::from_mode(0o700))?;
                }
            }
            write_file_atomic_mode(&priv_path, priv_pem.as_str().as_bytes(), 0o600)?;
            write_file_atomic(&pub_path, pub_line.as_str().as_bytes())?;

            writeln!(
                io.out,
                "Generated Ed25519 commit-signing key:\n  private: {} (0600)\n  public:  {}\n\n\
                 Public key:\n  {}\n\n\
                 Register on GitHub for Verified badges:\n  \
                 gh ssh-key add {} --type signing --title \"blaze\"",
                priv_path.display(),
                pub_path.display(),
                pub_line.as_str().trim(),
                pub_path.display(),
            )?;
            Ok(())
        }
        "show" => {
            if !pub_path.is_file() {
                return Err(io::Error::new(
                    io::ErrorKind::NotFound,
                    format!(
                        "no signing key found at {} (run `bgit key init` first)",
                        pub_path.display()
                    ),
                ));
            }
            let pub_txt = read_bounded_text(&pub_path, 1 << 20)?;
            write!(io.out, "{pub_txt}")?;
            Ok(())
        }
        other => Err(io::Error::new(io::ErrorKind::InvalidInput, format!("unknown `bgit key` subcommand `{other}`"))),
    }
}

// ---------------------------------------------------------------------------
// `bgit vfs <subcmd>` — Virtual-First Merkle VFS CLI
// ---------------------------------------------------------------------------

fn read_vfs_input(cwd: &Path, from: Option<&str>) -> io::Result<Vec<u8>> {
    let limit = PackLimits::SHIPPED.most_object;
    if let Some(path) = from {
        return read_bounded(&resolve_path(cwd, path), limit);
    }
    let mut bytes = Vec::new();
    io::stdin().take(limit + 1).read_to_end(&mut bytes)?;
    if bytes.len().widen_to::<u64>() > limit {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "VFS input exceeds object limit"));
    }
    Ok(bytes)
}

// Lock before reading vfs.bgws, the WAL and refs. Keep the guard through publication,
// including tx edits, which also advance the main workspace's WAL watermark.
fn open_vfs_writer<'a>(
    base_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<(FileLock, BgitVfsDiskStore<'a>)> {
    let dir = locate_vfs_bgit_dir(base_dir)?.ok_or_else(|| {
        io::Error::new(io::ErrorKind::NotFound, format!("no VFS database at {}", base_dir.display()))
    })?;
    let lock = acquire_lock(&dir.join(".vfs.lock"))?;
    let store = BgitVfsDiskStore::open(&dir, alloc)?;
    if store.bgit_dir != dir {
        return Err(io::Error::other("VFS database moved while acquiring the writer lock"));
    }
    Ok((lock, store))
}

pub(crate) fn cmd_vfs<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    use_color: bool,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let sub = matches.command_path().get(2).copied().unwrap_or("");
    let db_override = matches.opt("db").map(|p| resolve_path(cwd, p));
    let base_dir = db_override.as_deref().unwrap_or(cwd);

    match sub {
        "init" => {
            let target = matches
                .positional(0)
                .map(|p| resolve_path(cwd, p))
                .unwrap_or_else(|| base_dir.to_path_buf());
            let store = BgitVfsDiskStore::init(&target, alloc)?;
            writeln!(
                io.out,
                "Initialized Virtual-First .bgit VFS database in {} (work_tree={})",
                store.bgit_dir.display(),
                store.superblock.work_tree.b3
            )?;
            Ok(())
        }
        "import" => cmd_vfs_import(matches, cwd, alloc, io),
        "ls" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            let path = matches.positional(0).unwrap_or("");
            if !path.is_empty() {
                validate_worktree_path(path)?;
            }
            let mut entries = Scratch::new_in(alloc);
            (with alloc = alloc {
                MerkleVfs::list_dir(&store, store.superblock.work_tree.b3, path, &mut entries)
            }).map_err(vfs_io_err)?;
            let long = matches.flag("long");
            for e in &entries {
                if long {
                    let kind_ch = if e.is_dir { 'd' } else if e.mode == 0o120000 { 'l' } else { '-' };
                    let b3_hex = e.b3.hex();
                    let prefix = b3_hex.get(..12).ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "short BLAKE3 digest")
                    })?;
                    let short_b3 = core::str::from_utf8(prefix)
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
                    writeln!(
                        io.out,
                        "{kind_ch} {:06o} {:>10} {short_b3} {}",
                        e.mode,
                        e.size,
                        e.name.as_str()
                    )?;
                } else if e.is_dir {
                    writeln!(io.out, "{}/", e.name.as_str())?;
                } else {
                    writeln!(io.out, "{}", e.name.as_str())?;
                }
            }
            Ok(())
        }
        "cat" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let mut buf = Scratch::new_in(alloc);
            let Some(_) = (with alloc = alloc {
                MerkleVfs::read_file(&store, store.superblock.work_tree.b3, path, &mut buf)
            }).map_err(vfs_io_err)?
            else {
                return Err(io::Error::new(io::ErrorKind::NotFound, format!("VFS path `{path}` not found")));
            };
            io.out.write_all(buf.as_slice())?;
            Ok(())
        }
        "stat" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            let path = matches.positional(0).unwrap_or("");
            if !path.is_empty() {
                validate_worktree_path(path)?;
            }
            let Some(ent) = MerkleVfs::lookup(&store, store.superblock.work_tree.b3, path, alloc)
                .map_err(vfs_io_err)?
            else {
                return Err(io::Error::new(io::ErrorKind::NotFound, format!("VFS path `{path}` not found")));
            };
            let kind = if ent.is_dir {
                "dir"
            } else if ent.mode == 0o120000 {
                "symlink"
            } else if ent.mode == 0o160000 {
                "gitlink"
            } else {
                "file"
            };
            writeln!(io.out, "path:          {}", if path.is_empty() { "/" } else { path })?;
            writeln!(io.out, "kind:          {kind}")?;
            writeln!(io.out, "mode:          {:06o}", ent.mode)?;
            writeln!(io.out, "size:          {}", ent.size)?;
            writeln!(io.out, "b3:            {}", ent.b3)?;
            writeln!(io.out, "sha1:          {}", ent.sha1)?;
            if ent.is_dir {
                writeln!(io.out, "subtree_files: {}", ent.subtree_files)?;
                writeln!(io.out, "subtree_bytes: {}", ent.subtree_bytes)?;
            }
            Ok(())
        }
        "write" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let mode = if matches.flag("exec") { 0o100755 } else { 0o100644 };
            let bytes = read_vfs_input(cwd, matches.opt("from"))?;
            let cur_root = store.superblock.work_tree.b3;
            let next_root = MerkleVfs::put_file(&mut store, cur_root, path, mode, &bytes, alloc)
                .map_err(vfs_io_err)?;
            store.superblock.work_tree = next_root;
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "wrote {path} ({} bytes) -> work_tree={}", bytes.len(), next_root.b3)?;
            Ok(())
        }
        "mkdir" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let cur_root = store.superblock.work_tree.b3;
            let next_root = MerkleVfs::mkdir(&mut store, cur_root, path, alloc)
                .map_err(vfs_io_err)?;
            store.superblock.work_tree = next_root;
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "mkdir {path} -> work_tree={}", next_root.b3)?;
            Ok(())
        }
        "rm" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let recursive = matches.flag("recursive");
            let cur_root = store.superblock.work_tree.b3;
            let next_root =
                MerkleVfs::remove_path(&mut store, cur_root, path, recursive, alloc)
                    .map_err(vfs_io_err)?;
            store.superblock.work_tree = next_root;
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "removed {path} -> work_tree={}", next_root.b3)?;
            Ok(())
        }
        "mv" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let src = required_positional(matches, 0, "SRC")?;
            let dst = required_positional(matches, 1, "DST")?;
            validate_worktree_path(src)?;
            validate_worktree_path(dst)?;
            let cur_root = store.superblock.work_tree.b3;
            let next_root =
                MerkleVfs::rename_path(&mut store, cur_root, src, dst, alloc)
                    .map_err(vfs_io_err)?;
            store.superblock.work_tree = next_root;
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "moved {src} -> {dst} (work_tree={})", next_root.b3)?;
            Ok(())
        }
        "status" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            let branch = store
                .superblock
                .head_ref
                .as_str()
                .strip_prefix("refs/heads/")
                .unwrap_or("(detached)");
            writeln!(
                io.out,
                "On VFS branch {branch} (gen {}, work_tree={})",
                store.superblock.generation,
                store.superblock.work_tree.b3
            )?;
            let mut staged = Scratch::new_in(alloc);
            (with alloc = alloc {
                MerkleVfs::diff_trees(
                    &store,
                    store.superblock.head_tree.b3,
                    store.superblock.index_tree.b3,
                    &mut staged,
                )
            }).map_err(vfs_io_err)?;
            let mut unstaged = Scratch::new_in(alloc);
            (with alloc = alloc {
                MerkleVfs::diff_trees(
                    &store,
                    store.superblock.index_tree.b3,
                    store.superblock.work_tree.b3,
                    &mut unstaged,
                )
            }).map_err(vfs_io_err)?;
            if staged.is_empty() && unstaged.is_empty() {
                writeln!(io.out, "nothing to commit, VFS working tree clean")?;
                return Ok(());
            }
            if !staged.is_empty() {
                writeln!(io.out, "Changes to be committed:")?;
                for d in &staged {
                    writeln!(io.out, "  {}  {}", diff_kind_code(d.kind), d.path.as_str())?;
                }
            }
            if !unstaged.is_empty() {
                writeln!(io.out, "Changes not staged for commit:")?;
                for d in &unstaged {
                    writeln!(io.out, "  {}  {}", diff_kind_code(d.kind), d.path.as_str())?;
                }
            }
            Ok(())
        }
        "diff" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            let (old_root, new_root) = if matches.flag("staged") {
                (store.superblock.head_tree.b3, store.superblock.index_tree.b3)
            } else {
                (store.superblock.index_tree.b3, store.superblock.work_tree.b3)
            };
            let mut diffs = Scratch::new_in(alloc);
            (with alloc = alloc {
                MerkleVfs::diff_trees(&store, old_root, new_root, &mut diffs)
            }).map_err(vfs_io_err)?;
            let color = use_color && !matches.flag("no-color");
            let mut old_buf = Scratch::new_in(alloc);
            let mut new_buf = Scratch::new_in(alloc);
            for d in &diffs {
                let old_bytes = match d.old_b3 {
                    Some(b3) => {
                        with alloc = alloc { store.read_canonical_into(&b3, &mut old_buf) }
                            .map_err(|e| io::Error::other(format!("{e}")))?
                            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, format!("missing object {b3}")))?;
                        Some(old_buf.as_slice())
                    }
                    None => None,
                };
                let new_bytes = match d.new_b3 {
                    Some(b3) => {
                        with alloc = alloc { store.read_canonical_into(&b3, &mut new_buf) }
                            .map_err(|e| io::Error::other(format!("{e}")))?
                            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, format!("missing object {b3}")))?;
                        Some(new_buf.as_slice())
                    }
                    None => None,
                };
                let patch = format_unified_diff(d.path.as_str(), old_bytes, new_bytes, color);
                write!(io.out, "{patch}")?;
            }
            Ok(())
        }
        "add" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let paths = matches.positionals();
            for &path in paths {
                if path != "." && path != "-A" {
                    validate_worktree_path(path)?;
                }
            }
            if paths.is_empty() || paths.iter().any(|&p| p == "." || p == "-A") {
                store.superblock.index_tree = store.superblock.work_tree;
            } else {
                let work_root_b3 = store.superblock.work_tree.b3;
                let mut cur_index = store.superblock.index_tree;
                for &p in paths {
                    cur_index = MerkleVfs::sync_path_between_trees(
                        &mut store,
                        work_root_b3,
                        cur_index.b3,
                        p,
                        alloc,
                    )
                    .map_err(vfs_io_err)?;
                }
                store.superblock.index_tree = cur_index;
            }
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "staged -> index_tree={}", store.superblock.index_tree.b3)?;
            Ok(())
        }
        "commit" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let msg_parts = matches
                .opt_all("message", alloc)
                .map_err(|e| io::Error::other(format!("{e:?}")))?;
            if msg_parts.is_empty() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "commit message required (`-m <msg>`)",
                ));
            }
            let mut message = msg_parts.join("\n\n");
            if !message.ends_with('\n') {
                message.push('\n');
            }
            if matches.flag("all") {
                store.superblock.index_tree = store.superblock.work_tree;
            }
            if store.superblock.index_tree == store.superblock.head_tree && !matches.flag("allow-empty") {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "nothing staged to commit (use `bgit vfs add .` or `-a`, or `--allow-empty`)",
                ));
            }

            let repo_root = store.bgit_dir.parent().unwrap_or(&store.bgit_dir).to_path_buf();
            let (name, email, ts) = resolve_identity(&repo_root)?;
            let sig = make_signature(&name, &email, ts);
            let signing_key =
                resolve_non_interactive_signing_key(&repo_root, matches.flag("no-sign"), alloc, io.err)?;

            let tx = VfsTx::resume(
                store.superblock.head_commit,
                store.superblock.head_tree,
                store.superblock.index_tree,
                store.superblock.head_ref.as_str(),
                1,
                alloc,
            );
            let committed = tx
                .commit(&mut store, sig, sig, &message, signing_key.as_ref(), alloc)
                .map_err(vfs_io_err)?;

            let full_ref = committed.head_ref.as_str().to_owned();
            if !full_ref.is_empty() {
                store.set_branch_ref(&full_ref, committed.commit.sha1, true)?;
            }
            store.superblock.head_commit = committed.commit;
            store.superblock.head_tree = committed.tree;
            store.superblock.index_tree = committed.tree;
            store.sync_and_commit_superblock()?;

            let short_sha = ShortOid::from_oid(committed.commit.sha1, 7);
            let sign_tag = if committed.signed { " [signed]" } else { "" };
            writeln!(
                io.out,
                "[{branch} {short_sha}]{sign_tag} {subj}\n  b3={b3}",
                branch = full_ref.strip_prefix("refs/heads/").unwrap_or("detached"),
                subj = message.lines().next().unwrap_or(""),
                b3 = committed.commit.b3,
            )?;
            Ok(())
        }
        "switch" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let create = matches.opt("create");
            let branch = create
                .or_else(|| matches.positional(0))
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "branch name required"))?;
            let full_ref = if branch.starts_with("refs/") {
                branch.to_owned()
            } else {
                format!("refs/heads/{branch}")
            };
            if !valid_ref_name(&full_ref) {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid branch name `{branch}`")));
            }
            if create.is_some() {
                if store.resolve_ref_sha1(&full_ref)?.is_some() {
                    return Err(io::Error::new(io::ErrorKind::AlreadyExists, format!("branch `{branch}` already exists")));
                }
                if !store.superblock.head_commit.is_zero() {
                    store.set_branch_ref(&full_ref, store.superblock.head_commit.sha1, true)?;
                }
                store.superblock.head_ref = Text::from_str_in(&full_ref, alloc);
                store.sync_and_commit_superblock()?;
                writeln!(io.out, "Switched to a new VFS branch '{branch}'")?;
                return Ok(());
            }

            if store.superblock.work_tree != store.superblock.head_tree && !matches.flag("force") {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "VFS working tree has uncommitted changes (commit first or pass --force)",
                ));
            }
            let Some(target_sha1) = store.resolve_ref_sha1(&full_ref)? else {
                return Err(io::Error::new(io::ErrorKind::NotFound, format!("branch `{branch}` not found")));
            };
            attach_head_commit_to_superblock(&mut store, target_sha1, alloc)?;
            let tree_b3 = store.superblock.head_tree.b3;
            store.set_branch_ref(&full_ref, target_sha1, true)?;
            store.superblock.head_ref = Text::from_str_in(&full_ref, alloc);
            store.sync_and_commit_superblock()?;
            writeln!(io.out, "Switched to VFS branch '{branch}' (work_tree={tree_b3})")?;
            Ok(())
        }
        "export" => {
            let store = BgitVfsDiskStore::open(base_dir, alloc)?;
            if let Some(tar_out) = matches.opt("tar") {
                let dst = resolve_path(cwd, tar_out);
                let mut tar_bytes = Scratch::new_in(alloc);
                let entries = (with alloc = alloc {
                    MerkleVfs::export_tar(&store, store.superblock.work_tree.b3, &mut tar_bytes)
                }).map_err(vfs_io_err)?;
                write_file_atomic(&dst, tar_bytes.as_slice())?;
                writeln!(
                    io.out,
                    "Exported {} tar entries ({} bytes) -> {}",
                    entries,
                    tar_bytes.len(),
                    dst.display()
                )?;
                return Ok(());
            }
            if let Some(dir_out) = matches.opt("dir") {
                let dst = resolve_path(cwd, dir_out);
                let count = export_b3_tree_to_dir(&store, store.superblock.work_tree.b3, &dst, alloc)?;
                writeln!(io.out, "Exported {count} files -> {}", dst.display())?;
                return Ok(());
            }
            Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "specify `--tar <out.tar>` or `--dir <out_dir>`",
            ))
        }
        "compact" => {
            let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;
            let (compacted, total) = store.compact()?;
            writeln!(io.out, "Compacted {compacted} WAL records into BGOB v2 slab ({total} total objects indexed)")?;
            Ok(())
        }
        other => Err(io::Error::new(io::ErrorKind::InvalidInput, format!("unknown `bgit vfs` subcommand `{other}`"))),
    }
}

fn diff_kind_code(kind: MerkleDiffKind) -> char {
    match kind {
        MerkleDiffKind::Added => 'A',
        MerkleDiffKind::Removed => 'D',
        MerkleDiffKind::Modified => 'M',
        MerkleDiffKind::ModeChanged => 'M',
        MerkleDiffKind::TypeChanged => 'T',
    }
}

/// Imports an OS directory (or existing `.git` repository + working tree) into a Virtual-First
/// `BGIT0002` VFS database in one pass!
fn cmd_vfs_import<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let src = resolve_path(cwd, required_positional(matches, 0, "SRC")?);
    check_dir(&src).map_err(io::Error::other)?;
    let src = fs::canonicalize(src)?;
    if !fs::metadata(&src)?.is_dir() {
        return Err(io::Error::new(io::ErrorKind::NotADirectory, src.display().to_string()));
    }
    let dst = matches
        .positional(1)
        .map(|p| resolve_path(cwd, p))
        .unwrap_or_else(|| {
            let name = src.file_name().and_then(|s| s.to_str()).unwrap_or("repo");
            cwd.join(format!("{name}.bgit"))
        });

    let git_dir = match locate_git_dir(&src) {
        Ok(dir) => Some(dir),
        Err(e) if e.kind() == io::ErrorKind::NotFound && !src.join(".git").try_exists()? => None,
        Err(e) => return Err(e),
    };
    let mut stats = (0, 0, 0);
    let store = BgitVfsDiskStore::init_with(&dst, alloc, |store| {
        stats = populate_import(store, &src, git_dir, alloc)?;
        Ok(())
    })?;
    let (files_imported, imported_git_objects, total_indexed) = stats;
    writeln!(
        io.out,
        "Imported {} -> {}\n  working-tree files: {files_imported}\n  git history objects: {imported_git_objects}\n  total dual-hashed objects: {total_indexed}\n  work_tree_b3: {}",
        src.display(),
        store.bgit_dir.display(),
        store.superblock.work_tree.b3
    )?;
    Ok(())
}

fn populate_import<'a>(
    store: &mut BgitVfsDiskStore<'a>,
    src: &Path,
    git_dir: Option<PathBuf>,
    alloc: Alloc<'a>,
) -> io::Result<(u32, u32, u32)> {
    let bare = git_dir.as_deref() == Some(src);
    let database = fs::canonicalize(&store.bgit_dir)?;
    let mut imported_git_objects = 0u32;

    // If `src` is a `.git` repository, ingest its entire Git DAG via 2-pass streaming pack ingest!
    if let Some(git_dir) = git_dir {
        let common_dir = resolve_common_git_dir(src)?.unwrap_or_else(|| git_dir.clone());
        let limits = PackLimits::SHIPPED;
        let mut builder = InfectBuilder::new(limits, alloc);

        let pack_dir = common_dir.join("objects").join("pack");
        check_dir(&pack_dir).map_err(io::Error::other)?;
        if pack_dir.try_exists()? {
            let mut packs = Scratch::new_in(alloc);
            for ent in fs::read_dir(&pack_dir)? {
                let p = ent?.path();
                if p.extension().is_some_and(|e| e == "pack") {
                    packs.push_in(p);
                }
            }
            packs.sort();
            for p in &packs {
                let bytes = read_bounded(p, limits.most_total)?;
                builder
                    .feed_packfile(&bytes)
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", p.display())))?;
            }
        }
        // Loose objects
        let obj_dir = common_dir.join("objects");
        check_dir(&obj_dir).map_err(io::Error::other)?;
        if obj_dir.try_exists()? {
            for ent in fs::read_dir(&obj_dir)? {
                let ent = ent?;
                let fname = ent.file_name();
                let fstr = fname.to_string_lossy();
                if fstr.len() != 2 || !fstr.bytes().all(|b| b.is_ascii_hexdigit()) {
                    continue;
                }
                check_dir(&ent.path()).map_err(io::Error::other)?;
                for sub in fs::read_dir(ent.path())? {
                    let sub = sub?;
                    let hex = format!("{fstr}{}", sub.file_name().to_string_lossy());
                    if let Some(oid) = Oid::parse_hex(hex.as_bytes()) {
                        let raw = read_bounded(&sub.path(), limits.most_object + (1 << 20))?;
                        builder.feed_loose_object(oid, &raw).map_err(|e| {
                            io::Error::new(io::ErrorKind::InvalidData, format!("loose {hex}: {e}"))
                        })?;
                    }
                }
            }
        }

        // Refs & HEAD
        let packed_refs = common_dir.join("packed-refs");
        if packed_refs.try_exists()? {
            builder.feed_packed_refs(&read_bounded(&packed_refs, 64 << 20)?)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", packed_refs.display())))?;
        }
        let refs_dir = common_dir.join("refs");
        check_dir(&refs_dir).map_err(io::Error::other)?;
        if refs_dir.try_exists()? {
            let mut stack = Scratch::new_in(alloc);
            stack.push_in((refs_dir, String::from("refs")));
            while let Some((dir, prefix)) = stack.pop() {
                for ent in fs::read_dir(&dir)? {
                    let ent = ent?;
                    let p = ent.path();
                    let component = ent.file_name().into_string().map_err(|component| {
                        crate::error::with_detail(
                            io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 ref: {}", p.display())),
                            component,
                        )
                    })?;
                    if component.ends_with(".lock") {
                        continue;
                    }
                    let name = format!("{prefix}/{component}");
                    let kind = ent.file_type()?;
                    if kind.is_dir() {
                        stack.push_in((p, name));
                    } else if kind.is_file() {
                        if !valid_ref_name(&name) {
                            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid ref: {name}")));
                        }
                        builder.feed_loose_ref(&name, &read_bounded(&p, 64 << 10)?)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{name}: {e}")))?;
                    } else {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("unsupported ref file: {name}")));
                    }
                }
            }
        }
        let head_file = git_dir.join("HEAD");
        builder.feed_head(&read_bounded(&head_file, 64 << 10)?)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", head_file.display())))?;

        let mut all_oids = Scratch::new_in(alloc);
        with alloc = alloc { builder.store().list_oids_into(&mut all_oids) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        if !all_oids.is_empty() {
            let mut pack_buf = Scratch::new_in(alloc);
            write_pack_from_store_planted(builder.store(), &all_oids, PackWriteOpts::FAST, alloc, &mut pack_buf, NoPlant)
                .map_err(|e| io::Error::other(format!("{e}")))?;
            let stats = store.import_pack_bytes(&pack_buf)?;
            imported_git_objects = stats.objects_unpacked;
        }

        let mut git_refs = Scratch::new_in(alloc);
        with alloc = alloc { builder.store().list_refs_into("", &mut git_refs) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        for r in &git_refs {
            if let RefTarget::Direct(oid) = r.target {
                store.set_branch_ref(r.name.as_str(), oid, false)?;
            }
        }
        if let Some(head_target) = builder.store().read_head(alloc)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("HEAD: {e}")))?
        {
            match head_target {
                RefTarget::Symbolic(sym) => {
                    store.superblock.head_ref = Text::from_str_in(sym.as_str(), alloc);
                    if let Some(cid) = builder.store().resolve_ref(sym.as_str())
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{}: {e}", sym.as_str())))?
                    {
                        store.set_branch_ref(sym.as_str(), cid, true)?;
                        attach_head_commit_to_superblock(store, cid, alloc)?;
                    }
                }
                RefTarget::Direct(cid) => {
                    store.superblock.head_ref = Text::from_str_in("", alloc);
                    attach_head_commit_to_superblock(store, cid, alloc)?;
                }
            }
        }
    }

    // Ingest live working tree files from `src` (skipping `.git` and `.bgit`).
    let mut files_imported = 0u32;
    if !bare {
        // Overlaying on HEAD would resurrect files deleted from the working tree.
        let mut work_root = empty_tree_dual();
        import_os_dir_into_vfs(store, src, src, &database, &mut work_root, &mut files_imported, alloc)?;
        store.superblock.work_tree = work_root;
        if store.superblock.head_commit.is_zero() {
            store.superblock.index_tree = work_root;
        }
    }
    store.sync_and_commit_superblock()?;
    let (_, total_indexed) = store.compact()?;
    Ok((files_imported, imported_git_objects, total_indexed))
}

fn attach_head_commit_to_superblock<'a>(
    store: &mut BgitVfsDiskStore<'a>,
    commit_sha1: Oid,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let Some(commit_b3) = store.sha1_to_b3(&commit_sha1) else {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("missing HEAD commit {commit_sha1}")));
    };
    let mut cbuf = Scratch::new_in(alloc);
    let kind = with alloc = alloc { store.read_canonical_into(&commit_b3, &mut cbuf) }
        .map_err(|e| io::Error::other(format!("{e}")))?;
    if kind != Some(ObjectKind::Commit) {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("expected commit {commit_sha1}")));
    }
    let cview = B3CommitView::parse(&cbuf)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
    let tree_b3 = cview.tree_b3();
    let tree_sha1 = store.b3_to_sha1(&tree_b3).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, format!("missing tree {tree_b3} for commit {commit_sha1}"))
    })?;
    let body = cview.raw_git_commit();
    let commit = Commit::parse(body)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("commit {commit_sha1}: {e:?}")))?;
    if oid_of(ObjectKind::Commit, body) != commit_sha1 || commit.tree != tree_sha1 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("inconsistent commit {commit_sha1}")));
    }
    let tree_dual = DualId { b3: tree_b3, sha1: tree_sha1 };
    store.superblock.head_commit = DualId { b3: commit_b3, sha1: commit_sha1 };
    store.superblock.head_tree = tree_dual;
    store.superblock.index_tree = tree_dual;
    store.superblock.work_tree = tree_dual;
    Ok(())
}

fn import_os_dir_into_vfs<'a>(
    store: &mut BgitVfsDiskStore<'a>,
    root_dir: &Path,
    cur_dir: &Path,
    database: &Path,
    work_root: &mut DualId,
    count: &mut u32,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    // Pop in sorted depth-first order without using one call frame per directory.
    let mut pending = Scratch::new_in(alloc);
    let enqueue = |dir: &Path, stack: &mut Scratch<'_, fs::DirEntry>| -> io::Result<()> {
        let start = stack.len();
        for entry in fs::read_dir(dir)? {
            stack.push_in(entry?);
        }
        let entries = stack.as_mut_slice().get_mut(start..)
            .ok_or_else(|| io::Error::other("VFS import stack shrank while reading directory"))?;
        entries.sort_by_key(|e| e.file_name());
        entries.reverse();
        Ok(())
    };
    enqueue(cur_dir, &mut pending)?;
    while let Some(ent) = pending.pop() {
        let name = ent.file_name();
        if name == ".git" || name == ".bgit" || name == ".blaze" {
            continue;
        }
        let path = ent.path();
        if path == database {
            continue;
        }
        let meta = fs::symlink_metadata(&path)?;
        let rel = path
            .strip_prefix(root_dir)
            .map_err(|e| io::Error::other(format!("{e}")))?;
        let rel_str = rel.to_str().ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 path: {}", path.display()))
        })?;
        validate_worktree_path(rel_str)?;
        if !blaze_git::git_name_allows_kind(name.as_encoded_bytes(), meta.is_file()) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, format!("invalid import entry {rel_str:?}")));
        }
        if meta.file_type().is_symlink() {
            let target = fs::read_link(&path)?;
            let target = target.to_str().ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 symlink: {}", path.display()))
            })?;
            *work_root = MerkleVfs::put_file(
                store,
                work_root.b3,
                rel_str,
                0o120000,
                target.as_bytes(),
                alloc,
            )
            .map_err(vfs_io_err)?;
            *count = count.checked_add(1).ok_or_else(|| io::Error::other("too many imported files"))?;
        } else if meta.is_dir() {
            enqueue(&path, &mut pending)?;
        } else if meta.is_file() {
            let bytes = read_bounded(&path, PackLimits::SHIPPED.most_object)?;
            #[cfg(unix)]
            let mode = {
                use std::os::unix::fs::PermissionsExt as _;
                if meta.permissions().mode() & 0o111 != 0 { 0o100755 } else { 0o100644 }
            };
            #[cfg(not(unix))]
            let mode = 0o100644;
            *work_root = MerkleVfs::put_file(store, work_root.b3, rel_str, mode, &bytes, alloc)
                .map_err(vfs_io_err)?;
            *count = count.checked_add(1).ok_or_else(|| io::Error::other("too many imported files"))?;
        }
    }
    Ok(())
}

fn export_b3_tree_to_dir<'a>(
    store: &BgitVfsDiskStore<'a>,
    root: B3Id,
    out_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<u32> {
    ensure_directory(out_dir)?;
    // A shared subtree expands once per occurrence, even with a small object store.
    let mut entries_left = blaze_git::Limits::SHIPPED.most_worktree_entries;
    let mut directory_bytes_left = 64usize << 20;
    let mut stack = Scratch::new_in(alloc);
    stack.push_in((root, out_dir.to_path_buf(), blaze_git::Limits::SHIPPED.most_dir_depth));
    let mut tree_buf = Scratch::new_in(alloc);
    let mut blob_buf = Scratch::new_in(alloc);
    let mut written = 0u32;

    while let Some((tid, dir, depth_left)) = stack.pop() {
        if tid == empty_tree_b3() {
            continue;
        }
        let tree_oid = store.b3_to_sha1(&tid).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, format!("missing tree {tid}"))
        })?;
        let view = with alloc = alloc { store.read_tree_b3_into(&tid, &mut tree_buf) }
            .map_err(|e| io::Error::other(format!("{e}")))?
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, format!("expected tree {tid}")))?;
        if view.git_tree_sha1().map_err(|e| io::Error::other(format!("{e}")))? != tree_oid {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("tree checksum mismatch: {tree_oid}")));
        }
        entries_left = entries_left.checked_sub(view.len()).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "VFS export exceeds worktree entry limit")
        })?;
        for i in 0..view.len() {
            let next_depth = depth_left.checked_sub(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "VFS export exceeds directory depth limit")
            })?;
            let entry = view.entry(i)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
            let name = tree_entry_name(tree_oid, entry.name)?;
            let target = worktree_target(&dir, name)?;
            let child = entry.child_b3;
            if entry.mode != 0o160000 && store.b3_to_sha1(&child) != Some(entry.child_sha1) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("inconsistent child {child}")));
            }
            if entry.mode == 0o040000 {
                directory_bytes_left = directory_bytes_left.checked_sub(target.capacity()).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "VFS export exceeds directory path budget")
                })?;
                ensure_directory(&target)?;
                stack.push_in((child, target, next_depth));
                continue;
            }
            if entry.mode == 0o160000 {
                continue;
            }
            let Some((ObjectKind::Blob, payload)) = with alloc = alloc { store.read_b3_cap(&child, &mut blob_buf) }
                .map_err(|e| io::Error::other(format!("{e}")))?
            else {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("expected blob {child} for {}", target.display())));
            };
            let data = match payload {
                SlabPayload::Borrowed(bytes) => bytes,
                SlabPayload::InOut => blob_buf.as_slice(),
            };
            let actual = blob_dual_id(data);
            if actual.b3 != child || actual.sha1 != entry.child_sha1 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("blob checksum mismatch: {child}")));
            }
            match entry.mode {
                0o120000 => write_symlink_atomic(&target, data)?,
                0o100644 => write_file_atomic_mode(&target, data, 0o644)?,
                0o100755 => write_file_atomic_mode(&target, data, 0o755)?,
                mode => return Err(io::Error::new(io::ErrorKind::InvalidData, format!("unexpected mode {mode:o}"))),
            }
            written = written.checked_add(1).ok_or_else(|| io::Error::other("too many exported files"))?;
        }
    }
    Ok(written)
}

// ---------------------------------------------------------------------------
// `bgit tx <begin|write|mkdir|rm|mv|status|abort|commit>` — Linear Transaction CLI
// ---------------------------------------------------------------------------

pub(crate) fn cmd_tx<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let sub = matches.command_path().get(2).copied().unwrap_or("status");
    let db_override = matches.opt("db").map(|p| resolve_path(cwd, p));
    let base_dir = db_override.as_deref().unwrap_or(cwd);
    let (_lock, mut store) = if sub == "status" {
        (None, BgitVfsDiskStore::open(base_dir, alloc)?)
    } else {
        let (lock, store) = open_vfs_writer(base_dir, alloc)?;
        (Some(lock), store)
    };

    let edit_count = |generation: u64| {
        u32::try_from(generation).map_err(|e| io::Error::new(
            io::ErrorKind::InvalidData, format!("invalid transaction edit count {generation}: {e}"),
        ))
    };
    match sub {
        "begin" => {
            if store.read_tx_superblock()?.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "a VFS transaction is already open (`bgit tx commit` or `bgit tx abort` first)",
                ));
            }
            let tx = VfsTx::begin(
                store.superblock.head_commit,
                store.superblock.work_tree,
                store.superblock.head_ref.as_str(),
                alloc,
            );
            let (base_commit, base_tree, staged_tree, head_ref, edits) = tx.suspend();
            // head_tree and index_tree record the two original roots. Only work_tree
            // advances with transaction edits.
            let mut tx_ws = WorkspaceSuperblock {
                generation: u64::from(edits),
                wal_valid_len: store.superblock.wal_valid_len,
                head_commit: base_commit,
                head_tree: base_tree,
                index_tree: store.superblock.index_tree,
                work_tree: staged_tree,
                head_ref,
                flags: BGWS_FLAG_TRANSACTION,
            };
            store.save_tx_superblock(&mut tx_ws)?;
            writeln!(io.out, "Transaction begun (base_tree={})", base_tree.b3)?;
            Ok(())
        }
        "write" => {
            let tx_ws = store.read_tx_superblock()?.ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "no open transaction (run `bgit tx begin` first)")
            })?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let mode = if matches.flag("exec") { 0o100755 } else { 0o100644 };
            let bytes = read_vfs_input(cwd, matches.opt("from"))?;
            let mut tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let put_res = tx.put_file(&mut store, path, mode, &bytes, alloc);
            let (base_commit, base_tree, staged_tree, head_ref, edits) = tx.suspend();
            let next_root = put_res.map_err(vfs_io_err)?;
            let mut updated_ws = WorkspaceSuperblock {
                generation: u64::from(edits),
                wal_valid_len: store.superblock.wal_valid_len,
                head_commit: base_commit,
                head_tree: base_tree,
                index_tree: tx_ws.index_tree,
                work_tree: staged_tree,
                head_ref,
                flags: BGWS_FLAG_TRANSACTION,
            };
            store.save_tx_superblock(&mut updated_ws)?;
            writeln!(io.out, "tx staged {path} ({} bytes) -> staged_tree={}", bytes.len(), next_root.b3)?;
            Ok(())
        }
        "mkdir" => {
            let tx_ws = store.read_tx_superblock()?.ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "no open transaction (run `bgit tx begin` first)")
            })?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let mut tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let res = tx.mkdir(&mut store, path, alloc);
            let (base_commit, base_tree, staged_tree, head_ref, edits) = tx.suspend();
            let next_root = res.map_err(vfs_io_err)?;
            let mut updated_ws = WorkspaceSuperblock {
                generation: u64::from(edits),
                wal_valid_len: store.superblock.wal_valid_len,
                head_commit: base_commit,
                head_tree: base_tree,
                index_tree: tx_ws.index_tree,
                work_tree: staged_tree,
                head_ref,
                flags: BGWS_FLAG_TRANSACTION,
            };
            store.save_tx_superblock(&mut updated_ws)?;
            writeln!(io.out, "tx mkdir {path} -> staged_tree={}", next_root.b3)?;
            Ok(())
        }
        "rm" => {
            let tx_ws = store.read_tx_superblock()?.ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "no open transaction (run `bgit tx begin` first)")
            })?;
            let path = required_positional(matches, 0, "PATH")?;
            validate_worktree_path(path)?;
            let recursive = matches.flag("recursive");
            let mut tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let res = tx.remove_path(&mut store, path, recursive, alloc);
            let (base_commit, base_tree, staged_tree, head_ref, edits) = tx.suspend();
            let next_root = res.map_err(vfs_io_err)?;
            let mut updated_ws = WorkspaceSuperblock {
                generation: u64::from(edits),
                wal_valid_len: store.superblock.wal_valid_len,
                head_commit: base_commit,
                head_tree: base_tree,
                index_tree: tx_ws.index_tree,
                work_tree: staged_tree,
                head_ref,
                flags: BGWS_FLAG_TRANSACTION,
            };
            store.save_tx_superblock(&mut updated_ws)?;
            writeln!(io.out, "tx rm {path} -> staged_tree={}", next_root.b3)?;
            Ok(())
        }
        "mv" => {
            let tx_ws = store.read_tx_superblock()?.ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "no open transaction (run `bgit tx begin` first)")
            })?;
            let src = required_positional(matches, 0, "SRC")?;
            let dst = required_positional(matches, 1, "DST")?;
            validate_worktree_path(src)?;
            validate_worktree_path(dst)?;
            let mut tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let res = tx.rename_path(&mut store, src, dst, alloc);
            let (base_commit, base_tree, staged_tree, head_ref, edits) = tx.suspend();
            let next_root = res.map_err(vfs_io_err)?;
            let mut updated_ws = WorkspaceSuperblock {
                generation: u64::from(edits),
                wal_valid_len: store.superblock.wal_valid_len,
                head_commit: base_commit,
                head_tree: base_tree,
                index_tree: tx_ws.index_tree,
                work_tree: staged_tree,
                head_ref,
                flags: BGWS_FLAG_TRANSACTION,
            };
            store.save_tx_superblock(&mut updated_ws)?;
            writeln!(io.out, "tx mv {src} -> {dst} (staged_tree={})", next_root.b3)?;
            Ok(())
        }
        "status" => {
            let Some(tx_ws) = store.read_tx_superblock()? else {
                writeln!(io.out, "No open VFS transaction.")?;
                return Ok(());
            };
            let tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let mut diffs = Scratch::new_in(alloc);
            let diff_res = with alloc = alloc { tx.diff_against_base(&store, &mut diffs) };
            let (_, _, staged_tree, _, edits) = tx.suspend();
            diff_res.map_err(vfs_io_err)?;
            writeln!(io.out, "Open VFS transaction ({edits} edits, staged_tree={}):", staged_tree.b3)?;
            for d in &diffs {
                writeln!(io.out, "  {}  {}", diff_kind_code(d.kind), d.path.as_str())?;
            }
            Ok(())
        }
        "abort" => {
            let Some(tx_ws) = store.read_tx_superblock()? else {
                return Err(io::Error::new(io::ErrorKind::NotFound, "no open transaction to abort"));
            };
            let tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let aborted = tx.abort();
            store.clear_tx_superblock()?;
            writeln!(io.out, "Transaction aborted (discarded {} staged edit(s))", aborted.discarded_edits)?;
            Ok(())
        }
        "commit" => {
            let tx_ws = store.read_tx_superblock()?.ok_or_else(|| {
                io::Error::new(io::ErrorKind::NotFound, "no open transaction (run `bgit tx begin` first)")
            })?;
            // begin records the working tree as the transaction base, even on a dirty branch.
            if tx_ws.head_commit != store.superblock.head_commit
                || tx_ws.head_ref.as_str() != store.superblock.head_ref.as_str()
                || tx_ws.head_tree != store.superblock.work_tree
                || tx_ws.index_tree != store.superblock.index_tree
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "HEAD, index or working tree changed since `bgit tx begin`; abort and re-apply on latest HEAD",
                ));
            }
            let msg_parts = matches
                .opt_all("message", alloc)
                .map_err(|e| io::Error::other(format!("{e:?}")))?;
            let mut message = if msg_parts.is_empty() {
                String::from("bgit tx commit\n")
            } else {
                let mut m = msg_parts.join("\n\n");
                if !m.ends_with('\n') {
                    m.push('\n');
                }
                m
            };
            if message.trim().is_empty() {
                message = String::from("bgit tx commit\n");
            }

            let repo_root = store.bgit_dir.parent().unwrap_or(&store.bgit_dir).to_path_buf();
            let (name, email, ts) = resolve_identity(&repo_root)?;
            let sig = make_signature(&name, &email, ts);
            let signing_key =
                resolve_non_interactive_signing_key(&repo_root, matches.flag("no-sign"), alloc, io.err)?;

            // Linear `VfsTx::commit` ALWAYS creates a proper unsquashed Git commit (`B3Commit` + SHA-1 `Oid`)!
            let tx = VfsTx::resume(
                tx_ws.head_commit,
                tx_ws.head_tree,
                tx_ws.work_tree,
                tx_ws.head_ref.as_str(),
                edit_count(tx_ws.generation)?,
                alloc,
            );
            let committed = tx
                .commit(&mut store, sig, sig, &message, signing_key.as_ref(), alloc)
                .map_err(vfs_io_err)?;

            let full_ref = committed.head_ref.as_str().to_owned();
            if !full_ref.is_empty() {
                store.set_branch_ref(&full_ref, committed.commit.sha1, true)?;
            }
            store.superblock.head_commit = committed.commit;
            store.superblock.head_tree = committed.tree;
            store.superblock.index_tree = committed.tree;
            store.superblock.work_tree = committed.tree;
            store.sync_and_commit_superblock()?;
            store.clear_tx_superblock()?;

            let short_sha = ShortOid::from_oid(committed.commit.sha1, 7);
            let sign_tag = if committed.signed { " [signed]" } else { "" };
            writeln!(
                io.out,
                "[{branch} {short_sha}]{sign_tag} {subj}\n  commit_b3={cb3}\n  tree_b3={tb3}",
                branch = full_ref.strip_prefix("refs/heads/").unwrap_or("detached"),
                subj = message.lines().next().unwrap_or(""),
                cb3 = committed.commit.b3,
                tb3 = committed.tree.b3,
            )?;
            Ok(())
        }
        other => Err(io::Error::new(io::ErrorKind::InvalidInput, format!("unknown `bgit tx` subcommand `{other}`"))),
    }
}

// ---------------------------------------------------------------------------
// `bgit squash <base-rev> -m <msg>` — Explicit Opt-In Commit Squashing
// ---------------------------------------------------------------------------

/// Explicitly squashes commits from `HEAD` back to `<base-rev>` into one commit (NEVER default!).
pub(crate) fn cmd_squash<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let db_override = matches.opt("db").map(|p| resolve_path(cwd, p));
    let base_dir = db_override.as_deref().unwrap_or(cwd);
    let (_lock, mut store) = open_vfs_writer(base_dir, alloc)?;

    let base_rev = required_positional(matches, 0, "BASE_REV")?;
    let msg_parts = matches
        .opt_all("message", alloc)
        .map_err(|e| io::Error::other(format!("{e:?}")))?;
    if msg_parts.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "commit message required for squash (`-m <msg>`)",
        ));
    }
    let mut message = msg_parts.join("\n\n");
    if !message.ends_with('\n') {
        message.push('\n');
    }

    if store.superblock.head_commit.is_zero() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "no commits to squash on unborn branch"));
    }

    let base_commit = resolve_vfs_commit_rev(&store, base_rev, alloc)?;
    let repo_root = store.bgit_dir.parent().unwrap_or(&store.bgit_dir).to_path_buf();
    let (name, email, ts) = resolve_identity(&repo_root)?;
    let sig = make_signature(&name, &email, ts);
    let signing_key =
        resolve_non_interactive_signing_key(&repo_root, matches.flag("no-sign"), alloc, io.err)?;

    let head_tree = store.superblock.head_tree;
    let squashed = MerkleVfs::squash_to_parent(
        &mut store,
        base_commit,
        head_tree,
        sig,
        sig,
        &message,
        signing_key.as_ref(),
        alloc,
    )
    .map_err(vfs_io_err)?;

    let full_ref = store.superblock.head_ref.as_str().to_owned();
    if !full_ref.is_empty() {
        store.set_branch_ref(&full_ref, squashed.sha1, true)?;
    }
    store.superblock.head_commit = squashed;
    store.sync_and_commit_superblock()?;

    let short_sha = ShortOid::from_oid(squashed.sha1, 7);
    let sign_tag = if signing_key.is_some() { " [signed]" } else { "" };
    writeln!(
        io.out,
        "Squashed onto {base_rev} -> [{branch} {short_sha}]{sign_tag} {subj}\n  commit_b3={cb3}",
        branch = full_ref.strip_prefix("refs/heads/").unwrap_or("detached"),
        subj = message.lines().next().unwrap_or(""),
        cb3 = squashed.b3,
    )?;
    Ok(())
}

/// Resolves `HEAD~N`, `--root`, full/short branch ref, or 40-hex SHA-1 / 64-hex B3Id in a VFS store.
fn resolve_vfs_commit_rev<'a>(
    store: &BgitVfsDiskStore<'a>,
    rev: &str,
    alloc: Alloc<'a>,
) -> io::Result<Option<DualId>> {
    if rev == "--root" || rev == "ROOT" {
        return Ok(None);
    }
    if let Some(steps_str) = rev.strip_prefix("HEAD~") {
        let steps: usize = steps_str.parse().map_err(|err| {
            io::Error::new(io::ErrorKind::InvalidInput, format!("invalid revision `{rev}`: {err}"))
        })?;
        let mut cur = store.superblock.head_commit;
        let mut buf = Scratch::new_in(alloc);
        for _ in 0..steps {
            if cur.is_zero() {
                return Err(io::Error::new(io::ErrorKind::NotFound, format!("revision `{rev}` walks past root")));
            }
            let kind = with alloc = alloc { store.read_canonical_into(&cur.b3, &mut buf) }
                .map_err(|e| io::Error::other(format!("{e}")))?
                .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "missing commit"))?;
            if kind != ObjectKind::Commit || store.b3_to_sha1(&cur.b3) != Some(cur.sha1) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid commit {}", cur.b3)));
            }
            let view = B3CommitView::parse(&buf)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("{e}")))?;
            let Some(parent_b3) = view.parent_b3(0) else {
                return Err(io::Error::new(io::ErrorKind::NotFound, format!("revision `{rev}` walks past root")));
            };
            let parent_sha1 = store.b3_to_sha1(&parent_b3).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, format!("missing parent {parent_b3} of {}", cur.b3))
            })?;
            let commit = Commit::parse(view.raw_git_commit())
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("commit {}: {e:?}", cur.b3)))?;
            if commit.parents().next() != Some(parent_sha1) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, format!("inconsistent parent of {}", cur.b3)));
            }
            cur = DualId { b3: parent_b3, sha1: parent_sha1 };
        }
        return Ok(if cur.is_zero() { None } else { Some(cur) });
    }
    if rev == "HEAD" {
        return Ok(if store.superblock.head_commit.is_zero() {
            None
        } else {
            Some(store.superblock.head_commit)
        });
    }
    if let Some(b3) = B3Id::parse_hex(rev.as_bytes()) {
        if let Some(sha1) = store.b3_to_sha1(&b3) {
            return Ok(Some(DualId { b3, sha1 }));
        }
    }
    if let Some(sha1) = Oid::parse_hex(rev.as_bytes()) {
        if let Some(b3) = store.sha1_to_b3(&sha1) {
            return Ok(Some(DualId { b3, sha1 }));
        }
    }
    for cand in [rev.to_owned(), format!("refs/heads/{rev}"), format!("refs/tags/{rev}")] {
        if let Some(sha1) = store.resolve_ref_sha1(&cand)? {
            if let Some(b3) = store.sha1_to_b3(&sha1) {
                return Ok(Some(DualId { b3, sha1 }));
            }
        }
    }
    Err(io::Error::new(io::ErrorKind::NotFound, format!("unknown VFS revision `{rev}`")))
}

#[cfg(test)]
#[test]
fn transaction_preserves_base_index_and_excludes_other_writers() {
    use blaze_own::Erased;
    use std::alloc::Global;

    let root = std::env::temp_dir().join(format!("bgit-tx-index-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    defer { fs::remove_dir_all(&root).unwrap(); }
    let erased = Erased::new(Global);
    let run = |args: &[&str]| crate::run_bgit_in_process(args, &root, false, erased.handle());
    fs::write(root.join("input"), b"content").unwrap();
    assert_eq!(run(&["vfs", "init"]).exit_code, 0);
    assert_eq!(run(&["vfs", "write", "outside", "--from", "input"]).exit_code, 0);
    assert_eq!(run(&["tx", "begin"]).exit_code, 0);
    assert_eq!(run(&["tx", "write", "inside", "--from", "input"]).exit_code, 0);
    {
        let store = BgitVfsDiskStore::open(&root, erased.handle()).unwrap();
        let tx = store.read_tx_superblock().unwrap().unwrap();
        assert_eq!(tx.index_tree, store.superblock.index_tree);
        assert_ne!(tx.index_tree, tx.work_tree);
        let _lock = acquire_lock(&store.bgit_dir.join(".vfs.lock")).unwrap();
        assert_ne!(run(&["vfs", "add", "."]).exit_code, 0);
        let result = run(&["tx", "commit", "--no-sign"]);
        assert!(String::from_utf8_lossy(&result.stderr).contains(".vfs.lock"));
    }
    assert_eq!(run(&["vfs", "add", "."]).exit_code, 0);
    let result = run(&["tx", "commit", "--no-sign"]);
    assert_ne!(result.exit_code, 0);
    assert!(String::from_utf8_lossy(&result.stderr).contains("index"));
    assert_eq!(run(&["tx", "abort"]).exit_code, 0);
}
