//! CLI command eligibility and identity for clean Git worktree replay.

use std::io;
use std::path::{Path, PathBuf};

use blaze_cli_store_ops::git_replay::{
    OsGitReplay, ReplayInputs, ReplayKey, ReplayReceipt, verify_clean_tree_and_replay,
};
pub(crate) use blaze_cli_store_ops::git_replay::{
    REPLAY_ROOT, ReplayCommandKind, ReplayVerdict, replay_bypasses, replay_hits, replay_misses,
};

#[derive(Clone, Copy)]
struct OpenBypass;

impl bstd::error::Why for OpenBypass {
    fn id(self) -> &'static str {
        "git-replay-open-bypass: optional clean-tree replay skipped when command setup returns an error; normal execution will surface it"
    }
}

/// One command's authenticated environment snapshot and argument identity.
pub(crate) struct CommandReplay {
    fs: OsGitReplay,
    toolchain_id: [u8; 32],
    target: crate::graph::TargetTriple,
    command: ReplayCommandKind,
    flags_digest: [u8; 32],
    packages_digest: [u8; 32],
}

impl CommandReplay {
    #[expect(clippy::too_many_arguments, reason = "explicit command capabilities and identity")]
    pub(crate) fn open(
        cx: &bstd::Cx,
        args: &bstd::args::Args,
        fs: &bstd::fs::Fs,
        env: Option<&bstd::env::Env>,
        host: &bstd::host::Host,
        rng: &mut bstd::rng::Rng,
        flags: &crate::Flags<'_>,
        command: ReplayCommandKind,
    ) -> Option<Self> {
        if cx.is_simulated()
            || flags.origin.is_some()
            || flags.origin_key.is_some()
            || flags.stats
            || flags.status_every.is_some()
            || flags.fix.is_some()
            || flags.verify
            || flags.verbose
            || flags.each
            || !flags.grants_specs.is_empty()
            || flags.names_oracle.on()
            || flags.driver.is_some()
            || flags.multi_target_count() > 1
            || flags.live
            || flags.open == blaze_run::viewer::OpenExplore::Open
            || flags.emit_stream_bundle.is_some()
            || flags.dir.map_or(false, |path| {
                blaze_fetch::remote_spec::is_any_remote_spec(path)
                    || crate::single_file::is_script_arg(path)
            })
        {
            return None;
        }
        match crate::store::remote_cas_client::resolve_remote_cache_url(flags.remote_cache, env) {
            Ok(None) => {}
            Ok(Some(_)) => return None,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        }
        let frame = cx.frame();
        let checkout = match crate::checkout::checkout(flags.dir, frame) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        };
        let located = match crate::run_package::locate_with_manifest(
            cx,
            fs,
            &checkout,
            flags.manifest_path,
            frame,
        ) {
            Ok(located) => located,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        };
        if located.source_tree.is_some()
            || command == ReplayCommandKind::Check
                && (located.manifest.map_or(false, |path| path != "Cargo.toml")
                    || !located.member.is_empty())
        {
            return None;
        }
        let manifest_path = located.manifest.unwrap_or("Cargo.toml");
        let (worktree, manifest_stat) = match OsGitReplay::inspect_manifest(
            Path::new(located.at),
            Path::new(manifest_path),
        ) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        };
        let manifest = match bstd::path::Path::new(manifest_path) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        };
        let snapshot = match located.root.stat(cx, &manifest) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        }?;
        if manifest_stat.ino == 0
            || manifest_stat.ino != snapshot.stamp.ino
            || manifest_stat.dev != snapshot.stamp.dev
        {
            return None;
        }
        let home = match crate::store::HomeRoot::from_env(env) {
            Ok(Some(home)) => home,
            Ok(None) => return None,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        };
        let store = match crate::store::Home::of(cx, fs, Some(home)) {
            Ok(store) => store,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        };
        let secret = match store.load_env_secret(cx, rng, frame) {
            Ok(secret) => secret,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        };
        let store_path = home.format_subpath(blaze_paths::home::names::STORE, frame);
        // Check can replay before opening the engine and its worker lease.
        let mut replay_fs = match OsGitReplay::new(
            worktree,
            PathBuf::from(store_path.as_str()),
            1,
            secret,
        ) {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        };
        replay_fs.set_require_closed_inputs(command == ReplayCommandKind::Check);
        replay_fs.capture_env(env)?;

        let mut flags_hash =
            blaze_ids::Hasher::new_keyed(secret.as_bytes(), "blaze-cli git replay command 1");
        flags_hash.part(replay_fs.worktree().as_os_str().as_encoded_bytes());
        flags_hash.update(&(bstd::int::Cast::<usize, u64>::widen(args.len())).to_le_bytes());
        for arg in args.each() {
            flags_hash.part(arg.as_bytes());
        }
        for (name, value) in replay_fs.command_env() {
            flags_hash.part(name.as_bytes()).opt_part(value.as_deref().map(str::as_bytes));
        }
        let mut packages_hash = blaze_ids::Hasher::new("blaze-cli git replay packages 1");
        packages_hash.opt_part(flags.select.package).opt_part(flags.select.bin);
        for package in &flags.packages {
            packages_hash.part(package.as_bytes());
        }
        let mut toolchain = blaze_ids::Hasher::new("blaze-cli git replay toolchain 1");
        let build = match host.build_id() {
            Ok(value) => value,
            Err(error) => {
                bstd::error::ignored(error, OpenBypass);
                return None;
            }
        };
        toolchain.part(build.as_bytes()).update(&blaze_toolchain::PINNED.0);
        let target = match flags.target_triple() {
            Ok(target) => target,
            Err(err) => {
                bstd::error::ignored(err, OpenBypass);
                return None;
            }
        };
        Some(Self {
            fs: replay_fs,
            toolchain_id: toolchain.finish().0,
            target,
            command,
            flags_digest: flags_hash.finish().0,
            packages_digest: packages_hash.finish().0,
        })
    }

    pub(crate) fn probe(&self, frozen_inputs: &[u8]) -> ReplayVerdict {
        verify_clean_tree_and_replay(&self.fs, self.inputs(frozen_inputs))
    }

    pub(crate) fn with_workers(mut self, workers: core::num::NonZeroU32) -> Self {
        self.fs.set_workers(workers);
        self
    }

    fn inputs(&self, frozen_inputs: &[u8]) -> ReplayInputs<'_> {
        let mut flags = blaze_ids::Hasher::new("blaze-cli git replay frozen inputs 1");
        flags.update(&self.flags_digest).part(frozen_inputs);
        ReplayInputs {
            toolchain_id: self.toolchain_id,
            target: self.target.as_str(),
            command_kind: self.command,
            flags_digest: flags.finish().0,
            packages_digest: self.packages_digest,
        }
    }

    pub(crate) fn receipt(&self) -> io::Result<ReplayReceipt> {
        self.fs.receipt()
    }

    pub(crate) fn store(&self, key: ReplayKey, receipt: &ReplayReceipt, frozen_inputs: &[u8]) {
        self.fs.store(key, receipt, self.inputs(frozen_inputs));
    }

    pub(crate) fn materialize(&self, receipt: &ReplayReceipt, output: &Path) -> bool {
        self.fs.materialize(receipt, output)
    }

    pub(crate) fn store_build(&self, key: ReplayKey, output: &Path, frozen_inputs: &[u8]) {
        self.fs.store_build(key, output, self.inputs(frozen_inputs));
    }
}
