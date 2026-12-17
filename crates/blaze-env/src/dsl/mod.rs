//! Unified 3-layer pure deterministic Blaze configuration DSL (`RepoEnv` ⊂ `HomeSpec` ⊂ `SystemSpec`)
//! and bounded sans-IO `#[blaze::pure]` source evaluator (`PureBlazeEval`).
//!
//! Users write pure, statically typed Blaze Rust instead of TOML/Starlark/Nix:
//! ```text
//! #[blaze::pure]
//! pub fn env(host: Target) -> Env {
//!     Env::new()
//!         .blaze("0.20261203.0")
//!         .pkg(Pkg::attested("indexable-inc/blaze", "0.20261203.0"))
//!         .var("EDITOR", "zed")
//! }
//! ```
//!
//! Every layer is independently usable AND composable:
//! - [`RepoEnv`] (`<repo>/blaze.rs`): standalone per-repo env, packages, and pure build rules.
//! - [`HomeSpec`] (`~/.blaze/home.rs`): standalone Home Manager replacement on macOS/Linux, OR
//!   embedded inside [`SystemSpec`].
//! - [`SystemSpec`] (`system.rs`): unified host spec for `DarwinAarch64` (`nix-darwin`),
//!   `LinuxAarch64` (`NixOS`), and `BlazeOsBareMetalAarch64` (bare-metal `blazeOS`).

#![blaze::sans_io]

mod digest;
mod eval;
mod models;
mod parse;

use blaze_lex::TokenKind;

use crate::ArenaGuard;
#[cfg(test)]
use crate::types::HostPlatform;
use crate::types::{Digest32, Target};

pub use crate::lock::EnvVar;
pub use digest::compute_eval_cache_key;
pub use eval::{eval_env_source, eval_home_source, eval_system_source};
pub use models::{
    BareMetalSpec, BuildRule, DarwinDefaultSpec, DotfileSpec, FirewallPortSpec, HomeSpec,
    PkgSpec, RepoEnv, RuleAction, ServiceSpec, SysctlSpec, SystemSpec,
};

/// Maximum tokens accepted by [`PureBlazeEval`] in a single config file (Rule 18).
pub const MAX_EVAL_TOKENS: usize = 32_768;
/// Maximum `const` / `let` bindings in a single pure config evaluation (Rule 18).
pub const MAX_EVAL_BINDINGS: usize = 256;
/// Default deterministic step budget for [`PureBlazeEval`] (Rule 18).
pub const DEFAULT_EVAL_STEPS: u32 = 16_384;

/// Deterministic step and resource bounds for evaluating a `#[blaze::pure]` config file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PureEvalBudget {
    pub max_steps: u32,
    pub max_tokens: usize,
    pub max_bindings: usize,
}

impl PureEvalBudget {
    /// Production default bounds.
    pub const SHIPPED: PureEvalBudget = PureEvalBudget {
        max_steps: DEFAULT_EVAL_STEPS,
        max_tokens: MAX_EVAL_TOKENS,
        max_bindings: MAX_EVAL_BINDINGS,
    };
}

/// Content-addressed read-only tree handle passed into pure build/config evaluation.
/// Replaces ambient filesystem reads so `EffectSet::EMPTY` stays sound.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ReadOnlyTree<'a> {
    pub root: &'a str,
    pub content_digest: Digest32,
}

/// Lexed non-trivia token with source byte slice and 1-based line number.
#[derive(Clone, Copy, Debug)]
struct LexTok<'a> {
    kind: TokenKind,
    text: &'a str,
    line: u32,
}

/// Frozen `const` / `let` string binding during pure config evaluation.
#[derive(Clone, Copy, Debug)]
struct StrBinding<'a> {
    name: &'a str,
    value: &'a str,
}

/// Bounded sans-IO evaluator for pure deterministic Blaze config files
/// (`blaze.rs`, `~/.blaze/home.rs`, `system.rs`).
pub struct PureBlazeEval<'a> {
    host: Target,
    budget: PureEvalBudget,
    steps: u32,
    tokens: ArenaGuard<'a, LexTok<'a>>,
    pos: usize,
    bindings: ArenaGuard<'a, StrBinding<'a>>,
}

#[cfg(test)]
#[test]
fn config_scope_and_package_defaults() {
    let frame = blaze_mem::Frame::with_reserve(2 << 20, blaze_mem::Tag::Other).expect("test frame");
    let arena = frame.arena();
    let source = r#"
        #[blaze::pure]
        pub fn home(host: Target) -> Home {
            let version = "outer";
            let mut h = Home::new();
            if true {
                let version = "inner";
                h = h.pkg(Pkg::registry("pkg", version));
            } else {
                h = h.blaze("skipped");
            }
            return h.blaze(version);
        }
    "#;
    let home = eval_home_source(source, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena)
        .expect("evaluate scoped home");
    assert_eq!(home.blaze_version, "outer");
    assert_eq!(home.packages.as_slice(), &[PkgSpec::registry("pkg", "inner", HostPlatform::DarwinAarch64)]);
    for invalid in [
        r#"fn home() -> Home { let a = b; let b = a; Home::new().blaze(a) }"#,
        r#"#[blaze::pure] fn home(host: Target) -> Home { Home::new().dotfile("../x", "x") }"#,
        r#"#[blaze::pure] fn home(host: Target) -> Home { Home::new().pkg(Pkg::registry("x", "1"), "x") }"#,
        r#"#[blaze::pure] fn home(host: Target) -> Home { Home::new() }
           #[blaze::pure] fn home(host: Target) -> Home { Home::new() }"#,
    ] {
        assert!(eval_home_source(invalid, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena).is_err());
    }
    for invalid in [
        r#"fn system() -> System { System::new().bare_metal("nic", "../dev:/cas") }"#,
        r#"fn system() -> System { System::new().bare_metal("nic", "nvme0n1:/cas/../etc") }"#,
    ] {
        assert!(eval_system_source(invalid, Target::DARWIN_AARCH64, PureEvalBudget::SHIPPED, arena).is_err());
    }
}
