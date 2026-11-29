//! Every rule a [`crate::Report`] can name (`Report::rule`), with the long text `blaze explain
//! <rule>` prints. One home: a refusal names its rule by id here and nowhere spells its long
//! text itself. Ids are `area:name`, sorted, so [`find`] searches them.

/// One rule: its id, a line saying what it holds, and the long text: why, and the ways out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rule {
    pub id: &'static str,
    pub title: &'static str,
    pub text: &'static str,
}

/// Sorted by id.
pub const RULES: &[Rule] = &[
    Rule {
        id: "build-script:error",
        title: "a build script logged an error, which fails its package's build",
        text: "A build script that prints `cargo::error=MESSAGE` (or `cargo:error=`) fails the build of its \
               package, as cargo fails it, even when it exits 0. blaze shows each message it logged; a script \
               that also prints `cargo:blaze-report=` lines says its failure as a report of its own, with the \
               facts and fixes it knows (docs/v2/plan/design/structured-output.md, \"Build scripts\").\n\n\
               Everything that depends on the package is held back: `blaze explain <package>` lists it.",
    },
    Rule {
        id: "build-script:failed",
        title: "a build script exited with an error or was killed",
        text: "A build script that exits with a code other than 0, or is killed by a signal, fails the build of \
               its package. blaze shows how it ended and the last lines it wrote to stderr and stdout; what it \
               printed in full is in its log when the report names one.\n\n\
               Everything that depends on the package is held back: `blaze explain <package>` lists it.",
    },
    Rule {
        id: "build-script:output",
        title: "blaze can't read what a build script printed",
        text: "A build script's `cargo:` and `cargo::` lines are read as cargo reads them; a line cargo would \
               refuse (an unknown `cargo::` key, a malformed value) fails the build of its package, naming the \
               line.",
    },
    Rule {
        id: "llvm:pin",
        title: "blaze links only the LLVM pins/llvm.json pins",
        text: "blaze links exactly one LLVM: the version and commit pins/llvm.json pins, built \
               by `.github/scripts/llvm.py build`, which writes `blaze-llvm.json` into the prefix it makes. \
               llvm-sys's build script finds it only through LLVM_SYS_231_PREFIX: no other variable, no PATH, \
               no Homebrew. A stock LLVM, or a build at another commit, is refused, since code generated against \
               another LLVM is not the code blaze's tests and caches are of.\n\n\
               Ways out: unpack the release for your target with `python3 .github/scripts/llvm.py '{\"command\": \"fetch\", \
               \"target\": \"<triple>\", \"dir\": \"<dir>\"}'` and set LLVM_SYS_231_PREFIX to <dir>; for a target \
               llvm.json has no release for, build one with the `llvm` workflow (.github/workflows/llvm.yaml).",
    },
    Rule {
        id: "sandbox:link-arg",
        title: "a sandboxed build script may give the linker only listed arguments",
        text: "A build script runs in the sandbox (docs/v2/plan/design/build-scripts.md), \
               and what it prints reaches every link of its package and of what links it, so its \
               `rustc-link-arg` lines (and their -bins, -bin=, -tests, -benches, -examples and -cdylib forms) \
               may give only arguments that change how the output is linked, never which program links it or \
               what it loads: the listed linker flags, `-lNAME`, and an rpath to $ORIGIN or to a directory \
               `rustc-link-search` may name.\n\n\
               There is no way to run a script outside the sandbox. A library or tool from outside the \
               package comes in as a pinned native input (docs/v2/plan/design/native-inputs.md): a \
               [workspace.metadata.blaze.native.<name>] table in the workspace's root manifest names its pin \
               file, the variable the script is given and the packages given it, and the script sees it \
               read-only at /native/<name>.",
    },
    Rule {
        id: "sandbox:link-dir",
        title: "a sandboxed build script may name only its own, its build's and the system's library directories",
        text: "A build script runs in the sandbox, and a `rustc-link-search` (or a `-L` in `rustc-flags`) it \
               prints reaches every link of its package and of what links it. So the directory must be inside \
               its OUT_DIR, its package, the build directory (its dependencies' OUT_DIRs), the Apple SDK, or \
               a pinned native input it is given (/native/<name>).\n\n\
               There is no way to run a script outside the sandbox, and no list of the machine's own \
               directories to add. A library from outside the package comes in as a pinned native input \
               (docs/v2/plan/design/native-inputs.md): a [workspace.metadata.blaze.native.<name>] table in the \
               workspace's root manifest names its pin file (archive, size, SHA-256 and tree digest), the \
               variable the script is given (set to /native/<name>) and the packages given it.",
    },
    Rule {
        id: "sandbox:rustc-env",
        title: "a sandboxed build script may not set a variable cargo or the toolchain owns",
        text: "A build script's `rustc-env=NAME=VALUE` sets NAME for its package's compilation. A sandboxed \
               script may not set what cargo gives a crate itself (CARGO_PKG_*, CARGO_BIN_EXE_*, CARGO_MANIFEST_DIR \
               and the rest) or what rustc, rustdoc or cargo read while building it (RUSTC_BOOTSTRAP, RUSTFLAGS, \
               RUSTC_WRAPPER and the rest): that would change another tool's behaviour or a crate's identity \
               from outside the sandbox.\n\n\
               There is no way to run a script outside the sandbox. A crate that needs such a variable set \
               is patched (a `[patch]` of the crate that does not set it); a native tool it runs is a pinned \
               native input (docs/v2/plan/design/native-inputs.md), and a spawn of it is answered from that \
               pinned tool's recorded facts or refused by name.",
    },
];

/// The rule `id` names.
pub fn find(id: &str) -> Option<&'static Rule> {
    RULES.binary_search_by(|rule| rule.id.cmp(id)).ok().map(|at| &RULES[at])
}

/// `rule` as `blaze explain` prints it: its id and title, then its long text.
pub fn explain_into(out: &mut String, rule: &Rule) {
    out.push_str(rule.id);
    out.push_str(": ");
    out.push_str(rule.title);
    out.push_str("\n\n");
    out.push_str(rule.text);
    out.push('\n');
}
