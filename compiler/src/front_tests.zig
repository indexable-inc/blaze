//! Keep test declarations here so Zig's front_tests. filter selects every topic.

const storage = @import("front/tests/storage.zig");
const syntax = @import("front/tests/syntax.zig");
const macros = @import("front/tests/macros.zig");
const workspace = @import("front/tests/workspace.zig");
const packages = @import("front/tests/packages.zig");
const semantics = @import("front/tests/semantics.zig");
const build_scripts = @import("front/tests/build_scripts.zig");
const c_toolchain = @import("front/tests/c_toolchain.zig");

test "cas: official BLAKE3 test vectors and domain separation" {
    try storage.blake3Vectors();
}

test "cas: flat StringInterner zero-per-string-alloc deduplication" {
    try storage.stringInterner();
}

test "cas: .zbp PackSlab round-trip, 1-bit tamper rejection, and SIMD BLAKE3 throughput" {
    try storage.packRoundTrip();
}

test "front: SoA memory layout invariants (9B/token, 13B/node) and lexer edge cases" {
    try syntax.soaLayout();
}

test "front: LIVE upstream ripgrep 105-file lex + Flat-SoA AST parse benchmark" {
    try storage.upstreamParse();
}

test "macro: #[cfg], #[cfg_attr], builtins, cfg_if!, s!->s2!, and transitive TextualEffect classifier" {
    try macros.macroExpansion();
}

test "regression: lexer EOF safety, parser cast/range edge cases, and dotted manifest keys" {
    try syntax.lexerAndCastEdges();
}

test "manifest: parse live ripgrep/Cargo.toml and crates/matcher/Cargo.toml" {
    try storage.upstreamManifest();
}

test "front: test attributes attach to individual functions" {
    try syntax.functionAttributes();
}

test "front: macro argument lists preserve source token indices and nested commas" {
    try syntax.argumentIndices();
}

test "front: lazy macro elements use file cfg and ignore unrelated attributes" {
    try syntax.lazyElements();
}

test "manifest: workspace dependencies and lib target stay separate from package dependencies" {
    try packages.workspaceDependencies();
}

test "workspace: ripgrep searcher discovers matcher for directory and single source" {
    try storage.matcherDiscovery();
}

test "workspace: ripgrep serial and automatic parallel parsing have identical sorted output" {
    try storage.parallelParse();
}

test "resolve: nested tests import parent bindings and preserve trait method order" {
    try workspace.nestedBindings();
}

test "front: host atomic widths agree across item gates and cfg expressions" {
    try workspace.atomicWidths();
}

test "front: target and feature cfg gates control workspace bindings" {
    try workspace.targetFeatures();
}

test "workspace: cfg_attr selects the active module path and applies sibling cfg" {
    try workspace.modulePath();
}

test "workspace: qualified exported TT muncher resolves hidden helper through $crate" {
    try workspace.exportedMuncher();
}

test "workspace: parallel dependency expansion preserves item IDs through glob reexports" {
    try workspace.dependencyIds();
}

test "macro: cfg_if selects the first matching branch and preserves helper calls" {
    try workspace.cfgIfBranches();
}

test "workspace: inherited cfg_if discovers nested disk modules and resolves reexports" {
    try workspace.inheritedCfgIf();
}

test "include! splices items at the root and inside a module without extra semicolons" {
    try macros.includeItems();
}

test "include! resolves nested paths relative to the included file and skips disabled calls" {
    try macros.nestedIncludes();
}

test "include! reports missing files and limits recursive inclusion" {
    try macros.includeErrors();
}

test "concat! decodes string escapes without double-escaping and round-trips control bytes" {
    try macros.concatEscapes();
}

test "front regression: negative impl is absent from positive trait lookup" {
    try semantics.negativeImpl();
}

test "front regression: binding flags and generic close before initializer" {
    try syntax.bindingFlags();
}

test "front regression: binary operators continue block expressions" {
    try syntax.blockOperators();
}

test "front regression: conditional no_std follows feature selection" {
    try workspace.conditionalNoStd();
}

test "front regression: standalone is_x86_feature_detected expands on baseline x86_64" {
    try macros.featureDetection();
}

test "front regression: macro locations, inactive generic items and delimiter EOF" {
    try macros.macroLocations();
}

test "front regression: lock version components and manifest inheritance" {
    try packages.lockVersions();
}

test "front regression: Cargo graph propagates test cfg to disk sources" {
    try workspace.diskCfg();
}

test "front regression: union offsets and aligned enum payloads" {
    try semantics.unionLayout();
}

test "front regression: generic keys include trailing arguments and qualified type identity" {
    try semantics.genericKeys();
}

test "front regression: occurs check rejects recursive bindings in both directions" {
    try semantics.occursCheck();
}

test "manifest: crates.io patch aliases, literal paths, dotted tables and index URL" {
    try packages.patchAliases();
}

test "manifest: Cargo config vendor replacement chains and cycles" {
    try packages.vendorCycles();
}

test "workspace: nested member inherits vendor and patch sources with and without Cargo.lock" {
    try packages.inheritedSources();
}

test "sysroot: locate and cache the parsed Blaze modules" {
    try packages.sysrootCache();
}

test "vendor: locate a library with both config and source directory" {
    try packages.vendorSearch();
}

test "workspace: unlocked roots filter optional patches and honor defaults" {
    try packages.optionalPatches();
}

test "workspace: ancestor lock prunes unavailable optional defaults but rejects missing required dependencies" {
    try packages.ancestorLock();
}

test "workspace: a git dependency is found by name in the checkout of its commit" {
    try packages.gitDependencies();
}

test "front: foreign safety qualifiers and named C variadics" {
    try syntax.foreignQualifiers();
}

test "front: const items, trait bounds, closures and nested projections" {
    try syntax.nestedProjections();
}

test "front: declarative macro forms and separator-free type captures" {
    try macros.declarativeForms();
}

test "front: tuple metavariable expressions and token boundaries" {
    try macros.tupleMetavariables();
}

test "front: gated fragments retain adjacent fields and remove whole if chains" {
    try macros.gatedFragments();
}

test "front: macro arm selection, optional suffix and built-in definitions" {
    try macros.armSelection();
}

test "front: local macro items, projected turbofish and cast shifts" {
    try syntax.localMacros();
}

test "front: capability signatures and scoped bindings preserve the following statement" {
    try syntax.scopedBindings();
}

test "front: pure functions, function pointers and array iterator bounds" {
    try syntax.pureFunctions();
}

test "build script patches: audited versions, gaps and boundaries" {
    try build_scripts.patchVersions();
}

test "build script patches: emitted cfgs differ from check-cfg declarations" {
    try build_scripts.emittedCfg();
}

test "build script patches: selective opt-outs normalize separators and preserve sibling crates" {
    try build_scripts.optOuts();
}

test "build-script patches combine env and repeated CLI options" {
    try build_scripts.patchOptions();
}

test "build-script patches select dependency modules independently and honor opt-outs" {
    try build_scripts.moduleSelection();
}

test "build-script runner rechecks env reads and isolates virtual writes" {
    try build_scripts.environmentReads();
}

test "build-script runner caches only observed inputs and lexes RAM output" {
    try build_scripts.observedInputs();
}

test "build-script runner supplies cfg and generated items to a loaded dependency" {
    try build_scripts.generatedItems();
}

test "build-script runner computes a lookup table in virtual OUT_DIR" {
    try build_scripts.lookupTable();
}

test "build-script runner updates a while loop counter and respects arithmetic precedence" {
    try build_scripts.loopArithmetic();
}

test "cc cache reuses real objects, tracks transitive headers and rejects corruption" {
    try c_toolchain.objectCache();
}

test "cc cache compiles C++ and normalizes independent flags" {
    try c_toolchain.cppFlags();
}

test "C sysroot ABI and cached fallback agree on all targets" {
    try c_toolchain.sysrootAbi();
}

test "C shim validates SSA and declines unsupported translation units" {
    try c_toolchain.shimValidation();
}

test "C shim cc cache selects SSA and executes on Apple Silicon" {
    try c_toolchain.shimExecution();
}

test "parser: const predicates preserve where clause and item boundaries" {
    try syntax.constPredicates();
}

test "parser: struct field defaults with nested literals" {
    try syntax.fieldDefaults();
}

test "front: literal rows preserve node order, spans and expression tails" {
    try syntax.literalRows();
}

test "front: macro hints in comments and strings need no expansion allocation" {
    try macros.commentHints();
}

test "front: recursive macro carries nested token trees across buffer reuse" {
    try macros.recursiveTrees();
}

test "front: dense table and expression tail stay in the initial node allocation" {
    try syntax.denseTable();
}

test "front: module discovery priority preserves declaration order and cfg edges" {
    try workspace.discoveryPriority();
}

test "front: balanced macro spans stop at the matching close or EOF" {
    try syntax.balancedSpans();
}

test "front: worker scratch reuse keeps earlier expanded modules alive" {
    try workspace.workerScratch();
}

test "workspace: inherited cfg_if keeps declaration order and macro_use scope across workers" {
    try workspace.declarationOrder();
}

test "front: CPU feature macros use target baselines and allow trailing commas" {
    try macros.cpuBaselines();
}

test "front: cfg_select expands only the first matching arm and diagnoses no match" {
    try macros.cfgSelect();
}

test "macro: empty item expansion consumes only its own outer attributes" {
    try macros.emptyExpansion();
}

test "workspace: published path dependency uses registry lock instead of publisher sibling" {
    try packages.publishedDependency();
}
