//! Workspace, Cargo Manifest, and Minimal Transitive Sysroot Closure Loader.
//!
//! Silicon-floor invariants:
//! - Flat SoA `std.MultiArrayList` tables for crates and parsed source files.
//! - Minimal transitive sysroot closure:
//!     * `#![no_core]` -> 0 sysroot crates
//!     * `#![no_std]`  -> 1 sysroot crate (`core` only; zero `std`/`alloc` tax)
//!     * normal        -> minimal (`core`, `alloc`, `std` — zero 22-crate tax!)
//! - Single-file `.bl` or `.rs` mode AND multi-crate Cargo workspace directory mode.

const std = @import("std");
const Allocator = std.mem.Allocator;
const registry = @import("../../store/registry_store.zig");
const cas = @import("../../cas.zig");
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
pub const sysroot_loader = @import("../sysroot_loader.zig");
const runner = @import("../../front/build_script_runner.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const lang = @import("../../lang/mod.zig");
const loadWorkspaceDir = @import("directory.zig").loadWorkspaceDir;
pub const source_extensions = @import("discovery.zig").source_extensions;
pub const module_suffixes = @import("discovery.zig").module_suffixes;
pub const isSource = @import("discovery.zig").isSource;
pub const sourceStem = @import("discovery.zig").sourceStem;
pub const isDirRoot = @import("discovery.zig").isDirRoot;
pub const pathExists = @import("discovery.zig").pathExists;
pub const implicitSource = @import("discovery.zig").implicitSource;
const readFileAnyPath = @import("discovery.zig").readFileAnyPath;
pub const sourceStamp = @import("discovery.zig").sourceStamp;
pub const externalInput = @import("discovery.zig").externalInput;
pub const readSource = @import("discovery.zig").readSource;
pub const readStamped = @import("discovery.zig").readStamped;
const CargoGraph = @import("graph.zig").CargoGraph;
const read = @import("packages.zig").read;
const register = @import("packages.zig").register;
const canonical = @import("packages.zig").canonical;
pub const parseExpanded = @import("expansion.zig").parseExpanded;
pub const commitExpanded = @import("expansion.zig").commitExpanded;
pub const ModuleSource = @import("expansion.zig").ModuleSource;
pub const mayExpand = @import("expansion.zig").mayExpand;
pub const expandModuleTree = @import("expansion.zig").expandModuleTree;
pub const appendMacroExports = @import("cache.zig").appendMacroExports;
pub const depPackKey = @import("cache.zig").depPackKey;
pub const appendDepExports = @import("cache.zig").appendDepExports;

pub const SymId = cas.SymId;
pub const CrateId = u32;
pub const FileId = u32;
pub const NONE: u32 = std.math.maxInt(u32);

pub const SysrootTier = enum(u8) {
    no_core = 0,
    no_std = 1,
    std = 2,
};

pub fn sysrootCratesForTier(tier: SysrootTier) []const []const u8 {
    return switch (tier) {
        .no_core => &.{},
        .no_std => &.{"core"},
        .std => &.{ "core", "alloc", "std" },
    };
}

pub const CrateRow = struct {
    name: SymId,
    edition: SymId,
    sysroot_tier: SysrootTier,
    root_file: FileId,
    file_start: u32,
    file_len: u32,
    dep_start: u32,
    dep_len: u32,
};

pub const SourceFileRow = struct {
    origins: @import("../../front/edition.zig").Origins = .{},
    path: SymId,
    crate_id: CrateId,
    src: []const u8,
    lexed: lexer.LexResult,
    ast: parser.Ast,
    content_id: cas.ContentId,
    owns_src: bool,
    batch_owned: bool = false,
};

pub const DepSpec = struct {
    name: []const u8,
    path: []const u8,
};

pub const UsingCapabilities = struct {
    net: bool = false,
    rpc: bool = false,
    cas: bool = false,

    // using_caps lowers a declaration into a parameter and a matching
    // let at function entry. Inspect only active functions of the root crate.
    fn collect(w: *const Workspace, gpa: Allocator, io: std.Io) !UsingCapabilities {
        var result: UsingCapabilities = .{};
        for (0..w.files.len) |i| {
            const row = w.files.get(i);
            if (row.crate_id != 0 or row.ast.cfg_disabled_nodes.contains(0)) continue;
            var checked_source = false;
            for (row.ast.nodes.items(.tag), 0..) |tag, n| {
                if (tag != .item_fn or row.ast.cfg_disabled_nodes.contains(@intCast(n)) or row.ast.cfg_test_nodes.contains(@intCast(n))) continue;
                const info = row.ast.fnInfo(@intCast(n));
                if (info.body == parser.null_node) continue;
                const body = row.ast.nodes.get(info.body);
                const stmts = row.ast.extra_data.items[body.lhs..body.rhs];
                for (info.params) |p| {
                    const param = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[p]);
                    if (!std.mem.startsWith(u8, param, "__cap_")) continue;
                    // Only .bl files go through using_caps before this scan.
                    // Reject a user-written copy of the lowering's private names.
                    const path = w.interner.get(row.path);
                    if (!std.mem.endsWith(u8, path, ".bl")) continue;
                    if (!checked_source) {
                        const raw = try readFileAnyPath(gpa, io, path);
                        defer gpa.free(raw);
                        const tokens = try lang.codeTokens(gpa, raw);
                        defer gpa.free(tokens);
                        var declared = false;
                        for (tokens) |token| {
                            if (std.mem.startsWith(u8, token.text, "__cap_")) return error.UndeclaredCapability;
                            if (token.is("using")) declared = true;
                        }
                        if (!declared) return error.UndeclaredCapability;
                        checked_source = true;
                    }
                    for (stmts) |s| {
                        const stmt = row.ast.nodes.get(s);
                        if (stmt.tag != .stmt_let or stmt.rhs == parser.null_node) break;
                        const binding = row.lexed.slice(row.src, stmt.main_tok + 1);
                        const init = row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[stmt.rhs]);
                        if (!std.mem.eql(u8, init, param)) continue;
                        inline for (.{ "net", "rpc", "cas" }) |name| {
                            if (std.mem.eql(u8, param, "__cap_" ++ name) and std.mem.eql(u8, binding, name)) @field(result, name) = true;
                        }
                    }
                }
            }
        }
        return result;
    }
};

pub const LoadOptions = struct {
    pub fn cargoPaths(self: LoadOptions) CargoPaths {
        return .{ .cargo_home = lookupEnv(self.environ, "CARGO_HOME"), .home = lookupEnv(self.environ, "HOME") };
    }

    pub const FetchLocked = *const fn (Allocator, std.Io, []const u8, []const u8, *const manifest.LockPackage) anyerror!void;

    pub const CargoPaths = struct {
        cargo_home: ?[]const u8,
        home: ?[]const u8,

        pub fn cargoHome(self: CargoPaths, tmp: Allocator) ![]const u8 {
            return self.cargo_home orelse try std.fs.path.join(tmp, &.{ self.home orelse return error.MissingCargoHome, ".cargo" });
        }
    };

    /// What a loader can say beyond an error's name. An error that the
    /// callback returns replaces the loader's own.
    pub const Report = union(enum) {
        missing_source: []const u8,
        missing_workspace_field: struct { manifest: []const u8, field: []const u8 },
        /// Packages whose build scripts did not run.
        skipped_build_scripts: []const []const u8,
    };

    pub fn missingManifest(self: LoadOptions, tmp: Allocator, dir: []const u8) anyerror {
        const report = self.report orelse return error.MissingDependencyManifest;
        report(.{ .missing_source = std.fs.path.join(tmp, &.{ dir, "Cargo.toml" }) catch |err| return err }) catch |err| return err;
        return error.MissingDependencyManifest;
    }

    pub fn missing(self: LoadOptions, path: []const u8) anyerror {
        if (self.report) |report| report(.{ .missing_source = path }) catch |err| return err;
        return error.FileNotFound;
    }

    pub fn registryHome(self: LoadOptions) ?[]const u8 {
        return self.registry_home orelse lookupEnv(self.environ, "HOME");
    }

    pub fn heapsEnabled(self: LoadOptions) bool {
        if (self.heap_policy == .disabled) return false;
        return self.registry_home != null or !std.mem.eql(u8, lookupEnv(self.environ, "BLAZE_NO_DEP_HEAP") orelse "", "1");
    }

    pub fn snapshotSlot(self: LoadOptions, input: struct {
        mode: []const u8,
        root: []const u8,
        name: []const u8,
        edition: []const u8,
        cfg: macro.CfgEnv,
    }) cas.ContentId {
        const config = depPackKey(&.{ .name = input.name, .version = self.target }, input.mode, input.edition, input.cfg, self);
        return registry.identity(config, input.root);
    }
    pub fn hasFeatureSelection(self: LoadOptions) bool {
        return self.features.len != 0 or self.all_features or self.no_default_features;
    }

    /// Pre-load keys cannot consult the resolved graph. Frame the request
    /// separately from the manifest inventory and resolved per-crate cfg.
    pub fn featureKey(self: LoadOptions) cas.ContentId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.features.v1");
        h.update(&.{ @intFromBool(self.all_features), @intFromBool(self.no_default_features) });
        for (self.features) |name| h.update(&cas.hashRaw(name));
        var id: cas.ContentId = undefined;
        h.final(&id);
        return id;
    }

    // Only CLI callers grant permission to fetch an absent registry.
    fetch_locked: ?FetchLocked = null,
    report: ?*const fn (Report) anyerror!void = null,

    /// Indexing tools request every member. Commands at a workspace root
    /// without a package argument use Cargo's default selection.
    workspace_selection: enum { all, defaults } = .all,

    expansion_failure: ?struct { arena: Allocator, result: *macro.ExpansionDiagnostic } = null,
    using_capabilities: ?*?UsingCapabilities = null,
    /// An isolated registry uses this absolute home and heap_policy directly.
    registry_home: ?[]const u8 = null,
    heap_policy: enum { registry_only, all, disabled } = .registry_only,
    target: []const u8 = "aarch64-apple-darwin",
    patch_policy: manifest.patches.PatchPolicy = .{},
    /// Caller owns the cache arena across workspace loads.
    build_scripts: ?struct { cache: *runner.Cache, allocator: Allocator, files: []const runner.Pair = &.{} } = null,
    features: []const []const u8 = &.{},
    all_features: bool = false,
    no_default_features: bool = false,

    dep_interface_only: bool = false,
    /// Structural scans and their workspace digest are independent of parsing.
    /// Run them only for telemetry consumers or an explicit BLAZE_GPU_LEX mode.
    auto_lex_telemetry: bool = false,
    compute_content_hashes: bool = true,
    resolve_cargo_lock: bool = false,
    environ: std.process.Environ = .empty,
    jobs: u32 = 0,
    deps: []const DepSpec = &.{},
    /// An explicit example can be anywhere relative to its declaring package.
    example_dir: ?[]const u8 = null,
    include_tests: bool = false,
};

pub const LexBatch = @import("../../front/workspace_lex.zig").WorkspaceLexBatch;

pub fn lexMode(opts: LoadOptions) LexBatch.Mode {
    const value = lookupEnv(opts.environ, "BLAZE_GPU_LEX") orelse return .auto;
    if (std.mem.eql(u8, value, "1")) return .gpu;
    if (std.mem.eql(u8, value, "0")) return .cpu;
    return .auto;
}

pub const Edition = @import("../../front/edition.zig").Edition;
pub const Workspace = struct {
    pub fn crateEdition(self: *const Workspace, id: CrateId) Edition {
        return Edition.fromString(self.interner.get(self.crates.items(.edition)[id]));
    }

    pub fn editionAt(self: *const Workspace, file: FileId, token: u32) Edition {
        const base = self.crateEdition(self.files.items(.crate_id)[file]);
        const origins = self.files.items(.origins)[file];
        if (origins.runs.items.len == 0) return base;
        return origins.at(self.files.items(.lexed)[file].tokens.items(.start)[token], base);
    }

    library_file: ?u32 = null,
    deferred_bodies: std.AutoHashMapUnmanaged(parser.NodeIndex, u32) = .empty,
    /// Directory members before macro expansion, or resolved files for single-root loads.
    lex_telemetry: ?LexBatch.Telemetry = null,

    shards: []*std.heap.ArenaAllocator = &.{},
    compute_content_hashes: bool = true,
    /// Wall times for build --stats, measured across the worker joins.
    dep_probe_ns: i96 = 0,
    parse_expand_ns: i96 = 0,
    global_registry_hits: usize = 0,
    dep_pack_hits: usize = 0,
    dep_pack_misses: usize = 0,
    dep_heaps: std.ArrayListUnmanaged(registry.Heap) = .empty,
    dep_packs: std.AutoHashMapUnmanaged(CrateId, registry.Pack) = .empty,
    interner: cas.StringInterner,
    crates: std.MultiArrayList(CrateRow) = .{},
    files: std.MultiArrayList(SourceFileRow) = .{},
    crate_dep_edges: std.ArrayListUnmanaged(CrateDepEdge) = .empty,
    crate_dag_order: std.ArrayListUnmanaged(CrateId) = .empty,
    /// Maps `(@as(u64, parent_file_id) << 32) | mod_node_index` -> child `FileId` for out-of-line `mod foo;`.
    mod_files: std.AutoHashMapUnmanaged(u64, FileId) = .empty,
    /// Deduplicated transitive sysroot flags: [0] = core, [1] = alloc, [2] = std.
    sysroot_present: [3]bool = .{ false, false, false },
    include_tests: bool = false,

    pub fn needsBatch(self: *Workspace, io: std.Io, sources: []const []const u8, mode: LexBatch.Mode) !bool {
        if (mode == .gpu) return true;
        var bytes: usize = 0;
        for (sources) |src| bytes = try std.math.add(usize, bytes, src.len);
        if (bytes >= 4 * 1024 * 1024) return true;
        if (mode == .auto) return false;

        // Explicit CPU telemetry uses the original slices, without a slab.
        const simd = @import("../../fast/simd_lex.zig");
        const start = std.Io.Clock.awake.now(io);
        var hash = std.crypto.hash.Blake3.init(.{});
        var total: usize = 0;
        for (sources) |src| {
            hash.update(src);
            var blocks = std.mem.window(u8, src, 64, 64);
            while (blocks.next()) |block| {
                var masks: [1]simd.Masks = undefined;
                simd.scanBlocks(block, &masks);
                const m = masks[0];
                total += @popCount(m.newline | m.quote | m.brace | m.comment);
            }
        }
        var digest: [32]u8 = undefined;
        hash.final(&digest);
        const us = @as(f64, @floatFromInt(@max(1, start.durationTo(std.Io.Clock.awake.now(io)).nanoseconds))) / 1000;
        self.lex_telemetry = .{
            .backend = if (@import("builtin").cpu.arch.endian() == .little and bytes >= 64) .neon_parallel else .scalar,
            .total_bytes = bytes,
            .file_count = sources.len,
            .elapsed_us = us,
            .throughput_gb_s = @as(f64, @floatFromInt(bytes)) / us / 1000,
            .structural_tokens = total,
            .workspace_blake3 = digest,
        };
        return false;
    }

    fn scanResolved(self: *Workspace, gpa: Allocator, io: std.Io, opts: LoadOptions) !void {
        const sources = self.files.items(.src);
        const mode = lexMode(opts);
        if (mode == .auto and !opts.auto_lex_telemetry) return;
        if (!try self.needsBatch(io, sources, mode)) return;
        var batch = try LexBatch.init(gpa, sources);
        defer batch.deinit();
        self.lex_telemetry = try batch.run(io, mode);
    }

    pub fn initEmpty(gpa: Allocator, include_tests: bool) !Workspace {
        return .{ .interner = try cas.StringInterner.init(gpa), .include_tests = include_tests };
    }

    pub fn deinit(self: *Workspace, gpa: Allocator) void {
        for (self.dep_heaps.items) |*heap| heap.deinit();
        self.dep_heaps.deinit(gpa);
        var packs = self.dep_packs.valueIterator();
        while (packs.next()) |pack| pack.deinit();
        self.dep_packs.deinit(gpa);
        const srcs = self.files.items(.src);
        const lexeds = self.files.items(.lexed);
        const asts = self.files.items(.ast);
        const owns = self.files.items(.owns_src);
        for (0..self.files.len) |i| {
            if (self.files.items(.batch_owned)[i]) continue;
            self.files.items(.origins)[i].deinit(gpa);
            asts[i].deinit(gpa);
            lexeds[i].deinit(gpa);
            if (owns[i]) gpa.free(srcs[i]);
        }
        for (self.shards) |shard| {
            shard.deinit();
            gpa.destroy(shard);
        }
        gpa.free(self.shards);
        self.deferred_bodies.deinit(gpa);
        self.files.deinit(gpa);
        self.crates.deinit(gpa);
        self.crate_dep_edges.deinit(gpa);
        self.crate_dag_order.deinit(gpa);
        self.mod_files.deinit(gpa);
        self.interner.deinit(gpa);
    }

    pub inline fn lookupModFile(self: *const Workspace, parent_file: FileId, mod_node: parser.NodeIndex) ?FileId {
        return self.mod_files.get((@as(u64, parent_file) << 32) | @as(u64, mod_node));
    }

    pub fn sysrootCrateCount(self: *const Workspace) u32 {
        var c: u32 = 0;
        for (self.sysroot_present) |present| {
            if (present) c += 1;
        }
        return c;
    }

    /// Generated library outlines are appended after the input files.
    pub fn sourceFileCount(self: *const Workspace) usize {
        return self.library_file orelse self.files.len;
    }

    pub fn totalParseErrors(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.error_count;
        return total;
    }

    pub fn totalInvalidTokens(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.lexed)) |l| total += l.invalid_count;
        return total;
    }

    pub fn totalFns(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.fn_count;
        return total;
    }

    pub fn totalItems(self: *const Workspace) u32 {
        var total: u32 = 0;
        for (self.files.items(.ast)) |a| total += a.summary.item_count;
        return total;
    }

    pub fn totalTokens(self: *const Workspace) usize {
        var total: usize = 0;
        for (self.files.items(.lexed)) |l| total += l.tokens.len;
        return total;
    }

    pub fn totalNodes(self: *const Workspace) usize {
        var total: usize = 0;
        for (self.files.items(.ast)) |a| total += a.nodeCount();
        return total;
    }

    pub fn recordSysrootTier(self: *Workspace, tier: SysrootTier) void {
        switch (tier) {
            .no_core => {},
            .no_std => {
                self.sysroot_present[0] = true; // core only
            },
            .std => {
                self.sysroot_present[0] = true; // core
                self.sysroot_present[1] = true; // alloc
                self.sysroot_present[2] = true; // std
            },
        }
    }

    /// Loads an in-memory single-file Rust crate (zero disk I/O).
    pub fn loadFromSource(gpa: Allocator, crate_name: []const u8, src: []const u8) !Workspace {
        var ws = try initEmpty(gpa, false);
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
        try ws.crate_dag_order.append(gpa, 0);
        return ws;
    }

    /// Loads an in-memory root crate linked against one or more local dependency crates on disk.
    pub fn loadFromSourceWithOptions(
        gpa: Allocator,
        io: std.Io,
        crate_name: []const u8,
        src: []const u8,
        opts: LoadOptions,
    ) !Workspace {
        var ws = try initEmpty(gpa, opts.include_tests);
        errdefer ws.deinit(gpa);
        try ws.addInMemoryCrate(gpa, crate_name, src);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        var graph = CargoGraph{ .tmp = arena.allocator(), .io = io, .report = opts.report };
        graph.memory_root = true;
        try register(&graph, "", .{});
        try graph.resolve(&ws, gpa, opts, null);
        try ws.scanResolved(gpa, io, opts);
        return ws;
    }

    fn addInMemoryCrate(self: *Workspace, gpa: Allocator, crate_name: []const u8, src_in: []const u8) !void {
        return self.addSource(gpa, crate_name, src_in, false);
    }

    pub fn addSource(self: *Workspace, gpa: Allocator, crate_name: []const u8, src_in: []const u8, outline_only: bool) !void {
        const cfg_env = macro.CfgEnv{ .is_test = self.include_tests and !outline_only };
        var committed = false;
        var owned = try lang.expandBlazeSource(gpa, crate_name, src_in);
        errdefer if (!committed) if (owned) |buf| gpa.free(buf);
        if (try macro.MacroEngine.expandSource(gpa, owned orelse src_in, &cfg_env, .{ .file_path = crate_name, .module_path = crate_name })) |expanded| {
            if (owned) |buf| gpa.free(buf);
            owned = expanded;
        }
        const src = owned orelse src_in;
        const owns_src = owned != null;
        var lexed = try lexer.lex(gpa, src);
        errdefer if (!committed) lexed.deinit(gpa);
        var ast = try parser.parseItems(gpa, src, &lexed.tokens, &cfg_env, if (outline_only) &self.deferred_bodies else null);
        errdefer if (!committed) ast.deinit(gpa);

        const tier = detectSysrootTier(&ast.summary);
        if (!outline_only) self.recordSysrootTier(tier);

        const crate_id: CrateId = @intCast(self.crates.len);
        const file_id: FileId = @intCast(self.files.len);
        const name_sym = try self.interner.intern(gpa, crate_name);
        const ed_sym = try self.interner.intern(gpa, "2024");
        const path_sym = try self.interner.intern(gpa, "<memory>");
        const content_id = cas.hashDomain("blaze.src.v1", src);

        try self.files.append(gpa, .{
            .path = path_sym,
            .crate_id = crate_id,
            .src = src,
            .lexed = lexed,
            .ast = ast,
            .content_id = content_id,
            .owns_src = owns_src,
        });
        committed = true;

        try self.crates.append(gpa, .{
            .name = name_sym,
            .edition = ed_sym,
            .sysroot_tier = tier,
            .root_file = file_id,
            .file_start = file_id,
            .file_len = 1,
            .dep_start = 0,
            .dep_len = 0,
        });
    }

    /// Loads a single .bl or .rs file with its modules, or a workspace directory.
    pub fn loadFromPath(gpa: Allocator, io: std.Io, path: []const u8) !Workspace {
        return loadFromPathWithOptions(gpa, io, path, .{});
    }

    pub fn loadFromPathWithOptions(gpa: Allocator, io: std.Io, path: []const u8, opts: LoadOptions) !Workspace {
        var ws = if (isSource(path)) try loadSourcePath(gpa, io, path, opts) else try loadWorkspaceDir(gpa, io, path, opts);
        errdefer ws.deinit(gpa);
        if (opts.using_capabilities) |caps| caps.* = try UsingCapabilities.collect(&ws, gpa, io);
        return ws;
    }

    fn loadSourcePath(gpa: Allocator, io: std.Io, path: []const u8, opts: LoadOptions) !Workspace {
        var ws = try initEmpty(gpa, opts.include_tests);
        ws.compute_content_hashes = opts.compute_content_hashes;
        errdefer ws.deinit(gpa);

        const base = std.fs.path.basename(path);
        const stem = sourceStem(base);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        var graph = CargoGraph{ .tmp = arena.allocator(), .io = io, .report = opts.report };
        var base_dir = try canonical(&graph, opts.example_dir orelse std.fs.path.dirname(path) orelse ".");
        var m = try read(&graph, base_dir);
        if (opts.example_dir != null and m == null) return opts.missingManifest(graph.tmp, base_dir);
        var ancestor = base_dir;
        for (0..4) |_| {
            if (m != null) break;
            ancestor = std.fs.path.dirname(ancestor) orelse break;
            m = try read(&graph, ancestor);
            if (m != null) base_dir = ancestor;
        }
        try register(&graph, base_dir, m orelse .{});
        try graph.prepareRoot(opts);
        try graph.resolve(&ws, gpa, opts, .{ .name = stem, .path = path });
        try ws.scanResolved(gpa, io, opts);
        return ws;
    }
};
pub fn detectSysrootTier(summary: *const parser.AstSummary) SysrootTier {
    if (summary.has_no_core) return .no_core;
    if (summary.has_no_std) return .no_std;
    return .std;
}

pub const CrateDepEdge = struct { from: CrateId, to: CrateId, alias: SymId };

pub fn normalizeCrateName(gpa: Allocator, name: []const u8) ![]u8 {
    const buf = try gpa.dupe(u8, name);
    std.mem.replaceScalar(u8, buf, '-', '_');
    return buf;
}

pub fn lookupEnv(environ: std.process.Environ, comptime name: [:0]const u8) ?[]const u8 {
    if (@import("builtin").os.tag != .windows) return environ.getPosix(name) orelse envVar(name);
    return envVar(name) orelse if (comptime std.mem.eql(u8, name, "HOME")) envVar("USERPROFILE") else null;
}

pub fn envVar(name: [*:0]const u8) ?[]const u8 {
    return std.mem.span(@import("../../store/os_fast.zig").getenv(name) orelse return null);
}

test "late module discovery preserves sibling roots and module links" {
    const gpa = std.testing.allocator;
    var ws = try Workspace.initEmpty(gpa, false);
    defer ws.deinit(gpa);
    for ([_][]const u8{ "a", "b", "a_child", "b_child" }) |name|
        try ws.addInMemoryCrate(gpa, name, "");
    ws.crates.len = 2;
    ws.files.items(.crate_id)[2] = 0;
    ws.files.items(.crate_id)[3] = 1;
    try ws.mod_files.put(gpa, 7, 2);
    try ws.mod_files.put(gpa, (@as(u64, 1) << 32) | 8, 3);
    var paths = [_]FileId{ 0, 1, 2, 3, NONE };
    var graph = CargoGraph{ .tmp = gpa, .io = std.testing.io, .batch_paths = &paths };
    try graph.groupFiles(&ws, gpa);
    try std.testing.expectEqualSlices(CrateId, &.{ 0, 0, 1, 1 }, ws.files.items(.crate_id));
    try std.testing.expectEqualSlices(FileId, &.{ 0, 2 }, ws.crates.items(.root_file));
    try std.testing.expectEqualSlices(u32, &.{ 0, 2 }, ws.crates.items(.file_start));
    try std.testing.expectEqualSlices(u32, &.{ 2, 2 }, ws.crates.items(.file_len));
    try std.testing.expectEqualSlices(FileId, &.{ 0, 2, 1, 3, NONE }, &paths);
    try std.testing.expectEqual(@as(?FileId, 1), ws.lookupModFile(0, 7));
    try std.testing.expectEqual(@as(?FileId, 3), ws.lookupModFile(2, 8));
}

test "workspace preserves front spans and counters" {
    const a = std.testing.allocator;
    for ([_][]const u8{
        "",                                      "/// docs\nfn f() { x! ( 42 ); } // end", "a/**doc*/b /* outer /*inner*/ */",
        "r##\"a b\"## b\"a b\" \"a b\"foo",      "1f32 0b2 'abc' 'a",                      "#! /bin/sh\nfn main(){}",
        "x \xff",                                "r##\"a b\"## b\"hello\" cr#\"raw\"#",    "//! docs\n/// doc\nmacro_rules! foo { ($x:expr) => { $x / 2 } }",
        "fn f<'a>(x: &'a str) -> &'a str { x }", "let a = \"//\"; // trailing",            "0b2",
        "1f32",                                  "'abc'",                                  "/* unclosed",
        "r#\"unclosed",
        "é λ",
    }) |src| {
        var want = try lexer.lex(a, src);
        defer want.deinit(a);
        var ws = try Workspace.loadFromSource(a, "test", src);
        defer ws.deinit(a);
        const got = ws.files.items(.lexed)[0];
        try std.testing.expectEqual(want.invalid_count, got.invalid_count);
        try std.testing.expectEqual(want.doc_comment_count, got.doc_comment_count);
        try std.testing.expectEqual(want.tokens.len, got.tokens.len);
        for (0..got.tokens.len) |i| try std.testing.expectEqual(want.tokens.get(i), got.tokens.get(i));
    }
}

test "crate recursion limit governs calls inside function bodies" {
    const alloc = std.testing.allocator;
    const ten = "a a a a a a a a a a ";
    const fifty = ten ++ ten ++ ten ++ ten ++ ten;
    const args = fifty ++ fifty ++ fifty ++ fifty;
    const program =
        \\macro_rules! count {
        \\    () => { 0usize };
        \\    ($head:tt $($rest:tt)*) => { 1usize + count!($($rest)*) };
        \\}
        \\pub fn n() -> usize {
        \\    count!(
    ++ args ++ ") }";
    var ws = try Workspace.loadFromSource(alloc, "count", "#![recursion_limit = \"512\"]\n" ++ program);
    defer ws.deinit(alloc);
    try std.testing.expect(std.mem.count(u8, ws.files.items(.src)[0], "1usize") >= 200);
    try std.testing.expectError(error.MaxExpansionDepth, Workspace.loadFromSource(alloc, "count", "#![recursion_limit = \"200\"]\n" ++ program));
}
