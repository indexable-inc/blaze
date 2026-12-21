const std = @import("std");
const Allocator = std.mem.Allocator;
const pool_api = @import("../../fast/work_pool.zig");
const lexer = @import("../../front/lexer.zig");
const runner = @import("../../front/build_script_runner.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const SymId = @import("mod.zig").SymId;
const CrateId = @import("mod.zig").CrateId;
const FileId = @import("mod.zig").FileId;
const NONE = @import("mod.zig").NONE;
const SourceFileRow = @import("mod.zig").SourceFileRow;
const LoadOptions = @import("mod.zig").LoadOptions;
const Workspace = @import("mod.zig").Workspace;
const normalizeCrateName = @import("mod.zig").normalizeCrateName;
const implicitSource = @import("discovery.zig").implicitSource;
const readFileAnyPath = @import("discovery.zig").readFileAnyPath;
const DiskSource = @import("packages.zig").DiskSource;
const Package = @import("packages.zig").Package;
const discoverSources = @import("packages.zig").discoverSources;
const vendorDir = @import("packages.zig").vendorDir;
const readLock = @import("packages.zig").readLock;
const lockedDep = @import("packages.zig").lockedDep;
const registryDir = @import("packages.zig").registryDir;
const gitDir = @import("packages.zig").gitDir;
const read = @import("packages.zig").read;
const canonical = @import("packages.zig").canonical;
const depDir = @import("packages.zig").depDir;
const parseExpanded = @import("expansion.zig").parseExpanded;
const commitExpanded = @import("expansion.zig").commitExpanded;
const ModuleSource = @import("expansion.zig").ModuleSource;
const ParsedFileSlot = @import("expansion.zig").ParsedFileSlot;
const appendMacroExports = @import("cache.zig").appendMacroExports;

pub const CargoGraph = struct {
    report: @FieldType(LoadOptions, "report") = null,
    skipped_scripts: std.ArrayList([]const u8) = .empty,
    batch_paths: []FileId = &.{},
    memory_root: bool = false,
    lock: ?manifest.CargoLock = null,
    lock_bytes: ?[]const u8 = null,
    root_dir: ?[]const u8 = null,
    patches: std.StringHashMapUnmanaged([]const u8) = .empty,
    vendor: ?[]const u8 = null,
    vendor_index: ?std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]const u8)) = null,
    registry_dirs: std.ArrayListUnmanaged([]const u8) = .empty,
    git_repos: std.StringHashMapUnmanaged(@import("packages.zig").GitRepo) = .empty,
    tmp: Allocator,
    io: std.Io,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    dirs: std.StringHashMapUnmanaged(CrateId) = .empty,
    manifests: std.StringHashMapUnmanaged(?manifest.Manifest) = .empty,
    fn configureTarget(cfg: *macro.CfgEnv, opts: LoadOptions) void {
        cfg.is_test = opts.include_tests;
        var parts = std.mem.splitScalar(u8, opts.target, '-');
        cfg.target_arch = parts.next().?;
        const wasm = std.mem.eql(u8, cfg.target_arch, "wasm32");
        cfg.target_pointer_width = if (wasm or std.mem.eql(u8, cfg.target_arch, "i686")) "32" else "64";
        cfg.target_vendor = parts.next() orelse "unknown";
        const os = parts.next() orelse if (wasm) "wasi" else "unknown";
        cfg.target_os = if (std.mem.eql(u8, os, "darwin")) "macos" else os;
        cfg.target_env = parts.next() orelse "";
        cfg.target_family = if (wasm) "wasm" else if (std.mem.eql(u8, os, "windows")) "windows" else "unix";
        if (wasm and std.mem.startsWith(u8, cfg.target_vendor, "wasip")) {
            cfg.target_env = cfg.target_vendor[4..];
            cfg.target_vendor = "unknown";
        }
    }

    // Stable key/value pairs for AST retention and dependency pack hashing.
    fn pairs(tmp: Allocator, table: anytype) ![]const []const u8 {
        const keys = try tmp.alloc([]const u8, table.count());
        var it = table.keyIterator();
        for (keys) |*key| key.* = it.next().?.*;
        std.mem.sort([]const u8, keys, {}, struct {
            fn less(_: void, a: []const u8, b: []const u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.less);
        const result = try tmp.alloc([]const u8, keys.len * 2);
        for (keys, 0..) |key, i| {
            result[i * 2] = key;
            result[i * 2 + 1] = table.get(key).?;
        }
        return result;
    }

    pub fn configureBuild(self: *CargoGraph, pkg: *Package, opts: LoadOptions, dependency: bool) !void {
        const cfg = &pkg.cfg;
        configureTarget(cfg, opts);
        const info = pkg.m.package;
        if (pkg.dir.len != 0 and info.name.len != 0) {
            const dir = if (std.fs.path.isAbsolute(pkg.dir)) pkg.dir else try std.Io.Dir.cwd().realPathFileAlloc(self.io, pkg.dir, self.tmp);
            cfg.package = try @import("../../front/package_env.zig").values(self.tmp, try std.fs.path.join(self.tmp, &.{ dir, "Cargo.toml" }), info);
        }
        if (dependency) {
            if (info.buildScriptCfgs(opts.target, opts.patch_policy)) |flags| {
                cfg.build_cfgs = flags;
                return;
            }
        }
        if (pkg.dir.len == 0 or info.name.len == 0) return;
        if (info.build) |explicit| if (explicit.len == 0) return;
        const path = if (info.build) |explicit| try std.fs.path.join(self.tmp, &.{ pkg.dir, explicit }) else (try implicitSource(self.tmp, self.io, pkg.dir, "build")) orelse return;
        const source = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
            error.FileNotFound => if (info.build == null) return else return opts.missing(path),
            else => return err,
        };
        const scripts = opts.build_scripts orelse return self.skipped_scripts.append(self.tmp, info.name);
        var vars: std.ArrayList(runner.Pair) = .empty;
        inline for (.{ "arch", "os", "env", "family", "vendor", "pointer_width", "endian", "abi" }) |field| {
            const key = try self.tmp.dupe(u8, "CARGO_CFG_TARGET_" ++ field);
            _ = std.ascii.upperString(key, key);
            try vars.append(self.tmp, .{ .key = key, .value = @field(cfg, "target_" ++ field) });
        }
        for (cfg.features) |feature| {
            const key = try std.fmt.allocPrint(self.tmp, "CARGO_FEATURE_{s}", .{feature});
            for (key) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
            try vars.append(self.tmp, .{ .key = key, .value = "1" });
        }
        const result = try scripts.cache.run(scripts.allocator, source, .{
            .package = cfg.package,
            .target = opts.target,
            .vars = vars.items,
            .files = scripts.files,
        });
        cfg.build_cfgs = result.env.cfgs.items;
        cfg.out_files = try pairs(self.tmp, &result.env.files);
        cfg.build_env = try pairs(self.tmp, &result.env.rustc_env);
    }

    pub fn prepareRoot(self: *CargoGraph, opts: LoadOptions) !void {
        if (self.packages.items.len != 0 and self.packages.items[0].dir.len != 0) {
            const start = self.root_dir orelse self.packages.items[0].dir;
            const origin = try discoverSources(self, start);
            // These are the selected roots. Dependencies appended during
            // resolution get their own defaults from incoming edges.
            for (self.packages.items) |*pkg| try pkg.configure(self.tmp, !opts.no_default_features, &.{});
            if (opts.resolve_cargo_lock) try readLock(self, origin);
            // Apply explicit requests after pruning implicit defaults.
            if (opts.all_features) {
                for (self.packages.items) |*pkg| try pkg.configureAll(self.tmp);
            }
            for (opts.features) |feature| {
                var found = false;
                for (self.packages.items) |*pkg| {
                    if (try pkg.request(self.tmp, feature)) found = true;
                }
                if (!found) return error.UnknownFeature;
            }
        }
    }

    pub fn resolve(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions, root_source: ?DiskSource) !void {
        try self.resolveEdges(ws, gpa, opts, root_source);
        try self.resolveFiles(ws, gpa, opts);
    }

    pub fn resolveEdges(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions, root_source: ?DiskSource) !void {
        const paths = opts.cargoPaths();
        if (root_source) |source| self.packages.items[0].source = source;
        var overrides: std.AutoHashMapUnmanaged(SymId, CrateId) = .empty;
        for (opts.deps) |dep| {
            const name = try normalizeCrateName(self.tmp, dep.name);
            const sym = try ws.interner.intern(gpa, name);
            if (overrides.contains(sym)) continue;
            const id: CrateId = @intCast(self.packages.items.len);
            try overrides.put(self.tmp, sym, id);
            try self.packages.append(self.tmp, .{ .dir = "", .m = .{}, .source = .{ .name = name, .path = dep.path } });
            try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = sym });
        }
        // The example and package library are separate crates. Only the example
        // has dev edges, and both use the package's selected features.
        if (opts.example_dir != null) {
            const root = self.packages.items[0];
            if (root.m.lib_path != null or try implicitSource(self.tmp, self.io, root.dir, "src/lib") != null) {
                const name = try normalizeCrateName(self.tmp, root.m.lib_name orelse root.m.package.name);
                const id: CrateId = @intCast(self.packages.items.len);
                var lib = Package{ .dir = root.dir, .m = root.m, .alias = name };
                try lib.configure(self.tmp, false, root.enabled.items);
                try self.packages.append(self.tmp, lib);
                try self.dirs.put(self.tmp, root.dir, id);
                try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = try ws.interner.intern(gpa, name) });
            }
        }
        // Feature requests can arrive through longer paths. Replay the affected
        // suffix until no previously visited package gains a feature.
        const explicit_edges = ws.crate_dep_edges.items.len;
        var restart: ?CrateId = 0;
        while (restart) |first| {
            restart = null;
            var i = first;
            ws.crate_dep_edges.shrinkRetainingCapacity(if (first == 0) explicit_edges else self.packages.items[first].edge_start);
            while (i < self.packages.items.len) : (i += 1) {
                // Only retain manifest slices across package appends.
                const groups = blk: {
                    const pkg = &self.packages.items[i];
                    configureTarget(&pkg.cfg, opts);
                    pkg.edge_start = if (i == 0) 0 else @intCast(ws.crate_dep_edges.items.len);
                    break :blk [_][]const manifest.Dependency{
                        pkg.m.dependencies.items,
                        if (i == 0 and (opts.include_tests or opts.example_dir != null)) pkg.m.dev_dependencies.items else &.{},
                    };
                };
                for (groups, 0..) |deps, group| {
                    const allow_missing_dev = group == 1 and opts.example_dir == null;
                    for (deps) |raw_dep| {
                        const pkg = &self.packages.items[i];
                        var dep = raw_dep;
                        if (dep.optional and !pkg.optionalEnabled(dep.name)) continue;
                        if (opts.resolve_cargo_lock) {
                            if (dep.target) |target| {
                                if (!std.mem.eql(u8, target, opts.target) and !try macro.evalCfg(self.tmp, &pkg.cfg, target)) continue;
                            }
                        }
                        const sym = try ws.interner.intern(gpa, try normalizeCrateName(self.tmp, dep.name));
                        if (i == 0 and overrides.contains(sym)) continue;
                        const id = overrides.get(sym) orelse blk: {
                            var locked: ?*const manifest.LockPackage = null;
                            var published = false;
                            const dir = try depDir(self, pkg, &dep, opts) orelse registry: {
                                const name = dep.package orelse dep.name;
                                if (self.patches.get(name)) |path| {
                                    const m = try read(self, path) orelse return opts.missingManifest(self.tmp, path);
                                    if (!std.mem.eql(u8, m.package.name, name)) return error.PatchPackageMismatch;
                                    break :registry try canonical(self, path);
                                }
                                if (self.lock == null) {
                                    published = true;
                                    break :registry try vendorDir(self, dep, null) orelse {
                                        if (opts.example_dir != null) return error.MissingRegistrySource;
                                        continue;
                                    };
                                }
                                const selected = try lockedDep(self, pkg, dep) orelse {
                                    if (allow_missing_dev) continue;
                                    return error.MissingLockedPackage;
                                };
                                const source = try manifest.Source.parse(selected.source);
                                published = source != null and source.? == .registry;
                                if (pkg.published and dep.path != null and !published) return error.InvalidLockedPackage;
                                if (try vendorDir(self, dep, selected)) |path| break :registry path;
                                // A checksum or a commit names the content, so its pack can be reused.
                                locked = selected;
                                if (source) |from| if (from == .git) {
                                    break :registry gitDir(self, paths, selected, opts.fetch_locked) catch |err| {
                                        if (allow_missing_dev and err == error.MissingGitCheckout) continue;
                                        return err;
                                    };
                                };
                                break :registry registryDir(self, paths, selected, opts.fetch_locked) catch |err| {
                                    if (allow_missing_dev and (err == error.MissingRegistrySource or err == error.FileNotFound)) continue;
                                    return err;
                                };
                            };
                            const entry = try self.dirs.getOrPut(self.tmp, dir);
                            if (!entry.found_existing) {
                                const m = try read(self, dir) orelse return opts.missingManifest(self.tmp, dir);
                                entry.value_ptr.* = @intCast(self.packages.items.len);
                                try self.packages.append(self.tmp, .{ .dir = dir, .m = m, .locked = locked, .published = published, .alias = dep.name });
                            }
                            const child = &self.packages.items[entry.value_ptr.*];
                            const before = child.enabled.items.len;
                            try child.configure(self.tmp, dep.default_features, dep.features.items);
                            try child.configureForwarded(self.tmp, dep.name, self.packages.items[i].enabled.items);
                            const child_id = entry.value_ptr.*;
                            if (child_id <= i and before != child.enabled.items.len)
                                restart = @min(restart orelse child_id, child_id);
                            break :blk child_id;
                        };
                        try ws.crate_dep_edges.append(gpa, .{ .from = i, .to = id, .alias = sym });
                    }
                }
            }
        }
    }

    pub fn resolveFiles(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions) !void {
        // Package indices reserve crate IDs even before any disk source is loaded.
        const loader = @import("../parallel_loader.zig");
        const first_unloaded = ws.crates.len;
        const specs = try self.tmp.alloc(loader.CrateLoadSpec, self.packages.items.len - first_unloaded);
        for (self.packages.items[first_unloaded..], specs, first_unloaded..) |*pkg, *spec, idx| {
            try self.configureBuild(pkg, opts, idx != 0);
            const source = pkg.source orelse blk: {
                const root = if (pkg.m.lib_path) |path|
                    try std.fs.path.join(self.tmp, &.{ pkg.dir, path })
                else
                    (try implicitSource(self.tmp, self.io, pkg.dir, "src/lib")) orelse return opts.missing(try std.fs.path.join(self.tmp, &.{ pkg.dir, "src/lib.rs" }));
                const name = pkg.m.lib_name orelse if (pkg.locked != null) pkg.m.package.name else pkg.alias;
                break :blk DiskSource{ .name = try normalizeCrateName(self.tmp, name), .path = root };
            };
            spec.* = .{ .crate_id = @intCast(idx), .name = source.name, .root_path = source.path, .edition = @import("packages.zig").sourceEdition(pkg.m), .cfg = pkg.cfg, .locked = pkg.locked };
        }
        if (self.skipped_scripts.items.len != 0) if (self.report) |report| try report(.{ .skipped_build_scripts = self.skipped_scripts.items });
        if (specs.len != 0) try loader.loadCratesParallel(gpa, self.io, ws, opts, specs);
        for (self.packages.items, 0..) |pkg, idx| {
            const i: CrateId = @intCast(idx);
            const end = if (idx + 1 < self.packages.items.len) self.packages.items[idx + 1].edge_start else ws.crate_dep_edges.items.len;
            ws.crates.items(.dep_start)[i] = pkg.edge_start;
            ws.crates.items(.dep_len)[i] = @intCast(end - pkg.edge_start);
        }
        try ws.crate_dag_order.ensureTotalCapacity(gpa, ws.crates.len);
        const counts = try self.tmp.alloc(usize, ws.crates.len);
        @memset(counts, 0);
        const dependents = try self.tmp.alloc(std.ArrayListUnmanaged(CrateId), ws.crates.len);
        @memset(dependents, .empty);
        for (ws.crate_dep_edges.items) |edge| {
            counts[edge.from] += 1;
            try dependents[edge.to].append(self.tmp, edge.from);
        }
        for (counts, 0..) |count, id| {
            if (count == 0) try ws.crate_dag_order.append(gpa, @intCast(id));
        }
        var n: usize = 0;
        while (n < ws.crate_dag_order.items.len) : (n += 1) {
            for (dependents[ws.crate_dag_order.items[n]].items) |id| {
                counts[id] -= 1;
                if (counts[id] == 0) try ws.crate_dag_order.append(gpa, id);
            }
        }
        if (n != ws.crates.len) return error.CrateDependencyCycle;
        const initial_len = ws.files.len;
        var first: usize = 0;
        while (first < ws.files.len) {
            const end = ws.files.len;
            try self.expandImports(ws, gpa, first, opts.jobs);
            first = end;
        }
        // Preserve IDs until the append-only import frontier is exhausted.
        // Batch inputs are sorted by path, so nested members can interleave too.
        if (ws.files.len != initial_len or !std.sort.isSorted(CrateId, ws.files.items(.crate_id), {}, std.sort.asc(CrateId)))
            try self.groupFiles(ws, gpa);
        // A later source patch can require another parse even when the
        // original AST had no macros. Preserve the resolved features once
        // per crate before the temporary manifest arena is released.
        if (ws.shards.len != 0) {
            const a = ws.shards[0].allocator();
            const saved = try self.tmp.alloc([]const []const u8, self.packages.items.len);
            for (self.packages.items, saved) |pkg, *slot| {
                const copy = try a.alloc([]const u8, pkg.cfg.features.len);
                for (copy, pkg.cfg.features) |*dest, name| dest.* = try a.dupe(u8, name);
                slot.* = copy;
            }
            for (ws.files.items(.ast), ws.files.items(.crate_id)) |*ast, id| ast.cfg_env.features = saved[id];
        }
    }

    pub fn groupFiles(self: *CargoGraph, ws: *Workspace, gpa: Allocator) !void {
        const next = try gpa.alloc(FileId, ws.crates.len);
        defer gpa.free(next);
        const remap = try gpa.alloc(FileId, ws.files.len);
        defer gpa.free(remap);
        var grouped: @TypeOf(ws.files) = .{};
        defer grouped.deinit(gpa);
        try grouped.resize(gpa, ws.files.len);
        var links: @TypeOf(ws.mod_files) = .empty;
        defer links.deinit(gpa);
        try links.ensureTotalCapacity(gpa, ws.mod_files.count());

        // All allocations succeeded. Scatter in discovery order, moving row
        // ownership without copying the underlying source, tokens or AST.
        const lengths = ws.crates.items(.file_len);
        @memset(lengths, 0);
        for (ws.files.items(.crate_id)) |owner| lengths[owner] += 1;
        var start: FileId = 0;
        for (ws.crates.items(.file_start), lengths, next) |*offset, len, *cursor| {
            offset.* = start;
            cursor.* = start;
            start += len;
        }
        for (ws.files.items(.crate_id), remap, 0..) |owner, *dest, old| {
            dest.* = next[owner];
            next[owner] += 1;
            grouped.set(dest.*, ws.files.get(old));
        }
        for (ws.crates.items(.root_file)) |*root| {
            if (root.* != NONE) root.* = remap[root.*];
        }
        for (self.batch_paths) |*id| {
            if (id.* != NONE) id.* = remap[id.*];
        }
        var it = ws.mod_files.iterator();
        while (it.next()) |entry| {
            const key = entry.key_ptr.*;
            const parent = remap[@as(FileId, @truncate(key >> 32))];
            links.putAssumeCapacity((@as(u64, parent) << 32) | (key & 0xffff_ffff), remap[entry.value_ptr.*]);
        }
        std.mem.swap(@TypeOf(ws.files), &ws.files, &grouped);
        std.mem.swap(@TypeOf(ws.mod_files), &ws.mod_files, &links);
    }

    fn expandImports(self: *CargoGraph, ws: *Workspace, gpa: Allocator, first: usize, jobs: u32) !void {
        if (ws.crate_dep_edges.items.len == 0) return;
        // Keep engine addresses stable as the temporary arena-backed maps grow.
        const Target = struct {
            source: std.ArrayListUnmanaged(u8) = .empty,
            engine: macro.MacroEngine,
        };
        var targets: std.AutoHashMapUnmanaged(CrateId, *Target) = .empty;
        defer {
            var cleanup = targets.valueIterator();
            while (cleanup.next()) |ptr| ptr.*.engine.deinit();
        }
        var imports: std.AutoHashMapUnmanaged(CrateId, std.ArrayListUnmanaged(macro.MacroImport)) = .empty;
        var files: std.ArrayListUnmanaged(usize) = .empty;
        for (ws.files.items(.crate_id)[first..], first..) |from, i| {
            const count = ws.crates.items(.dep_len)[from];
            if (count == 0) continue;
            const start = ws.crates.items(.dep_start)[from];
            const edges = ws.crate_dep_edges.items[start..][0..count];
            const lexed = &ws.files.items(.lexed)[i];
            const tags = lexed.tokens.items(.tag);
            const src = ws.files.items(.src)[i];
            var needed = false;
            var pos: usize = 3;
            while (std.mem.findScalarPos(u8, std.mem.sliceAsBytes(tags), pos, @backingInt(lexer.TokenTag.bang))) |j| {
                pos = j + 1;
                if (pos >= tags.len or tags[j - 2] != .colon_colon or
                    !tags[j - 3].isIdentLike() or !tags[j - 1].isIdentLike() or !macro.isOpenDelim(tags[j + 1])) continue;
                // Accept ::alias::name! but exclude suffixes of longer paths.
                if (j >= 5 and tags[j - 4] == .colon_colon) {
                    const prev = tags[j - 5];
                    if (prev.isIdentLike() or prev == .kw_crate or prev == .kw_self or prev == .kw_super or prev == .colon_colon) continue;
                }
                const alias = lexed.slice(src, j - 3);
                for (edges) |edge| {
                    if (!std.mem.eql(u8, ws.interner.get(edge.alias), alias)) continue;
                    const package_name = self.packages.items[edge.to].m.package.name;
                    if (macro.MacroImport.preserveCall(package_name, lexed.slice(src, j - 1))) continue;
                    needed = true;
                    const target = targets.get(edge.to) orelse blk: {
                        const fresh = try self.tmp.create(Target);
                        fresh.* = .{ .engine = macro.MacroEngine.init(gpa) };
                        try targets.put(self.tmp, edge.to, fresh);
                        break :blk fresh;
                    };
                    const entry = try imports.getOrPut(self.tmp, from);
                    if (!entry.found_existing) entry.value_ptr.* = .empty;
                    for (entry.value_ptr.items) |dep| {
                        if (dep.engine == &target.engine and std.mem.eql(u8, dep.alias, alias)) break;
                    } else try entry.value_ptr.append(self.tmp, .{
                        .alias = try self.tmp.dupe(u8, ws.interner.get(edge.alias)),
                        .package_name = package_name,
                        .engine = &target.engine,
                    });
                }
            }
            if (needed) try files.append(self.tmp, i);
        }
        if (files.items.len == 0) return;

        // Register all definitions before replacing any source files.
        for (ws.files.items(.crate_id), 0..) |id, i| {
            const target = targets.get(id) orelse continue;
            if (!ws.dep_packs.contains(id))
                try appendMacroExports(self.tmp, &target.source, ws.files.get(i), ws.include_tests);
        }
        var iter = targets.iterator();
        while (iter.next()) |entry| {
            const target = entry.value_ptr.*;
            const src = if (ws.dep_packs.getPtr(entry.key_ptr.*)) |pack|
                pack.macros
            else
                target.source.items;
            target.engine.edition = ws.crateEdition(entry.key_ptr.*);
            if (src.len != 0) _ = try target.engine.registerFromSource(src);
        }
        // Workers only read the frozen engines and source tables. Module
        // discovery can grow both file and symbol tables, so it follows join.
        const slots = try self.tmp.alloc(ParsedFileSlot, files.items.len);
        @memset(slots, .{});
        var tasks = ImportTasks{ .graph = self, .ws = ws, .imports = imports, .files = files.items, .slots = slots };
        const loader = @import("../parallel_loader.zig");
        if (files.items.len == 1) {
            try loader.ensureShards(gpa, ws, 1);
            slots[0].row = try tasks.expand(0, ws.shards[0].allocator());
        } else {
            const lease = try pool_api.acquirePool(self.io, jobs);
            defer lease.release();
            try loader.ensureShards(gpa, ws, lease.pool.threadCount());
            lease.pool.parallelFor(files.items.len, &tasks, ImportTasks.work);
        }
        for (files.items, slots) |i, slot| {
            if (slot.failure) |err| return err;
            const row = slot.row orelse continue;
            const cfg = self.packages.items[row.crate_id].cfg;
            try commitExpanded(ws, gpa, self.tmp, i, row);
            if (self.memory_root and row.crate_id == 0) continue;
            const source: ModuleSource = if (row.path.index() < self.batch_paths.len and self.batch_paths[row.path.index()] == i)
                .{ .batch = .{ .paths = self.batch_paths, .io = self.io, .jobs = jobs } }
            else
                .{ .disk = self.io };
            try source.discover(ws, gpa, self.tmp, @intCast(i), ws.crates.items(.root_file)[row.crate_id] == i, 0, cfg);
        }
    }
};

const ImportTasks = struct {
    graph: *const CargoGraph,
    ws: *Workspace,
    imports: std.AutoHashMapUnmanaged(CrateId, std.ArrayListUnmanaged(macro.MacroImport)),
    files: []const usize,
    slots: []ParsedFileSlot,

    fn work(self: *ImportTasks, job: usize, w: *pool_api.WorkerCtx) void {
        self.slots[job].row = self.expand(job, self.ws.shards[w.worker_id].allocator()) catch |err| {
            self.slots[job].failure = err;
            return;
        };
    }

    fn expand(self: *ImportTasks, job: usize, alloc: Allocator) !?SourceFileRow {
        const row = self.ws.files.get(self.files[job]);
        const deps = self.imports.get(row.crate_id).?.items;
        for (deps) |dep| {
            if (dep.engine.defs.items.len != 0) break;
        } else return null;
        const cfg = self.graph.packages.items[row.crate_id].cfg;
        const root = self.ws.crates.items(.root_file)[row.crate_id];
        const limit = try @import("expansion.zig").rootLimit(self.ws, alloc, root);
        var origins: @import("../../front/edition.zig").Origins = .{};
        const src = try macro.MacroEngine.expandLexed(alloc, row.src, &row.lexed.tokens, &cfg, .{ .max_depth = limit, .edition = self.ws.crateEdition(row.crate_id), .input_origins = row.origins, .origins = &origins, .imports = deps, .file_path = self.ws.interner.get(row.path) }) orelse return null;
        var next = try parseExpanded(alloc, row, src, cfg, self.ws.compute_content_hashes);
        next.origins = origins;
        return next;
    }
};
