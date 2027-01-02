//! A build script reads another part of its workspace in one of two ways. `build-reads = ["docs"]` under
//! `[package.metadata.blaze]` names files and directories (`package/build_reads.zig`). A build dependency such as
//! `b = { path = "../b" }` builds b for the host and grants reads of its whole directory. Workspace membership alone
//! grants nothing.
//!
//! Compiled build scripts on disk, one directory per module id:
//!   HOME/ready-<scheme>           what a reader uses: the tools, how many scripts have outputs,
//!                                 our compiler, and for how many roots
//!   HOME/macros-<digest>          a library that runs macros. No script sees it
//!   HOME/worker-<digest>          a worker that confines macros
//!   HOME/bridge-<exchange>        which library and which worker a checkout with this `Exchange` uses. A checkout that
//!                                 changes it brings its own two. A populated corpus keeps its outputs then, and an
//!                                 ordinary store is installed again if the worker is another
//!   HOME/tools-<tools>/worker     named by the content of all that a script can see
//!   HOME/tools-<tools>/bin/       what a script can start: `rustc`, `pkg-config`, `cc`, `ar` and their other names,
//!                                 and the library that each script loads, parents.c
//!   HOME/tools-<tools>/toolchain  the pinned Zig that answers for them, and its digest
//!   HOME/probes/                  see probes.zig
//!   HOME/<module id>/native-<compiler>
//!   HOME/<module id>/native-<compiler>.same
//!                                 instead of a program: the compiler of ours that made these bytes first
//!   HOME/<module id>/out-<modules.run>/
//!   HOME/records/<transcript key>
//! A reader never compiles or runs anything. Only the holder of HOME/lock writes.
//! Checkouts share HOME. `ready` changes only once the outputs it names exist, and
//! a checkout that makes other keys has another scheme, so neither takes the
//! outputs away from the other.
const std = @import("std");
const host = @import("mod.zig");
const cache = @import("cache.zig");
const Known = @import("known.zig").Known;
const macros = @import("macros.zig");
const bridge = @import("bridge.zig");
const Unit = @import("../package/units.zig").Unit;
const Env = @import("../package/model.zig").Env;
const package_env = @import("../package/environment.zig");
const environment = @import("environment.zig");
const Runtime = environment.Runtime;
const assert = std.debug.assert;
const fs = std.fs;
pub const Goal = enum { build, speed, size };
pub const Profile = @import("../package/cfg.zig").Profile;

/// Maximum concurrent compiler/tool jobs advertised via `NUM_JOBS` to confined `+tools` build scripts.
pub const max_script_jobs: u32 = 8;

comptime {
    assert(max_script_jobs > 0);
    assert(max_script_jobs == host.tool_broker.Broker.max_concurrent_limit);
}

/// Chooses bounded script concurrency from an explicit override, `BLAZE_JOBS`, or host CPU count.
pub fn scriptJobs(requested: ?u32) !u32 {
    const raw: u32 = requested orelse
        try @import("../../fast/work_pool.zig").requestedJobs() orelse
        std.math.cast(u32, std.Thread.getCpuCount() catch 1) orelse max_script_jobs;
    if (raw == 0) return error.MissingJobCapacity;
    const bounded = @min(raw, max_script_jobs);
    assert(bounded >= 1);
    assert(bounded <= max_script_jobs);
    return bounded;
}

/// Target build configuration that a non-host build script observes in its runtime environment.
/// - `.build`: `OPT_LEVEL=0`, `PROFILE=debug`, `DEBUG=true`, `effective_cfg = null` (preserves corpus/replay keys).
/// - `.speed`: `OPT_LEVEL=3`, `PROFILE=release`, `DEBUG=false`, `effective_cfg` from target consumer cfgs.
/// - `.size`: `OPT_LEVEL=z`, `PROFILE=release`, `DEBUG=false`, `effective_cfg` from target consumer cfgs.
/// Optimized tests (`blaze test --opt speed|size`) pass `.profile = .dev` so Rust tests keep debug assertions while
/// compiled C/native build-script artifacts still optimize with `PROFILE=release` / `DEBUG=false`.
/// Host-only scripts (proc-macro / build-dependency closures) always stay on `.build`.
pub const Build = struct {
    goal: Goal = .build,
    profile: Profile = .dev,
    /// Selected target-reachable units from `targetReachable`, computed once per plan.
    target_units: ?[]const bool = null,
    /// Optional explicit `NUM_JOBS` override for build scripts (bounded to `1..max_script_jobs`).
    /// Never enters `modules.run`, so cache keys and output directories remain identical across machines.
    jobs: ?u32 = null,
};

/// Units reachable from target roots through normal (non-proc-macro) dependency edges.
/// When `needed` is non-null, only selected target units (`needed[i] and !units[i].host`) seed the traversal.
pub fn targetReachable(a: A, units: []const Unit, needed: ?[]const bool) ![]const bool {
    if (needed) |selected| assert(selected.len == units.len);
    const reached = try a.alloc(bool, units.len);
    @memset(reached, false);
    var i = units.len;
    while (i != 0) {
        i -= 1;
        if ((needed == null or needed.?[i]) and !units[i].host) reached[i] = true;
        if (!reached[i]) continue;
        for (units[i].dependencies) |dep| {
            if (dep.unit >= i) return error.InvalidBuildOrder;
            if (units[dep.unit].target.kind == .proc_macro) continue;
            reached[dep.unit] = true;
        }
    }
    return reached;
}

/// Per-unit rerun watch scope digests for target build scripts under a non-default `build.goal`.
/// Includes `build.goal`, `build.profile`, the exact effective cfgs of each script's target consumer (including
/// package-level `[profile.dev]` check overrides), and the scopes of any `links` metadata dependencies so narrow
/// `rerun-if-changed` watches stay isolated across goals, overrides, and transitive metadata changes.
/// Host-only scripts and default `.build` runs receive `null` and keep legacy unscoped watch seeds.
pub fn targetScriptScopes(a: A, units: []const Unit, target_units: []const bool, build: Build) ![]const ?Digest {
    assert(units.len == target_units.len);
    const scopes = try a.alloc(?Digest, units.len);
    @memset(scopes, null);
    if (build.goal == .build) return scopes;
    const consumers = try a.alloc(?usize, units.len);
    @memset(consumers, null);
    for (units, target_units, 0..) |u, is_target, consumer_idx| {
        if (!is_target) continue;
        const script = u.build_script orelse continue;
        if (consumers[script] == null) consumers[script] = consumer_idx;
    }
    for (units, consumers, 0..) |unit, maybe_consumer, script| {
        if (unit.target.kind != .build) continue;
        var has_dep_scope = false;
        for (unit.metadata_sources) |src| {
            if (src.script >= script) return error.InvalidBuildOrder;
            if (scopes[src.script] != null) has_dep_scope = true;
        }
        if (maybe_consumer == null and !has_dep_scope) continue;
        var h = crypto.hash.Blake3.init(.{});
        if (maybe_consumer) |consumer_idx| {
            const target = targetOf(unit.run_env);
            const cfg_entries = try effectiveCfgOf(a, units, .{ .consumer = consumer_idx }, target, build.profile);
            cache.add(&h, @tagName(build.goal));
            cache.add(&h, @tagName(build.profile));
            for (cfg_entries) |entry| {
                cache.add(&h, entry.name);
                cache.add(&h, entry.value);
            }
        } else {
            cache.add(&h, "host-only");
        }
        for (unit.metadata_sources) |src| {
            cache.add(&h, src.links);
            cache.add(&h, if (scopes[src.script]) |*dep| dep else "");
        }
        scopes[script] = cache.finish(&h);
    }
    return scopes;
}

fn targetOf(run_env: []const Env) ?S {
    for (run_env) |v| if (mem.eql(u8, v.name, "TARGET")) return v.value;
    return null;
}

fn effectiveCfgOf(
    a: A,
    units: []const Unit,
    target_consumer: TargetScript,
    target: ?S,
    profile: Profile,
) ![]const Env {
    return switch (target_consumer) {
        .host_only => unreachable,
        .consumer => |consumer_idx| if (units[consumer_idx].cfgs.len != 0)
            try package_env.effectiveCfgFromFlags(a, units[consumer_idx].cfgs)
        else if (target) |triple|
            try package_env.effectiveCfg(a, triple, .target, profile)
        else
            return error.MissingEffectiveCfg,
        .standalone => if (target) |triple|
            try package_env.effectiveCfg(a, triple, .target, profile)
        else
            return error.MissingEffectiveCfg,
    };
}

const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const crypto = std.crypto;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

/// What a checkout says to the library and to the worker that run macros. Each of the two files holds its text. The
/// tools of a store with outputs stay as they were, so the worker among them can be one that reads something else.
const Exchange = struct { library: S = bridge.text, worker: S = @import("bounds.zig").protocol };

const worker_name = "worker";
const bin_folder = "bin";
const Digest = [32]u8;
const Dir = std.Io.Dir;
const join = std.fs.path.join;

fn hex(a: A, digest: Digest) !S {
    return a.dupe(u8, &fmt.bytesToHex(digest, .lower));
}

fn exists(io: Io, path: S) !bool {
    Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

pub fn usablePath(io: Io, path: S, kind: Io.File.Kind, mode: enum { read, execute }) !bool {
    const cwd = Dir.cwd();
    const info = cwd.statFile(io, path, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound, error.NotDir, error.PermissionDenied, error.AccessDenied, error.SymLinkLoop => return false,
        else => return err,
    };
    if (info.kind != kind) return false;
    if (@import("builtin").os.tag != .windows) {
        cwd.access(io, path, .{ .read = true, .execute = mode == .execute }) catch |err| switch (err) {
            error.FileNotFound, error.PermissionDenied, error.AccessDenied, error.SymLinkLoop => return false,
            else => return err,
        };
    }
    return true;
}

/// The file of a program that the compiler with this digest made. The digest is in the names of its output directories
/// too, so two compilers never share an answer.
fn fileBy(a: A, by: Digest) !S {
    return mem.concat(a, u8, &.{ "native-", (try hex(a, by))[0..16] });
}

/// Why `script` has no output, or a macro crate no program.
pub const Refusal = struct { id: S, script: S, err: S, detail: S };

pub const Store = struct {
    io: Io,
    home: S,
    tools: S,
    /// The copies in HOME of what runs macros. Null until a checkout with this `Exchange` brought its own.
    macro_files: ?MacroFiles = null,
    /// How many scripts have outputs.
    count: usize = 0,
    /// How many roots, in download order, that run looked at.
    roots: usize = 0,
    /// Set when readers may use scripts that our own back end compiled.
    native: ?Digest = null,
    /// The `native` of the last finished run, for a run that makes programs.
    earlier: ?Digest = null,
    /// What an earlier run of the command read.
    known: ?*Known = null,
    /// True when opened via fallback to a legacy v1 ready file; keeps v1 run keys and output directories for replay
    /// while live `Builder` runs use v2 keys and separate output directories so legacy stores stay intact.
    legacy: bool = false,

    pub const MacroFiles = struct { library: S, worker: S };

    /// Null when no run of this scheme finished yet.
    pub fn open(a: A, io: Io, home: S) !?Store {
        return openWith(a, io, home, .{});
    }

    fn openWith(a: A, io: Io, home: S, exchange: Exchange) !?Store {
        const records = @import("records.zig");
        var is_legacy = false;
        const raw = Dir.cwd().readFileAlloc(
            io,
            try join(a, &.{ home, try readyWith(a, records.version) }),
            a,
            .limited(8192),
        ) catch |err| switch (err) {
            // Fall back to a legacy v1 ready file so existing replay stores remain readable while v2 commits stay
            // isolated from older checkouts sharing `home`.
            error.FileNotFound => blk: {
                is_legacy = true;
                break :blk Dir.cwd().readFileAlloc(
                    io,
                    try join(a, &.{ home, try readyWith(a, records.legacy_version) }),
                    a,
                    .limited(8192),
                ) catch |legacy_err| switch (legacy_err) {
                    error.FileNotFound => return null,
                    else => return legacy_err,
                };
            },
            else => return err,
        };
        var lines = mem.splitScalar(u8, raw, '\n');
        var part: [2]S = undefined;
        for (&part) |*line| line.* = lines.next() orelse return error.CorruptHostStore;
        if (part[0].len != 64) return error.CorruptHostStore;
        var store = Store{
            .io = io,
            .home = try Dir.cwd().realPathFileAlloc(io, home, a),
            .tools = part[0],
            .legacy = is_legacy,
        };
        store.count = fmt.parseUnsigned(usize, part[1], 10) catch return error.CorruptHostStore;
        const native = lines.next() orelse "";
        if (native.len != 0) {
            var digest: Digest = undefined;
            if (native.len != 64) return error.CorruptHostStore;
            _ = fmt.hexToBytes(&digest, native) catch return error.CorruptHostStore;
            store.native = digest;
        }
        const roots = lines.next() orelse "";
        if (roots.len != 0) store.roots = fmt.parseUnsigned(usize, roots, 10) catch return error.CorruptHostStore;
        const names = Dir.cwd().readFileAlloc(
            io,
            try join(a, &.{ store.home, try bridgeFile(a, exchange) }),
            a,
            .limited(128),
        ) catch |err| switch (err) {
            error.FileNotFound => return store,
            else => return err,
        };
        const library, const worker = mem.cutScalar(u8, names, '\n') orelse return error.CorruptHostStore;
        const files: MacroFiles = .{
            .library = try join(a, &.{ store.home, library }),
            .worker = try join(a, &.{ store.home, worker }),
        };
        if (try usablePath(io, files.library, .file, .read) and try usablePath(io, files.worker, .file, .execute)) {
            store.macro_files = files;
        }
        return store;
    }

    /// Lets readers use this store from now on. The caller holds HOME/lock.
    pub fn commit(self: Store, a: A) !void {
        try replace(self.io, try join(a, &.{ self.home, try ready(a) }), try self.readyText(a));
    }

    /// What `open` reads.
    pub fn readyText(self: Store, a: A) !S {
        return fmt.allocPrint(a, "{s}\n{d}\n{s}\n{d}\n", .{
            self.tools,
            self.count,
            if (self.native) |digest| try hex(a, digest) else "",
            self.roots,
        });
    }

    /// What decides, with an id, which program and output are read. The two counts of `readyText` only say how far a
    /// run got.
    pub fn makers(self: Store, a: A) !S {
        return mem.concat(a, u8, &.{
            self.tools,
            "\n",
            if (self.native) |digest| try hex(a, digest) else "",
            if (self.legacy) "" else "\n" ++ @import("records.zig").version,
        });
    }

    pub fn tool(self: Store, a: A, name: S) !S {
        return join(a, &.{ self.home, try mem.concat(a, u8, &.{ "tools-", self.tools }), name });
    }

    /// What runs macros. Scripts have the worker among the tools, which are in their keys.
    pub fn macroFiles(self: Store) error{MissingMacroFiles}!MacroFiles {
        return self.macro_files orelse error.MissingMacroFiles;
    }

    /// Takes the library and the worker that were installed beside this program.
    pub fn supply(self: *Store, a: A) !void {
        const bin = try std.process.executableDirPathAlloc(self.io, a);
        const from: MacroFiles = .{
            .library = try join(a, &.{ bin, macro_library }),
            .worker = try join(a, &.{ bin, shipped_worker }),
        };
        try self.bring(a, from);
    }

    /// Lets checkouts with this `Exchange` run macros with these files.
    pub fn bring(self: *Store, a: A, from: MacroFiles) !void {
        return self.bringWith(a, from, .{});
    }

    fn bringWith(self: *Store, a: A, from: MacroFiles, exchange: Exchange) !void {
        if (!try usablePath(self.io, from.library, .file, .read)) return error.MissingMacroLibrary;
        if (!try usablePath(self.io, from.worker, .file, .execute)) return error.MissingMacroWorker;
        // One that an earlier build left there could answer with a tag that this compiler does not know, or read
        // something else.
        const files: MacroFiles = .{
            .library = try self.keep(a, from.library, "macros-", exchange.library) orelse
                return error.MacroLibraryOfAnotherBridge,
            .worker = try self.keep(a, from.worker, "worker-", exchange.worker) orelse
                return error.MacroWorkerOfAnotherBlaze,
        };
        try replace(
            self.io,
            try join(a, &.{ self.home, try bridgeFile(a, exchange) }),
            try mem.concat(a, u8, &.{ fs.path.basename(files.library), "\n", fs.path.basename(files.worker) }),
        );
        self.macro_files = files;
    }

    /// A copy of `file` in HOME. Null when the file does not hold `text`.
    fn keep(self: Store, a: A, file: S, prefix: S, text: S) !?S {
        const bytes = try Dir.cwd().readFileAlloc(self.io, file, a, .limited(256 << 20));
        if (mem.find(u8, bytes, text) == null) return null;
        var digest: Digest = undefined;
        crypto.hash.Blake3.hash(bytes, &digest, .{});
        const name = try mem.concat(a, u8, &.{ prefix, (try hex(a, digest))[0..16] });
        const to = try join(a, &.{ self.home, name });
        try installFile(self.io, file, to);
        return to;
    }

    /// Null for tools that were installed before scripts had a C compiler.
    pub fn toolchain(self: Store, a: A) !?host.tool_broker.Tools {
        const raw = Dir.cwd().readFileAlloc(
            self.io,
            try self.tool(a, "toolchain"),
            a,
            .limited(8192),
        ) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = mem.splitScalar(u8, raw, '\n');
        var tools = host.tool_broker.Tools{
            .zig = lines.first(),
            .shims = try self.tool(a, bin_folder),
            .digest = undefined,
        };
        const digest = lines.next() orelse return error.CorruptHostStore;
        if (digest.len != 64) return error.CorruptHostStore;
        _ = fmt.hexToBytes(&tools.digest, digest) catch return error.CorruptHostStore;
        return tools;
    }

    /// The directory of all that belongs to `id`.
    pub fn of(self: Store, a: A, id: Digest) !S {
        return join(a, &.{ self.home, try hex(a, id) });
    }

    pub fn program(self: Store, a: A, id: Digest, by: Digest) !S {
        return join(a, &.{ try self.of(a, id), try fileBy(a, by) });
    }

    /// Which of our compilers made the program for `id` that is used.
    pub fn compiled(self: Store, a: A, id: Digest) !?Digest {
        return self.ours(a, id, self.native orelse return null);
    }

    /// What `native` made for `id`, under the name of the compiler of ours that made the same bytes first. A script
    /// that did not change keeps its output directory, whose path is in its output.
    pub fn ours(self: Store, a: A, id: Digest, native: Digest) !?Digest {
        const file = try self.program(a, id, native);
        const text = Dir.cwd().readFileAlloc(self.io, try same(a, file), a, .limited(65)) catch |err| switch (err) {
            error.FileNotFound => return if (try exists(self.io, file)) native else null,
            else => return err,
        };
        var first: Digest = undefined;
        if (text.len != 64) return error.CorruptHostStore;
        _ = fmt.hexToBytes(&first, text) catch return error.CorruptHostStore;
        return first;
    }

    fn same(a: A, file: S) !S {
        return mem.concat(a, u8, &.{ file, ".same" });
    }

    /// What the macros gave to the script that asked as `asks`. Null when nothing compiled it yet.
    pub fn answers(self: Store, a: A, asks: Digest) !?Digest {
        const text = Dir.cwd().readFileAlloc(
            self.io,
            try join(a, &.{ self.home, try hex(a, asks), "answers" }),
            a,
            .limited(65),
        ) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var out: Digest = undefined;
        if (text.len != 64) return error.CorruptHostStore;
        _ = fmt.hexToBytes(&out, text) catch return error.CorruptHostStore;
        return out;
    }

    pub fn answered(self: Store, a: A, asks: Digest, given: Digest) !void {
        const dir = try join(a, &.{ self.home, try hex(a, asks) });
        try Dir.cwd().createDirPath(self.io, dir);
        try replace(self.io, try join(a, &.{ dir, "answers" }), try hex(a, given));
    }

    /// Why `id` has nothing to read, if a run with these tools and this compiler tried.
    pub fn refusal(self: Store, a: A, id: Digest) !?Refusal {
        const text = Dir.cwd().readFileAlloc(
            self.io,
            try self.refusalFile(a, id),
            a,
            .limited(1 << 20),
        ) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        return std.json.parseFromSliceLeaky(Refusal, a, text, .{}) catch error.CorruptHostStore;
    }

    /// It counts until there is something to read for `id`, so nothing has to take it back.
    pub fn refuse(self: Store, a: A, id: Digest, why: Refusal) !void {
        try Dir.cwd().createDirPath(self.io, try self.of(a, id));
        try replace(self.io, try self.refusalFile(a, id), try std.json.Stringify.valueAlloc(a, why, .{}));
    }

    fn refusalFile(self: Store, a: A, id: Digest) !S {
        var h = crypto.hash.Blake3.init(.{});
        cache.add(&h, try self.makers(a));
        return join(
            a,
            &.{ try self.of(a, id), try mem.concat(a, u8, &.{ "refused-", (try hex(a, cache.finish(&h)))[0..16] }) },
        );
    }

    /// The program that runs the macros of the crate with this identity.
    pub fn macrosOf(self: Store, a: A, crate: Digest) !?S {
        const id = macroProgram(crate);
        return try self.program(a, id, try self.ours(a, id, self.native orelse return null) orelse return null);
    }

    /// Names the two files that run a macro. The shim is not one of them.
    pub fn expanding(self: Store, a: A) !S {
        var h = crypto.hash.Blake3.init(.{});
        const files = try self.macroFiles();
        for ([_]S{ files.worker, files.library }) |path| {
            cache.add(&h, &try Known.file(self.known, self.io, Dir.cwd(), path));
        }
        return hex(a, cache.finish(&h));
    }

    /// Opens a cache over the records. Closing `store` is the caller's.
    pub fn cached(self: Store, a: A, replay: bool) !cache.Cache {
        var h = crypto.hash.Blake3.init(.{});
        cache.add(&h, macros.answers);
        cache.add(&h, macros.version);
        cache.add(&h, macros.program);
        return .{
            .arena = a,
            .macros = try hex(a, cache.finish(&h)),
            .runner = .{ .io = self.io, .worker = try self.tool(a, worker_name) },
            .store = try Dir.cwd().openDir(self.io, try join(a, &.{ self.home, "records" }), .{}),
            .replay = replay,
            .immutable = replay,
            .known = self.known,
        };
    }

    /// Null when nothing compiled the script yet.
    pub fn image(
        self: Store,
        a: A,
        units: []const Unit,
        index: usize,
        id: Digest,
        outputs: []const ?host.Output,
        build: Build,
    ) !?cache.Image {
        return try self.imageBy(a, units, index, id, outputs, try self.compiled(a, id) orelse return null, build);
    }

    /// The image of one compiler's program, for example to compare two of them.
    pub fn imageBy(
        self: Store,
        a: A,
        units: []const Unit,
        index: usize,
        id: Digest,
        outputs: []const ?host.Output,
        by: Digest,
        build: Build,
    ) !cache.Image {
        assert(index < units.len);
        const unit = units[index];
        var tools = try self.toolchain(a) orelse return error.CorruptHostStore;
        var target: ?S = null;
        for (unit.run_env) |v| {
            if (mem.eql(u8, v.name, "TARGET")) {
                target = v.value;
                tools.libraries = host.libraries.of(v.value);
                tools.machine = host.libraries.here(v.value);
            }
        }
        var reads: std.ArrayList(S) = .empty;
        var exec_reads: std.ArrayList(S) = .empty;
        try reads.appendSlice(a, host.modules.reads(unit));
        for (try closure(a, units, index, true), 0..) |used, i| {
            if (!used or i == index or mem.eql(u8, units[i].package.dir, unit.package.dir)) continue;
            const dir = units[i].package.dir;
            for (reads.items) |old| {
                if (mem.eql(u8, old, dir)) break;
            } else try reads.append(a, dir);
        }
        // Only packages linked by the script at runtime (never through proc-macro edges) get executable read grants.
        for (try closure(a, units, index, false), 0..) |used, i| {
            if (!used or i == index or mem.eql(u8, units[i].package.dir, unit.package.dir)) continue;
            const dir = units[i].package.dir;
            for (exec_reads.items) |old| {
                if (mem.eql(u8, old, dir)) break;
            } else try exec_reads.append(a, dir);
        }
        const target_consumer = if (build.goal == .build)
            TargetScript.host_only
        else
            try classifyScript(a, units, index, build.target_units);
        const effective_goal: Goal = if (target_consumer == .host_only) .build else build.goal;
        const effective_cfg: ?[]const Env = if (target_consumer == .host_only)
            null
        else
            try effectiveCfgOf(a, units, target_consumer, target, build.profile);
        var runtime: Runtime = .{
            .path = tools.shims,
            .out_dir = self.home,
            .cargo = try self.tool(a, "cargo"),
            .rustc_probe = try join(a, &.{ tools.shims, "rustc" }),
            .rustdoc = try self.tool(a, "rustdoc"),
            .jobs = 1,
            .debug_info = effective_goal == .build,
            .opt_level = switch (effective_goal) {
                .build => .@"0",
                .speed => .@"3",
                .size => .z,
            },
            .profile = if (effective_goal == .build) .debug else .release,
            .rustflags = &.{},
            .effective_cfg = effective_cfg,
        };
        const metadata = try a.alloc(?[]const Env, index);
        @memset(metadata, null);
        const before = try a.alloc(host.modules.Before, unit.metadata_sources.len);
        // Metadata often names files of the package, such as headers. It comes from direct dependencies alone.
        var published: std.ArrayList(cache.Published) = .empty;
        for (before, unit.metadata_sources) |*one, src| {
            const output = outputs[src.script] orelse return error.MissingScriptOutput;
            metadata[src.script] = try output.metadata(a);
            // Two of the same content can lie apart, and this script may read both.
            var h = crypto.hash.Blake3.init(.{});
            cache.add(&h, &output.digest);
            cache.add(&h, output.out_dir);
            const package = units[src.script].package;
            one.* = .{ .given = cache.finish(&h), .package = host.modules.published(package) };
            const checksum = package.checksum orelse continue;
            for (reads.items) |dir| {
                if (mem.eql(u8, dir, package.dir)) break;
            } else for (published.items) |old| {
                if (mem.eql(u8, old.dir, package.dir)) break;
            } else try published.append(a, .{ .dir = package.dir, .checksum = checksum });
        }
        var h = crypto.hash.Blake3.init(.{});
        for ([_]S{ &id, self.tools, &by }) |part| cache.add(&h, part);
        // Isolate v2 output directories and transcript keys from legacy v1 stores even when tool identities match.
        if (!self.legacy) cache.add(&h, @import("records.zig").version);
        // Its own directory is the one thing that it is told and that follows from the rest.
        // Like `Limits`, `NUM_JOBS` is a concurrency budget rather than a semantic build input; keep the canonical
        // value (`1`) in `run` so cache keys and output directories stay identical across machines and core counts.
        const run = host.modules.run(cache.finish(&h), try environment.ofScript(a, unit, runtime, metadata), before);
        runtime.out_dir = try join(
            a,
            &.{ self.home, try hex(a, id), try mem.concat(a, u8, &.{ "out-", (try hex(a, run))[0..16] }) },
        );
        runtime.jobs = try scriptJobs(build.jobs);
        return .{
            .module_id = id,
            .run = run,
            .library = try self.program(a, id, by),
            .reads = reads.items,
            .exec_reads = exec_reads.items,
            .published = published.items,
            .source = unit.package.dir,
            .program = .{ .script = tools },
            // The sandbox lets the script start the shims in PATH, programs below OUT_DIR, and programs in build
            // dependencies.
            .runtime = runtime,
        };
    }
};

const TargetScript = union(enum) {
    host_only,
    consumer: usize,
    standalone,
};

/// Classifies `units[index]` as feeding a target consumer, standalone (no consumers in `units`), or host-only.
fn classifyScript(a: A, units: []const Unit, index: usize, precomputed: ?[]const bool) !TargetScript {
    assert(index < units.len);
    assert(units[index].target.kind == .build);
    if (precomputed) |reached| {
        assert(reached.len == units.len);
        var has_consumer = false;
        for (units, reached, 0..) |u, is_target, i| {
            if (u.build_script != index) continue;
            has_consumer = true;
            if (is_target) return .{ .consumer = i };
        }
        return if (has_consumer) .host_only else .standalone;
    }
    var has_consumer = false;
    for (units, 0..) |u, i| {
        if (u.build_script != index) continue;
        has_consumer = true;
        if (!u.host) return .{ .consumer = i };
    }
    if (!has_consumer) return .standalone;
    const reached = try targetReachable(a, units, null);
    for (units, reached, 0..) |u, is_target, i| {
        if (is_target and u.build_script == index) return .{ .consumer = i };
    }
    return .host_only;
}

/// The script and every library it links, by unit number. Its macro crates ran
/// before it compiles, so it does not link them. With `transitive_macros == false`, proc-macro edges are skipped
/// everywhere so libraries used only by a transitive proc macro are excluded too.
fn closure(a: A, units: []const Unit, index: usize, transitive_macros: bool) ![]const bool {
    const used = try a.alloc(bool, index + 1);
    @memset(used, false);
    used[index] = true;
    var i = index + 1;
    while (i != 0) {
        i -= 1;
        if (used[i]) {
            for (units[i].dependencies) |dep| {
                if (dep.unit >= i) return error.InvalidBuildOrder;
                if (units[dep.unit].target.kind == .proc_macro and
                    (!transitive_macros or units[i].target.kind == .build))
                {
                    continue;
                }
                used[dep.unit] = true;
            }
        }
    }
    return used;
}

fn bridgeFile(a: A, exchange: Exchange) !S {
    var h = crypto.hash.Blake3.init(.{});
    for ([_]S{ exchange.library, exchange.worker }) |text| cache.add(&h, text);
    return mem.concat(a, u8, &.{ "bridge-", (try hex(a, cache.finish(&h)))[0..16] });
}

/// Two checkouts that make the same keys for the same input have the same file.
/// It is named by the key and the environment of a made-up script, so a change
/// to the target's cfg, to an identity or to a variable shows without a version
/// that someone has to raise.
fn ready(a: A) !S {
    return readyWith(a, @import("records.zig").version);
}

fn readyWith(a: A, records_version: S) !S {
    const m = @import("../package/model.zig");
    const targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "lib", .path = "lib.rs" },
    };
    const nodes = [_]m.Node{.{
        .pkg = .{ .name = "a", .version = "1.0.0", .dir = "a", .links = "a", .targets = &targets },
        .root = true,
        .host = false,
        .features = &.{"b"},
        .edges = &.{},
    }};
    var h = crypto.hash.Blake3.init(.{});
    for ([_]S{ cache.version, records_version, &macroProgram(@splat(0)) }) |part| cache.add(&h, part);
    const absolute = if (@import("builtin").os.tag == .windows) "C:\\a" else "/a";
    for (try @import("../package/units.zig").emit(a, &nodes, .own)) |unit| {
        if (unit.target.kind != .build) continue;
        cache.add(&h, &try host.modules.module(unit, .{ .sources = @splat(0) }, &.{}));
        const env = try environment.ofScript(
            a,
            unit,
            .{
                .out_dir = absolute,
                .cargo = absolute,
                .rustc_probe = absolute,
                .rustdoc = absolute,
                .jobs = 1,
                .debug_info = true,
                .opt_level = .@"0",
                .profile = .debug,
                .rustflags = &.{},
            },
            &.{},
        );
        for (env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
    }
    return mem.concat(a, u8, &.{ "ready-", (try hex(a, cache.finish(&h)))[0..16] });
}

/// The id of the program that runs the macros of one crate.
pub fn macroProgram(id: Digest) Digest {
    var h = crypto.hash.Blake3.init(.{});
    cache.add(&h, macros.version);
    cache.add(&h, macros.program);
    cache.add(&h, &id);
    return cache.finish(&h);
}

/// What confines a script and answers it. `zig` is the directory of the pinned toolchain.
pub const Parts = struct {
    worker: S,
    library: S,
    shim: S,
    parents: S,
    zig: S,

    /// Those that were installed with this program, whether they are there or not.
    /// `home` is the person's, which has the C compiler.
    pub fn beside(a: A, io: Io, home: S) !Parts {
        const bin = try std.process.executableDirPathAlloc(io, a);
        return .{
            .worker = try join(a, &.{ bin, shipped_worker }),
            .library = try join(a, &.{ bin, macro_library }),
            .shim = try join(a, &.{ bin, "blaze-host-tool" }),
            .parents = try join(a, &.{ bin, parents_name }),
            .zig = try compiler(a, home),
        };
    }

    /// The directory of the C compiler that scripts get.
    pub fn compiler(a: A, home: S) !S {
        return join(a, &.{ home, ".blaze", "zig", @import("../../store/pins.zig").zig_version });
    }

    /// Use this checkout's worker because the stored one can be older. Null if the store lacks the toolchain or
    /// the macro files for this checkout.
    pub fn installed(a: A, store: Store) !?Parts {
        const chain = try store.toolchain(a) orelse return null;
        const files = store.macro_files orelse return null;
        return .{
            .worker = files.worker,
            .library = files.library,
            .shim = try join(a, &.{ chain.shims, "rustc" }),
            .parents = try join(a, &.{ chain.shims, parents_name }),
            .zig = chain.zig,
        };
    }

    /// Null when a tool is unusable. Zig can still be fetched.
    pub fn whole(self: Parts, io: Io) !?Parts {
        for ([_]S{ self.worker, self.shim }) |file| {
            if (!try usablePath(io, file, .file, .execute)) return null;
        }
        for ([_]S{ self.library, self.parents }) |file| {
            if (!try usablePath(io, file, .file, .read)) return null;
        }
        return self;
    }

    /// Whether `store` has these, and all of them.
    pub fn same(self: Parts, a: A, store: Store) !bool {
        const other = try installed(a, store) orelse return false;
        const zig = Dir.cwd().realPathFileAlloc(store.io, self.zig, a) catch |err| switch (err) {
            // An offline replay may lack the local Zig directory while the store still matches its path.
            error.FileNotFound => self.zig,
            else => return err,
        };
        if (!mem.eql(u8, zig, other.zig)) return false;
        if (try other.whole(store.io) == null) return false;
        if (!try usablePath(store.io, try store.tool(a, worker_name), .file, .execute)) return false;
        for ([_][2]S{
            .{ self.worker, other.worker },
            .{ self.library, other.library },
            .{ self.shim, other.shim },
            .{ self.parents, other.parents },
            .{ self.worker, try store.tool(a, worker_name) },
        }) |pair| {
            const there = Known.file(store.known, store.io, Dir.cwd(), pair[1]) catch |err|
                if (err == error.FileNotFound) return false else return err;
            if (!mem.eql(u8, &try Known.file(store.known, store.io, Dir.cwd(), pair[0]), &there)) return false;
        }
        const bin = try store.tool(a, bin_folder);
        for (host.tool_broker.Tools.names) |name| {
            if (!try usablePath(store.io, try join(a, &.{ bin, name }), .file, .execute)) return false;
        }
        return true;
    }
};
const suffix = if (@import("builtin").os.tag == .macos) ".dylib" else ".so";
const shipped_worker = "blaze-host-worker";
const macro_library = "libblaze-macro-host" ++ suffix;
const parents_name = "libblaze-host-parents" ++ suffix;

/// Fills the store. Only the holder of HOME/lock has one.
pub const Builder = struct {
    store: Store,

    /// Puts the tools beside earlier ones. `Store.commit` makes readers use them. The caller holds HOME/lock.
    pub fn install(a: A, io: Io, home: S, from: Parts) !Builder {
        const worker, const library, const shim, const zig = .{ from.worker, from.library, from.shim, from.zig };
        const cwd = Dir.cwd();
        const toolchain = cwd.realPathFileAlloc(io, zig, a) catch |err|
            return if (err == error.FileNotFound) error.MissingScriptCompiler else err;
        const pinned = try host.tool_broker.Tools.measure(a, io, toolchain);
        var store = Store{
            .io = io,
            .home = try cwd.realPathFileAlloc(io, home, a),
            .tools = try sees(a, io, &.{ worker, shim, from.parents }, toolchain, pinned),
        };
        for ([_]S{ "records", "probes" }) |name| try cwd.createDirPath(io, try join(a, &.{ store.home, name }));
        try store.bring(a, .{ .library = library, .worker = worker });
        if (try Store.open(a, io, store.home)) |last| store.earlier = last.native;
        try cwd.createDirPath(io, try store.tool(a, bin_folder));
        try installFile(io, worker, try store.tool(a, worker_name));
        const bin = try store.tool(a, bin_folder);
        for (host.tool_broker.Tools.names) |name| try installFile(io, shim, try join(a, &.{ bin, name }));
        try installFile(io, from.parents, try join(a, &.{ bin, parents_name }));
        try replace(
            io,
            try store.tool(a, "toolchain"),
            try mem.concat(a, u8, &.{ toolchain, "\n", try hex(a, pinned), "\n" }),
        );
        return .{ .store = store };
    }

    /// The toolchain path belongs to the transcript key. A relocated Zig must leave the published path intact.
    fn sees(a: A, io: Io, programs: []const S, toolchain: S, pinned: Digest) !S {
        var h = crypto.hash.Blake3.init(.{});
        for (programs) |path| cache.add(&h, &try cache.fileHash(io, Dir.cwd(), path));
        cache.add(&h, toolchain);
        cache.add(&h, &pinned);
        for (host.tool_broker.Tools.names) |name| cache.add(&h, name);
        return hex(a, cache.finish(&h));
    }

    /// The stored image with its output directory. Null when nothing compiled it yet.
    /// Always uses v2 run/output isolation so live runs never overwrite a legacy v1 store's outputs or records.
    pub fn image(
        self: *const Builder,
        a: A,
        units: []const Unit,
        index: usize,
        id: Digest,
        outputs: []const ?host.Output,
        build: Build,
    ) !?cache.Image {
        var live_store = self.store;
        live_store.legacy = false;
        const result = try live_store.image(a, units, index, id, outputs, build) orelse return null;
        try Dir.cwd().createDirPath(self.store.io, result.runtime.out_dir);
        return result;
    }

    /// Takes a program that our own back end made at `path`, on the same volume.
    /// Readers use it once `store.native` is its digest and `Store.commit` ran.
    pub fn adopt(self: *const Builder, a: A, id: Digest, native: Digest, path: S) !void {
        const to = try self.store.program(a, id, native);
        const io = self.store.io;
        try Dir.cwd().createDirPath(io, fs.path.dirname(to).?);
        if (self.store.earlier) |last| {
            if (!mem.eql(u8, &last, &native)) {
                if (try self.store.ours(a, id, last)) |first| {
                    const file = try self.store.program(a, id, first);
                    if (mem.eql(
                        u8,
                        &try cache.fileHash(io, Dir.cwd(), file),
                        &try cache.fileHash(io, Dir.cwd(), path),
                    )) {
                        try replace(io, try Store.same(a, to), try hex(a, first));
                        return Dir.cwd().deleteFile(io, path);
                    }
                }
            }
        }
        try Dir.cwd().rename(path, Dir.cwd(), to, io);
    }
};

fn installFile(io: Io, from: S, to: S) !void {
    const cwd = Dir.cwd();
    if (try usablePath(io, to, .file, .read)) {
        _ = try cwd.updateFile(io, from, cwd, to, .{});
    } else {
        // updateFile opens the destination to compare metadata, which fails for unreadable copies.
        try cwd.copyFile(from, cwd, to, io, .{ .replace = true });
    }
}

fn replace(io: Io, path: S, text: S) !void {
    var file = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, text);
    try file.replace(io);
}

fn withTools(a: A, store: Store) !void {
    try Dir.cwd().createDirPath(store.io, try store.tool(a, bin_folder));
    try replace(store.io, try store.tool(a, "toolchain"), "/zig\n" ++ @as([64]u8, @splat('0')) ++ "\n");
}

test "rust.host an image may read its libraries, and a reader sees only finished runs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "tool", "app", "shared" }) |name| try tmp.dir.createDirPath(t.io, name);
    const tool = Unit{
        .package = .{ .dir = try join(a, &.{ base, "tool" }), .name = "a-tool", .version = "1.0.0" },
        .target = .{ .kind = .lib, .name = "a_tool", .path = "entry.rs" },
        .root = try join(a, &.{ base, "tool", "entry.rs" }),
        .crate_name = "a_tool",
        .edition = .rust2015,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    };
    var script = tool;
    script.package = .{ .dir = try join(a, &.{ base, "app" }), .name = "app", .version = "2.0.0", .workspace = base };
    script.root = try join(a, &.{ base, "app", "entry.rs" });
    script.target.kind = .build;
    script.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
    var units = [_]Unit{ tool, script };
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);
    // Sources outside the package belong to the script and to its identity.
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/entry.rs",
        .data = "#[path = \"../shared/configure.rs\"]\nmod configure;\nfn main() {}\n",
    });
    var planner = host.modules.Planner{ .a = a, .io = t.io };
    var ids: [2]Digest = undefined;
    for (&ids, [_]S{ "pub fn a() {}", "pub fn b() {}" }) |*id, data| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "shared/configure.rs", .data = data });
        id.* = try planner.next(units[1], &.{@splat(3)}, null);
    }
    try t.expect(!mem.eql(u8, &ids[0], &ids[1]));
    // That it is compiled from them gives it no right to read what lies there while it runs.
    const made = try store.imageBy(a, &units, 1, @splat(2), &.{}, @splat(5), .{});
    try t.expectEqual(1, made.reads.len);
    try t.expectEqualStrings(tool.package.dir, made.reads[0]);
    // A script below the package's top reaches the package's own files that way.
    try tmp.dir.createDirPath(t.io, "app/build");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/build/main.rs",
        .data = "#[path = \"../src/log.rs\"]\nmod log;\n#[path = \"../../shared/configure.rs\"]\nmod configure;\n",
    });
    var deeper = units[1];
    deeper.root = try join(a, &.{ base, "app", "build", "main.rs" });
    const beside = try host.modules.beside(a, t.io, deeper);
    try t.expectEqual(1, beside.len);
    try t.expectEqualStrings(try join(a, &.{ base, "shared", "configure.rs" }), beside[0]);
    // A script from anywhere else names nothing outside its package.
    deeper.package.workspace = null;
    try t.expectEqual(0, (try host.modules.beside(a, t.io, deeper)).len);
    // The macros of a script ran before it compiled.
    units[0].target.kind = .proc_macro;
    try t.expectEqual(0, (try store.imageBy(a, &units, 1, @splat(2), &.{}, @splat(5), .{})).reads.len);
    // A run that has not finished takes nothing from a reader.
    try t.expect(try Store.open(a, t.io, base) == null);
    var done = store;
    done.tools = &@as([64]u8, @splat('2'));
    done.count, done.roots = .{ 3, 300 };
    try done.commit(a);
    try t.expectEqualDeep(done, (try Store.open(a, t.io, base)).?);
}

test "rust.host a script gets the package of a direct dependency from the registry whose metadata it reads" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);
    // Each reads the metadata of the one before.
    var units: [3]Unit = undefined;
    for (&units, [_]S{ "far", "near", "app" }, 0..) |*unit, name, i| {
        const dir = try join(a, &.{ base, name });
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try join(a, &.{ name, "build.rs" }), .data = "" });
        unit.* = .{
            .package = .{ .dir = dir, .name = name, .version = "1.0.0", .checksum = @splat(@intCast(i)) },
            .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
            .root = try join(a, &.{ dir, "build.rs" }),
            .crate_name = "build",
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = true,
            .harness = false,
        };
    }
    units[1].metadata_sources = &.{.{ .script = 0, .links = "far" }};
    units[2].metadata_sources = &.{.{ .script = 1, .links = "near" }};
    const given: host.Output = .{ .digest = @splat(1), .out_dir = "", .ordered = &.{}, .stdout = "", .stderr = "" };
    const outputs = [_]?host.Output{ given, given, null };
    const first = try store.imageBy(a, &units, 2, @splat(2), &outputs, @splat(5), .{});
    try t.expectEqual(0, first.reads.len);
    try t.expectEqualDeep(
        @as([]const cache.Published, &.{.{ .dir = units[1].package.dir, .checksum = @splat(1) }}),
        first.published,
    );
    var runs: [4]Digest = .{ first.run, undefined, undefined, undefined };
    const near = &units[1].package;
    const old = near.*;
    for (runs[1..], 0..) |*run, i| {
        near.* = old;
        switch (i) {
            0 => near.checksum = @splat(9),
            1 => near.version = "1.0.1",
            else => near.checksum = null,
        }
        const image = try store.imageBy(a, &units, 2, @splat(2), &outputs, @splat(5), .{});
        try t.expectEqual(@as(usize, if (i == 2) 0 else 1), image.published.len);
        run.* = image.run;
    }
    for (runs, 0..) |x, i| for (runs[0..i]) |y| try t.expect(!mem.eql(u8, &x, &y));
}

test "rust.host two compilers never share a program or an output directory" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const id: Digest = @splat(1);
    const native: Digest = @splat(2);
    var store = Store{ .io = t.io, .home = home, .tools = try hex(a, @splat(4)), .count = 5 };
    try withTools(a, store);
    try t.expectEqual(null, try store.compiled(a, id));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = "native" });
    try (Builder{ .store = store }).adopt(a, id, native, try join(a, &.{ home, "made" }));
    // Readers have to be told of the second compiler.
    try t.expectEqual(null, try store.compiled(a, id));
    store.native = native;
    try store.commit(a);
    store = (try Store.open(a, t.io, home)).?;
    try t.expectEqual(5, store.count);
    try t.expectEqualDeep(@as(?Digest, native), try store.compiled(a, id));
    // A later compiler that makes the same bytes uses the first one's program, and so does the one after it.
    var later = store;
    var last = native;
    for ([_]Digest{ @splat(7), @splat(8), @splat(9) }, [_]S{ "native", "native", "changed" }) |digest, bytes| {
        later.earlier, later.native = .{ last, digest };
        try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = bytes });
        try (Builder{ .store = later }).adopt(a, id, digest, try join(a, &.{ home, "made" }));
        const by = if (bytes[0] == 'n') native else digest;
        try t.expectEqualDeep(by, (try later.ours(a, id, digest)).?);
        try t.expectEqualStrings(bytes, try Dir.cwd().readFileAlloc(t.io, try later.program(a, id, by), a, .unlimited));
        last = digest;
    }
    const runs = macroProgram(id);
    try t.expectEqual(null, try store.macrosOf(a, id));
    try tmp.dir.createDirPath(t.io, try hex(a, runs));
    const file = try store.program(a, runs, native);
    try Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = "" });
    try t.expectEqualStrings(file, (try store.macrosOf(a, id)).?);
    try tmp.dir.createDirPath(t.io, "script");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "script/build.rs", .data = "fn main() {}" });
    const dir = try join(a, &.{ home, "script" });
    const units = [_]Unit{.{
        .package = .{ .dir = dir, .name = "s", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = try join(a, &.{ dir, "build.rs" }),
        .crate_name = "build",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    }};
    const one = try store.imageBy(a, &units, 0, id, &.{}, @splat(5), .{});
    const two = try store.imageBy(a, &units, 0, id, &.{}, native, .{});
    try t.expect(!mem.eql(u8, one.library, two.library));
    try t.expect(!mem.eql(u8, one.runtime.out_dir, two.runtime.out_dir));
    // What a script before it gave can change under the same key, and both outputs stay.
    var fed = [_]Unit{ units[0], units[0] };
    fed[1].metadata_sources = &.{.{ .script = 0, .links = "x" }};
    var given = [_]?host.Output{
        .{ .digest = @splat(1), .out_dir = "", .ordered = &.{}, .stdout = "", .stderr = "" },
        null,
    };
    const before = try store.imageBy(a, &fed, 1, id, &given, @splat(5), .{});
    const first = given[0].?;
    var other = [_]host.Output{ first, first, first };
    other[0].digest = @splat(2);
    other[1].out_dir = "/elsewhere";
    other[2].ordered = &.{.{ .metadata = .{ .name = "root", .value = "/r" } }};
    for (other) |o| {
        given[0] = o;
        try t.expect(!mem.eql(
            u8,
            before.runtime.out_dir,
            (try store.imageBy(a, &fed, 1, id, &given, @splat(5), .{})).runtime.out_dir,
        ));
    }
}

test "rust.host the C compiler of scripts is the pinned one of the person's home" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const parts = try Parts.beside(arena.allocator(), t.io, "/home");
    try t.expectEqualStrings(
        try join(arena.allocator(), &.{ "/home", ".blaze", "zig", @import("../../store/pins.zig").zig_version }),
        parts.zig,
    );
}

test "rust.host a new macro library keeps the tools and the output directories of scripts" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "zig/lib", "moved/lib", "home" }) |name| try tmp.dir.createDirPath(t.io, name);
    for ([_][2]S{
        .{ "worker", (Exchange{}).worker }, .{ "shim", "s" },               .{ "shim2", "t" },
        .{ "one", bridge.text ++ "1" },     .{ "two", bridge.text ++ "2" }, .{ "parents", "p" },
        .{ "zig/zig", "z" },                .{ "moved/zig", "z" },
    }) |file|
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) {
        for ([_]S{ "worker", "shim", "shim2" }) |file| {
            try tmp.dir.setFilePermissions(t.io, file, .fromMode(0o755), .{});
        }
    }
    const home = try join(a, &.{ base, "home" });
    const Made = struct {
        fn with(b: A, root: S, library: S, shim: S, zig: S) !Store {
            var from = Parts{ .worker = "worker", .library = library, .shim = shim, .parents = "parents", .zig = zig };
            inline for (comptime std.meta.fieldNames(Parts)) |name| {
                @field(from, name) = try join(b, &.{ root, @field(from, name) });
            }
            return (try Builder.install(b, t.io, try join(b, &.{ root, "home" }), from)).store;
        }
    };
    try t.expectError(error.MissingScriptCompiler, Made.with(a, base, "one", "shim", "absent"));
    const one = try Made.with(a, base, "one", "shim", "zig");
    const shimmed = try Made.with(a, base, "one", "shim2", "zig");
    const two = try Made.with(a, base, "two", "shim", "zig");
    const moved = try Made.with(a, base, "two", "shim", "moved");
    try t.expectEqualStrings(one.tools, two.tools);
    try t.expectEqualStrings(try join(a, &.{ base, "zig" }), (try two.toolchain(a)).?.zig);
    try t.expectEqualStrings(try join(a, &.{ base, "moved" }), (try moved.toolchain(a)).?.zig);
    try t.expect(!mem.eql(u8, try one.expanding(a), try two.expanding(a)));
    try t.expect(!mem.eql(u8, one.tools, shimmed.tools));
    try two.commit(a);
    try t.expectEqualDeep(two, (try Store.open(a, t.io, home)).?);
    // A checkout with another bridge has the same outputs. It runs macros only with a library that was made from its
    // text.
    const id: Digest = @splat(3);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = "program" });
    var filled = two;
    filled.native, filled.count = .{ @splat(6), 1 };
    try (Builder{ .store = filled }).adopt(a, id, filled.native.?, try join(a, &.{ base, "made" }));
    try filled.commit(a);
    const bridged: Exchange = .{ .library = "another bridge" };
    var other = (try Store.openWith(a, t.io, home, bridged)).?;
    try t.expectError(error.MissingMacroFiles, other.macroFiles());
    try tmp.dir.writeFile(t.io, .{ .sub_path = "three", .data = "3 another bridge" });
    const files = try two.macroFiles();
    try t.expectError(error.MacroLibraryOfAnotherBridge, other.bringWith(a, files, bridged));
    const three = try join(a, &.{ base, "three" });
    try other.bringWith(a, .{ .library = three, .worker = files.worker }, bridged);
    const mine = (try Store.open(a, t.io, home)).?;
    const theirs = (try Store.openWith(a, t.io, home, bridged)).?;
    try t.expectEqualDeep(filled.native, try mine.compiled(a, id));
    try t.expectEqualDeep(filled.native, try theirs.compiled(a, id));
    try t.expectEqualStrings(try mine.program(a, id, filled.native.?), try theirs.program(a, id, filled.native.?));
    try t.expect(!mem.eql(u8, try mine.expanding(a), try theirs.expanding(a)));
    var caches: [2]cache.Cache = undefined;
    for (&caches, [_]Store{ mine, theirs }) |*c, store| c.* = try store.cached(a, true);
    defer for (caches) |c| c.store.?.close(t.io);
    try t.expectEqualStrings(caches[0].macros, caches[1].macros);
    // A refusal is of the tools and the compiler that met it.
    try mine.refuse(a, id, .{ .id = "", .script = "a", .err = "HostGuestFailed", .detail = "no" });
    try t.expectEqualStrings("no", (try theirs.refusal(a, id)).?.detail);
    try t.expectEqual(null, try shimmed.refusal(a, id));
    for ([_]Store{ mine, theirs }, [_]S{ bridge.text ++ "2", "3 another bridge" }) |store, bytes| {
        const library = (try store.macroFiles()).library;
        try t.expectEqualStrings(bytes, try Dir.cwd().readFileAlloc(t.io, library, a, .unlimited));
    }
}

test "rust.host a store that an older blaze filled keeps its outputs and gets a worker for macros" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "zig/lib", "home" }) |name| try tmp.dir.createDirPath(t.io, name);
    const protocol = (Exchange{}).worker;
    const now: Exchange = .{ .worker = "another protocol" };
    for ([_][2]S{
        .{ "worker", protocol }, .{ "worker2", now.worker }, .{ "library", bridge.text }, .{ "shim", "s" },
        .{ "parents", "p" },     .{ "zig/zig", "z" },        .{ "made", "program" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) {
        for ([_]S{ "worker", "worker2", "shim" }) |file| {
            try tmp.dir.setFilePermissions(t.io, file, .fromMode(0o755), .{});
        }
    }
    const home = try join(a, &.{ base, "home" });
    const parts: Parts = .{
        .worker = try join(a, &.{ base, "worker" }),
        .library = try join(a, &.{ base, "library" }),
        .shim = try join(a, &.{ base, "shim" }),
        .parents = try join(a, &.{ base, "parents" }),
        .zig = try join(a, &.{ base, "zig" }),
    };
    var filled = (try Builder.install(a, t.io, home, parts)).store;
    filled.native, filled.count, filled.roots = .{ @splat(6), 1, 300 };
    const id: Digest = @splat(3);
    try (Builder{ .store = filled }).adopt(a, id, filled.native.?, try join(a, &.{ base, "made" }));
    try filled.commit(a);

    var store = (try Store.openWith(a, t.io, home, now)).?;
    try t.expectError(error.MissingMacroFiles, store.macroFiles());
    var from: Store.MacroFiles = .{ .library = parts.library, .worker = parts.worker };
    try t.expectError(error.MacroWorkerOfAnotherBlaze, store.bringWith(a, from, now));
    try t.expectEqual(null, (try Store.openWith(a, t.io, home, now)).?.macro_files);
    from.worker = try join(a, &.{ base, "worker2" });
    try store.bringWith(a, from, now);
    store = (try Store.openWith(a, t.io, home, now)).?;
    try t.expectEqualDeep(filled.native, try store.compiled(a, id));
    try t.expectEqualStrings(filled.tools, store.tools);
    const macros_of = try host.expander.Macros.stored(a, store, undefined, &.{});
    for ([_][2]S{
        .{ macros_of.worker, now.worker },
        .{ macros_of.library, bridge.text },
        .{ try store.tool(a, worker_name), protocol },
    }) |row| try t.expectEqualStrings(row[1], try Dir.cwd().readFileAlloc(t.io, row[0], a, .unlimited));
    // What is made from now on gets the worker of this blaze too, although not all of the tools came with it.
    const usable = (try Parts.installed(a, store)).?;
    try t.expectEqualStrings(macros_of.worker, usable.worker);
    try t.expect(!try usable.same(a, store));
    if (@import("builtin").os.tag != .windows) {
        for ([_]Io.File.Permissions{ .fromMode(0o644), .fromMode(0) }) |mode| {
            try Dir.cwd().setFilePermissions(t.io, macros_of.worker, mode, .{});
            var partial = (try Store.openWith(a, t.io, home, now)).?;
            try t.expectError(error.MissingMacroFiles, partial.macroFiles());
            try partial.bringWith(a, from, now);
            const repaired = (try Store.openWith(a, t.io, home, now)).?;
            try Dir.cwd().access(t.io, (try repaired.macroFiles()).worker, .{ .read = true, .execute = true });
        }
    }
    for ([_]S{ macros_of.worker, macros_of.library }) |missing| {
        try Dir.cwd().deleteFile(t.io, missing);
        var partial = (try Store.openWith(a, t.io, home, now)).?;
        try t.expectError(error.MissingMacroFiles, partial.macroFiles());
        try partial.bringWith(a, from, now);
        const repaired = (try Store.openWith(a, t.io, home, now)).?;
        try t.expectEqualDeep(store.macro_files, repaired.macro_files);
        try t.expectEqualDeep(filled.native, try repaired.compiled(a, id));
        try t.expectEqualStrings(filled.tools, repaired.tools);
    }
    // The older blaze still finds its own.
    const older = (try Store.open(a, t.io, home)).?;
    try t.expectEqualDeep(filled.macro_files, older.macro_files);
    try t.expect(try (try Parts.installed(a, older)).?.same(a, older));
}

test "rust.host Parts.same detects any changed host tool, zig toolchain, or missing shim" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "zig/lib", "zig2/lib", "home" }) |name| try tmp.dir.createDirPath(t.io, name);
    for ([_][2]S{
        .{ "worker", (Exchange{}).worker ++ "1" },
        .{ "worker2", (Exchange{}).worker ++ "2" },
        .{ "shim", "s1" },
        .{ "shim2", "s2" },
        .{ "parents", "p1" },
        .{ "parents2", "p2" },
        .{ "lib", bridge.text ++ "1" },
        .{ "lib2", bridge.text ++ "2" },
        .{ "zig/zig", "z1" },
        .{ "zig2/zig", "z1" },
    }) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) {
        for ([_]S{ "worker", "shim", "shim2" }) |file| {
            try tmp.dir.setFilePermissions(t.io, file, .fromMode(0o755), .{});
        }
    }
    const at = struct {
        fn f(b: A, root: S, name: S) !S {
            return join(b, &.{ root, name });
        }
    }.f;
    const parts: Parts = .{
        .worker = try at(a, base, "worker"),
        .library = try at(a, base, "lib"),
        .shim = try at(a, base, "shim"),
        .parents = try at(a, base, "parents"),
        .zig = try at(a, base, "zig"),
    };
    var store = (try Builder.install(a, t.io, try at(a, base, "home"), parts)).store;
    try t.expect(try parts.same(a, store));
    var known = try Known.open(a, t.io, try at(a, base, "known"));
    store.known = &known;
    try t.expect(try parts.same(a, store));

    var changed = parts;
    changed.worker = try at(a, base, "worker2");
    try t.expect(!try changed.same(a, store));
    changed = parts;
    changed.shim = try at(a, base, "shim2");
    try t.expect(!try changed.same(a, store));
    changed = parts;
    changed.parents = try at(a, base, "parents2");
    try t.expect(!try changed.same(a, store));
    changed = parts;
    changed.library = try at(a, base, "lib2");
    try t.expect(!try changed.same(a, store));
    changed = parts;
    changed.zig = try at(a, base, "zig2");
    try t.expect(!try changed.same(a, store));

    const cc = try join(a, &.{ try store.tool(a, "bin"), "cc" });
    if (@import("builtin").os.tag != .windows) {
        try Dir.cwd().setFilePermissions(t.io, cc, .fromMode(0o644), .{});
        try t.expect(!try parts.same(a, store));
        store = (try Builder.install(a, t.io, store.home, parts)).store;
        try t.expect(try parts.same(a, store));
        try Dir.cwd().access(t.io, cc, .{ .execute = true });
    }
    try Dir.cwd().deleteFile(t.io, cc);
    try t.expect(!try parts.same(a, store));

    // Offline replay: if the local Zig directory is absent, matching path still compares equal while a different path
    // does not.
    store = (try Builder.install(a, t.io, try at(a, base, "home"), parts)).store;
    try tmp.dir.deleteTree(t.io, "zig");
    try t.expect(try parts.same(a, store));
    changed = parts;
    changed.zig = try at(a, base, "zig-other");
    try t.expect(!try changed.same(a, store));
}

test "rust.host only build-dependency packages get executable read grants, not build-reads or published packages" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "docs", "leaf", "mac_dep", "mac", "mid", "pub", "app" }) |name| {
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try join(a, &.{ name, "entry.rs" }), .data = "" });
    }
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);
    const makeUnit = struct {
        fn f(b: A, root: S, name: S, kind: @FieldType(@FieldType(Unit, "target"), "kind")) !Unit {
            const dir = try join(b, &.{ root, name });
            return .{
                .package = .{ .dir = dir, .name = name, .version = "1.0.0" },
                .target = .{ .kind = kind, .name = name, .path = "entry.rs" },
                .root = try join(b, &.{ dir, "entry.rs" }),
                .crate_name = name,
                .edition = .rust2021,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = true,
                .harness = false,
            };
        }
    }.f;
    const docs = try join(a, &.{ base, "docs" });
    var units = [_]Unit{
        try makeUnit(a, base, "leaf", .lib),
        try makeUnit(a, base, "mac_dep", .lib),
        try makeUnit(a, base, "mac", .proc_macro),
        try makeUnit(a, base, "mid", .lib),
        try makeUnit(a, base, "pub", .build),
        try makeUnit(a, base, "app", .build),
    };
    // `mac_dep` is used exclusively by transitive proc-macro `mac`, so it must not enter `exec_reads`.
    units[2].dependencies = &.{.{ .extern_name = "mac_dep", .unit = 1 }};
    units[3].dependencies = &.{
        .{ .extern_name = "leaf", .unit = 0 },
        .{ .extern_name = "mac", .unit = 2 },
    };
    units[4].package.checksum = @splat(7);
    units[5].package.build_reads = &.{docs};
    units[5].dependencies = &.{
        .{ .extern_name = "mid", .unit = 3 },
        .{ .extern_name = "mac", .unit = 2 },
    };
    units[5].metadata_sources = &.{.{ .script = 4, .links = "pub" }};
    const given: host.Output = .{ .digest = @splat(1), .out_dir = "", .ordered = &.{}, .stdout = "", .stderr = "" };
    const outputs = [_]?host.Output{ null, null, null, null, given, null };
    var planner: host.modules.Planner = .{ .a = a, .io = t.io };
    const earlier = [_]Digest{ @splat(1), @splat(2), @splat(3), @splat(4), @splat(5) };
    const id_with_dep = try planner.next(units[5], &earlier, null);
    const made = try store.imageBy(a, &units, 5, id_with_dep, &outputs, @splat(5), .{});
    // Transitive runtime build-dep libraries get exec_reads; workspace build-reads, proc-macros, libraries used
    // exclusively by a transitive proc-macro, own package, and published metadata packages never do.
    try t.expectEqualDeep(@as([]const S, &.{ units[0].package.dir, units[3].package.dir }), made.exec_reads);
    try t.expectEqual(1, made.published.len);
    try t.expectEqualStrings(units[4].package.dir, made.published[0].dir);
    for (made.exec_reads) |dir| {
        try t.expect(!mem.eql(u8, dir, docs));
        try t.expect(!mem.eql(u8, dir, units[1].package.dir));
        try t.expect(!mem.eql(u8, dir, units[2].package.dir));
        try t.expect(!mem.eql(u8, dir, units[4].package.dir));
        try t.expect(!mem.eql(u8, dir, units[5].package.dir));
    }
    // Every exec_reads entry is also in reads so cache keys stay unchanged for replay.
    for (made.exec_reads) |dir| {
        for (made.reads) |read| {
            if (mem.eql(u8, read, dir)) break;
        } else return error.TestExpectedEqual;
    }
    // Moving a directory from build-reads to a build dependency changes module_id and run identity.
    var without_dep = units;
    without_dep[5].dependencies = &.{.{ .extern_name = "mac", .unit = 2 }};
    without_dep[5].package.build_reads = &.{ docs, units[0].package.dir, units[3].package.dir };
    const id_without_dep = try planner.next(without_dep[5], &earlier, null);
    try t.expect(!mem.eql(u8, &id_with_dep, &id_without_dep));
    const alt = try store.imageBy(a, &without_dep, 5, id_without_dep, &outputs, @splat(5), .{});
    try t.expectEqual(0, alt.exec_reads.len);
    try t.expect(!mem.eql(u8, &made.run, &alt.run));
}

test "rust.host Store.open falls back to legacy v1 ready while Store.commit publishes under v2" {
    const t = std.testing;
    const records = @import("records.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const legacy_name = try readyWith(a, records.legacy_version);
    const current_name = try ready(a);
    try t.expect(!mem.eql(u8, legacy_name, current_name));
    const legacy_store: Store = .{
        .io = t.io,
        .home = home,
        .tools = &@as([64]u8, @splat('1')),
        .count = 2,
        .roots = 10,
        .native = @splat(5),
        .legacy = true,
    };
    try withTools(a, legacy_store);
    try replace(t.io, try join(a, &.{ home, legacy_name }), try legacy_store.readyText(a));
    const opened_legacy = (try Store.open(a, t.io, home)).?;
    try t.expectEqualDeep(legacy_store, opened_legacy);
    // Live v2 runs with identical tools keep legacy v1 transcripts and generated outputs intact.
    try tmp.dir.createDirPath(t.io, "records");
    try tmp.dir.createDirPath(t.io, "pkg");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pkg/build.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = try join(a, &.{ "tools-" ++ @as([64]u8, @splat('1')), "worker" }),
        .data = "w",
    });
    const id: Digest = @splat(7);
    const native: Digest = @splat(5);
    const prog = try opened_legacy.program(a, id, native);
    try Dir.cwd().createDirPath(t.io, fs.path.dirname(prog).?);
    try Dir.cwd().writeFile(t.io, .{ .sub_path = prog, .data = "p" });
    const pkg_dir = try join(a, &.{ home, "pkg" });
    const units = [_]Unit{.{
        .package = .{ .dir = pkg_dir, .name = "pkg", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = try join(a, &.{ pkg_dir, "build.rs" }),
        .crate_name = "build",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    }};
    const v1_img = (try opened_legacy.image(a, &units, 0, id, &.{}, .{})).?;
    var same_tools_v2 = opened_legacy;
    same_tools_v2.legacy = false;
    try t.expect(!mem.eql(u8, try opened_legacy.makers(a), try same_tools_v2.makers(a)));
    const v2_img = (try (Builder{ .store = opened_legacy }).image(a, &units, 0, id, &.{}, .{})).?;
    try t.expect(!mem.eql(u8, &v1_img.run, &v2_img.run));
    try t.expect(!mem.eql(u8, v1_img.runtime.out_dir, v2_img.runtime.out_dir));
    try Dir.cwd().createDirPath(t.io, v1_img.runtime.out_dir);
    const v1_artifact = try join(a, &.{ v1_img.runtime.out_dir, "gen.rs" });
    try Dir.cwd().writeFile(t.io, .{ .sub_path = v1_artifact, .data = "v1" });
    const v1_gen = try cache.snapshot(a, t.io, v1_img.runtime.out_dir, .{ .made = &.{pkg_dir} }, null);
    var rec_dir = try tmp.dir.openDir(t.io, "records", .{});
    defer rec_dir.close(t.io);
    const v1_key = v1_img.run;
    const v1_tr: records.Transcript = .{ .generated = v1_gen, .stdout = "v1\n", .stderr = "", .exec = .legacy };
    try v1_tr.publish(rec_dir, t.io, v1_key);
    // Write a v2 output and transcript for the same unit + identical tools.
    try Dir.cwd().writeFile(t.io, .{ .sub_path = try join(a, &.{ v2_img.runtime.out_dir, "gen.rs" }), .data = "v2" });
    const v2_tr: records.Transcript = .{ .generated = @splat(9), .stdout = "v2\n", .stderr = "", .exec = .none };
    try v2_tr.publish(rec_dir, t.io, v2_img.run);
    // Original v1 transcript and generated output remain untouched and readable.
    try t.expectEqualDeep(v1_tr, (try records.load(a, rec_dir, t.io, v1_key)).?);
    try t.expectEqualStrings("v1", try Dir.cwd().readFileAlloc(t.io, v1_artifact, a, .limited(64)));
    const v2_store: Store = .{
        .io = t.io,
        .home = home,
        .tools = &@as([64]u8, @splat('2')),
        .count = 4,
        .roots = 20,
    };
    try v2_store.commit(a);
    try t.expectEqualDeep(v2_store, (try Store.open(a, t.io, home)).?);
    // Legacy ready file remains untouched for older checkouts sharing `home`.
    const legacy_raw = try Dir.cwd().readFileAlloc(t.io, try join(a, &.{ home, legacy_name }), a, .limited(8192));
    try t.expectEqualStrings(try legacy_store.readyText(a), legacy_raw);
}

fn envVal(env: []const Env, name: S) ?S {
    for (env) |v| if (mem.eql(u8, v.name, name)) return v.value;
    return null;
}

fn findScript(list: []const Unit, pkg_name: S) usize {
    for (list, 0..) |u, i| {
        if (u.target.kind == .build and mem.eql(u8, u.package.name, pkg_name)) return i;
    }
    unreachable;
}

test "rust.host build goals set OPT_LEVEL, PROFILE, DEBUG, effective_cfg, and distinct output directories" {
    const t = std.testing;
    const m = @import("../package/model.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);

    const targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "lib", .path = "lib.rs" },
    };
    const nodes = [_]m.Node{.{
        .pkg = .{ .name = "app", .version = "1.0.0", .dir = try join(a, &.{ base, "app" }), .targets = &targets },
        .root = true,
        .host = false,
        .features = &.{"feat-a"},
        .edges = &.{},
    }};
    const Case = struct {
        build: Build,
        opt: S,
        profile: S,
        debug: S,
        has_debug_assertions: bool,
        has_ub_checks: bool,
        has_overflow_checks: bool,
    };
    const cases = [_]Case{
        .{
            .build = .{ .goal = .build, .profile = .dev },
            .opt = "0",
            .profile = "debug",
            .debug = "true",
            .has_debug_assertions = false,
            .has_ub_checks = true,
            .has_overflow_checks = true,
        },
        .{
            .build = .{ .goal = .speed, .profile = .optimized },
            .opt = "3",
            .profile = "release",
            .debug = "false",
            .has_debug_assertions = false,
            .has_ub_checks = false,
            .has_overflow_checks = true,
        },
        .{
            .build = .{ .goal = .size, .profile = .optimized },
            .opt = "z",
            .profile = "release",
            .debug = "false",
            .has_debug_assertions = false,
            .has_ub_checks = false,
            .has_overflow_checks = true,
        },
        .{
            .build = .{ .goal = .speed, .profile = .dev },
            .opt = "3",
            .profile = "release",
            .debug = "false",
            .has_debug_assertions = true,
            .has_ub_checks = true,
            .has_overflow_checks = true,
        },
        .{
            .build = .{ .goal = .size, .profile = .dev },
            .opt = "z",
            .profile = "release",
            .debug = "false",
            .has_debug_assertions = true,
            .has_ub_checks = true,
            .has_overflow_checks = true,
        },
    };
    var runs: [cases.len]Digest = undefined;
    var out_dirs: [cases.len]S = undefined;
    for (cases, 0..) |c, i| {
        const opts: m.Options = .{
            .host = "x86_64-unknown-linux-gnu",
            .target = "x86_64-unknown-linux-gnu",
            .profile = c.build.profile,
        };
        const units = try @import("../package/units.zig").emit(a, &nodes, opts);
        const script = findScript(units, "app");
        const outputs = try a.alloc(?host.Output, units.len);
        @memset(outputs, null);
        var build = c.build;
        if (build.goal != .build) build.target_units = try targetReachable(a, units, null);
        const img = try store.imageBy(a, units, script, @splat(2), outputs, @splat(5), build);
        runs[i] = img.run;
        out_dirs[i] = img.runtime.out_dir;
        try t.expectEqual(c.build.goal == .build, img.runtime.effective_cfg == null);
        const env = try environment.ofScript(a, units[script], img.runtime, &.{});
        try t.expectEqualStrings(c.opt, envVal(env, "OPT_LEVEL").?);
        try t.expectEqualStrings(c.profile, envVal(env, "PROFILE").?);
        try t.expectEqualStrings(c.debug, envVal(env, "DEBUG").?);
        try t.expectEqualStrings("feat-a", envVal(env, "CARGO_CFG_FEATURE").?);
        try t.expectEqualStrings("x86_64", envVal(env, "CARGO_CFG_TARGET_ARCH").?);
        try t.expectEqual(c.has_debug_assertions, envVal(env, "CARGO_CFG_DEBUG_ASSERTIONS") != null);
        try t.expectEqual(c.has_ub_checks, envVal(env, "CARGO_CFG_UB_CHECKS") != null);
        try t.expectEqual(c.has_overflow_checks, envVal(env, "CARGO_CFG_OVERFLOW_CHECKS") != null);
        if (i == 0) {
            // Independently verify `.build` matches the default runtime and run digest byte-for-byte.
            const shims = try store.tool(a, bin_folder);
            const legacy: Runtime = .{
                .path = shims,
                .out_dir = base,
                .cargo = try store.tool(a, "cargo"),
                .rustc_probe = try join(a, &.{ shims, "rustc" }),
                .rustdoc = try store.tool(a, "rustdoc"),
                .jobs = 1,
                .debug_info = true,
                .opt_level = .@"0",
                .profile = .debug,
                .rustflags = &.{},
            };
            var h = crypto.hash.Blake3.init(.{});
            const id: Digest = @splat(2);
            const by: Digest = @splat(5);
            for ([_]S{ &id, store.tools, &by, @import("records.zig").version }) |part| cache.add(&h, part);
            const expected_run = host.modules.run(
                cache.finish(&h),
                try environment.ofScript(a, units[script], legacy, &.{}),
                &.{},
            );
            try t.expectEqual(expected_run, img.run);
        }
    }
    for (runs, out_dirs, 0..) |run_i, dir_i, i| {
        for (runs[0..i], out_dirs[0..i]) |run_j, dir_j| {
            try t.expect(!mem.eql(u8, &run_i, &run_j));
            try t.expect(!mem.eql(u8, dir_i, dir_j));
        }
    }

    // Package-level profile overrides (`overflow-checks = false`) propagate into optimized `effective_cfg`.
    var unchecked = nodes;
    unchecked[0].checks = .none;
    const override_units = try @import("../package/units.zig").emit(a, &unchecked, .{
        .host = "x86_64-unknown-linux-gnu",
        .target = "x86_64-unknown-linux-gnu",
        .profile = .optimized,
    });
    const override_script = findScript(override_units, "app");
    const override_outputs = try a.alloc(?host.Output, override_units.len);
    @memset(override_outputs, null);
    const override_img = try store.imageBy(
        a,
        override_units,
        override_script,
        @splat(2),
        override_outputs,
        @splat(5),
        .{
            .goal = .speed,
            .profile = .optimized,
            .target_units = try targetReachable(a, override_units, null),
        },
    );
    const override_env = try environment.ofScript(a, override_units[override_script], override_img.runtime, &.{});
    try t.expect(envVal(override_env, "CARGO_CFG_OVERFLOW_CHECKS") == null);
    try t.expect(envVal(override_env, "CARGO_CFG_UB_CHECKS") == null);
    try t.expect(envVal(override_env, "CARGO_CFG_DEBUG_ASSERTIONS") == null);
    try t.expect(!mem.eql(u8, &runs[1], &override_img.run));

    // Malformed optimized script without consumer cfgs or TARGET fails loudly instead of silently dropping cfgs.
    const bare = [_]Unit{.{
        .package = .{ .dir = base, .name = "bare", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = try join(a, &.{ base, "build.rs" }),
        .crate_name = "build",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    }};
    try t.expectError(
        error.MissingEffectiveCfg,
        store.imageBy(a, &bare, 0, @splat(9), &.{null}, @splat(5), .{ .goal = .speed, .profile = .optimized }),
    );

    // Varying `build.jobs` sets `NUM_JOBS` (clamped to `max_script_jobs`) while keeping `run` and `out_dir` invariant.
    const job_units = try @import("../package/units.zig").emit(a, &nodes, .{
        .host = "x86_64-unknown-linux-gnu",
        .target = "x86_64-unknown-linux-gnu",
        .profile = .dev,
    });
    const job_script = findScript(job_units, "app");
    const job_outputs = try a.alloc(?host.Output, job_units.len);
    @memset(job_outputs, null);
    for ([_]struct { req: ?u32, want: S }{
        .{ .req = 1, .want = "1" },
        .{ .req = 4, .want = "4" },
        .{ .req = 8, .want = "8" },
        .{ .req = 32, .want = "8" },
        .{ .req = null, .want = "2" },
    }) |case| {
        const img = try store.imageBy(a, job_units, job_script, @splat(2), job_outputs, @splat(5), .{
            .jobs = case.req,
        });
        try t.expectEqual(runs[0], img.run);
        try t.expectEqualStrings(out_dirs[0], img.runtime.out_dir);
        const env = try environment.ofScript(a, job_units[job_script], img.runtime, &.{});
        try t.expectEqualStrings(case.want, envVal(env, "NUM_JOBS").?);
    }
    try t.expectError(
        error.MissingJobCapacity,
        store.imageBy(a, job_units, job_script, @splat(2), job_outputs, @splat(5), .{ .jobs = 0 }),
    );
}

test "rust.host host-only, unselected, shared, and cross-compiled scripts select the right build runtime" {
    const t = std.testing;
    const m = @import("../package/model.zig");
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);

    const app_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "app", .path = "lib.rs" },
    };
    const shared_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "shared", .path = "lib.rs" },
    };
    const bdep_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "bdep", .path = "lib.rs" },
    };
    const macro_with_build = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .proc_macro, .name = "mac", .path = "lib.rs" },
    };
    const mac_dep_targets = [_]m.Target{
        .{ .kind = .build, .name = "build", .path = "build.rs" },
        .{ .kind = .lib, .name = "mac_dep", .path = "lib.rs" },
    };
    const nodes = [_]m.Node{
        .{
            .pkg = .{
                .name = "app",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "app" }),
                .targets = &app_targets,
                .deps = &.{
                    .{ .name = "shared", .package = "shared" },
                    .{ .name = "shared", .package = "shared", .kind = .build },
                    .{ .name = "bdep", .package = "bdep", .kind = .build },
                    .{ .name = "mac", .package = "mac" },
                },
            },
            .root = true,
            .host = false,
            .features = &.{},
            .edges = &.{
                .{ .dep = 0, .node = 1 },
                .{ .dep = 1, .node = 2 },
                .{ .dep = 2, .node = 3 },
                .{ .dep = 3, .node = 4 },
            },
        },
        .{
            .pkg = .{
                .name = "shared",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "shared" }),
                .targets = &shared_targets,
            },
            .root = false,
            .host = false,
            .features = &.{},
            .edges = &.{},
        },
        .{
            .pkg = .{
                .name = "shared",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "shared" }),
                .targets = &shared_targets,
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{},
        },
        .{
            .pkg = .{
                .name = "bdep",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "bdep" }),
                .targets = &bdep_targets,
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{},
        },
        .{
            .pkg = .{
                .name = "mac",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "mac" }),
                .targets = &macro_with_build,
                .deps = &.{.{ .name = "mac-dep", .package = "mac-dep" }},
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{.{ .dep = 0, .node = 5 }},
        },
        .{
            .pkg = .{
                .name = "mac-dep",
                .version = "1.0.0",
                .dir = try join(a, &.{ base, "mac-dep" }),
                .targets = &mac_dep_targets,
            },
            .root = false,
            .host = true,
            .features = &.{},
            .edges = &.{},
        },
    };
    const units = try @import("../package/units.zig").emit(a, &nodes, .{
        .host = "x86_64-unknown-linux-gnu",
        .target = "x86_64-unknown-linux-gnu",
        .profile = .dev,
    });
    const outputs = try a.alloc(?host.Output, units.len);
    @memset(outputs, null);
    const all_selected = try a.alloc(bool, units.len);
    @memset(all_selected, true);
    const all_build: Build = .{
        .goal = .speed,
        .profile = .dev,
        .target_units = try targetReachable(a, units, all_selected),
    };

    // Pure build-dep, proc-macro's own script, and proc-macro dep all stay on default `.build`.
    for ([_]S{ "bdep", "mac", "mac-dep" }) |pkg_name| {
        const idx = findScript(units, pkg_name);
        const def = try store.imageBy(a, units, idx, @splat(3), outputs, @splat(5), .{});
        const spd = try store.imageBy(a, units, idx, @splat(3), outputs, @splat(5), all_build);
        try t.expectEqual(def.run, spd.run);
        try t.expectEqual(.@"0", spd.runtime.opt_level);
        try t.expect(spd.runtime.effective_cfg == null);
    }

    // Shared library (deduplicated with `host = true`) gets `.speed` when target `app` is selected,
    // and stays `.build` when only host units are selected (unselected target consumer).
    const shared_idx = findScript(units, "shared");
    const shared_selected = try store.imageBy(a, units, shared_idx, @splat(4), outputs, @splat(5), all_build);
    try t.expectEqual(.@"3", shared_selected.runtime.opt_level);
    try t.expectEqual(.release, shared_selected.runtime.profile);
    try t.expect(!shared_selected.runtime.debug_info);

    const only_host = try a.alloc(bool, units.len);
    for (units, only_host) |u, *sel| sel.* = u.host;
    const shared_unselected = try store.imageBy(a, units, shared_idx, @splat(4), outputs, @splat(5), .{
        .goal = .speed,
        .profile = .dev,
        .target_units = try targetReachable(a, units, only_host),
    });
    try t.expectEqual(.@"0", shared_unselected.runtime.opt_level);
    try t.expect(shared_unselected.runtime.effective_cfg == null);

    // Cross-compilation: target script gets target triple's effective cfg (panic="abort"), host-only stays `.build`.
    const cross_units = try @import("../package/units.zig").emit(a, &nodes, .{
        .host = "aarch64-apple-darwin",
        .target = "x86_64-unknown-linux-musl",
        .profile = .optimized,
    });
    const cross_outputs = try a.alloc(?host.Output, cross_units.len);
    @memset(cross_outputs, null);
    const cross_build: Build = .{
        .goal = .speed,
        .profile = .optimized,
        .target_units = try targetReachable(a, cross_units, null),
    };
    const cross_app = findScript(cross_units, "app");
    const cross_img = try store.imageBy(a, cross_units, cross_app, @splat(6), cross_outputs, @splat(5), cross_build);
    const cross_env = try environment.ofScript(a, cross_units[cross_app], cross_img.runtime, &.{});
    try t.expectEqualStrings("3", envVal(cross_env, "OPT_LEVEL").?);
    try t.expectEqualStrings("release", envVal(cross_env, "PROFILE").?);
    try t.expectEqualStrings("false", envVal(cross_env, "DEBUG").?);
    try t.expectEqualStrings("x86_64", envVal(cross_env, "CARGO_CFG_TARGET_ARCH").?);
    try t.expectEqualStrings("abort", envVal(cross_env, "CARGO_CFG_PANIC").?);

    const cross_bdep = findScript(cross_units, "bdep");
    const cross_host_img = try store.imageBy(
        a,
        cross_units,
        cross_bdep,
        @splat(7),
        cross_outputs,
        @splat(5),
        cross_build,
    );
    const cross_host_env = try environment.ofScript(a, cross_units[cross_bdep], cross_host_img.runtime, &.{});
    try t.expectEqualStrings("0", envVal(cross_host_env, "OPT_LEVEL").?);
    try t.expectEqualStrings("aarch64", envVal(cross_host_env, "CARGO_CFG_TARGET_ARCH").?);
    try t.expectEqualStrings("unwind", envVal(cross_host_env, "CARGO_CFG_PANIC").?);
}
