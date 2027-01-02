//! One arena per plan. Unit numbers include build scripts and unrelated
//! targets, so assign dense crate numbers only as dependencies become ready.
const std = @import("std");
const dense = @import("../store/dense.zig");
const names = @import("names/crate.zig");
const paths = @import("paths.zig");
const files = @import("names/files.zig");
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const now = @import("../accel/platform.zig").now;
const cfg = @import("names/cfg.zig");
const graph = @import("package/mod.zig");
const Unit = graph.Unit;
const manifest = @import("package/manifest.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const Crate = names.Crate;
const Read = @import("names/modules.zig").Read;
const Lane = @import("scratch.zig").Lane;

/// Of the source that `pinned` is, by its own `DIGEST`. `release library` makes it.
const library_digest = @import("../store/pins.zig").library_digest;
const builtin = @import("names/builtin.zig");
const host = @import("host/mod.zig");
const ArrayList = std.ArrayList;
const crypto = std.crypto;
const fs = std.fs;
const mem = std.mem;

pub fn pinned(a: A) !Str {
    const home = @import("../fast/os_fast.zig").home() orelse return error.MissingHome;
    return fs.path.join(a, &.{ home, ".blaze", "library", library_digest, "library" });
}

/// The library's own record of the Rust commit it is. Panics name its files under it, as rustc's do.
fn upstreamCommit(record: Str) !Str {
    var lines = mem.splitScalar(u8, record, '\n');
    while (lines.next()) |line| {
        const hash = mem.cutPrefix(u8, mem.trimEnd(u8, line, "\r"), "commit ") orelse continue;
        if (hash.len != 40) break;
        for (hash) |c| if (!std.ascii.isHex(c)) return error.InvalidLibraryRecord;
        return hash;
    }
    return error.InvalidLibraryRecord;
}

/// What a package in `dir` is judged by: its library, or its programs where it has none.
pub fn mainUnits(a: A, units: []const graph.Unit, dir: []const u8) ![]const usize {
    var programs: ArrayList(usize) = .empty;
    for (units, 0..) |u, i| {
        if (!u.harness and mem.eql(u8, u.package.dir, dir)) switch (u.target.kind) {
            .lib, .proc_macro => return a.dupe(usize, &.{i}),
            .bin => try programs.append(a, i),
            .build, .@"test" => {},
        };
    }
    if (programs.items.len == 0) return error.NoTargets;
    return programs.items;
}

// Outputs reviewed against the exact bytes of a script and of the files it includes.
// Scoring still reports a missing output. Compilation requires the host.
pub const ScriptFacts = struct {
    digest: [64]u8,
    includes: []const struct { path: Str, digest: [64]u8 } = &.{},
    /// The review covers no other architecture. Empty covers all.
    archs: []const Str = &.{},
    cfgs: []const Str = &.{},
    /// Set where the script's environment has the input.
    when: []const struct { input: Str, cfg: Str } = &.{},
    forward: []const struct { input: Str, output: Str } = &.{},

    const reviewed = [_]ScriptFacts{
        .{
            .digest = "f5510c905e126f1de772d73c02cacb7a5ed0a485a22fb99f395593b16a9de8b2".*,
            .cfgs = &.{"backtrace_in_libstd"},
            .forward = &.{.{ .input = "CARGO_CFG_TARGET_ARCH", .output = "STD_ENV_ARCH" }},
        },
        // compiler_builtins. `optimizations_enabled` is left out: the plan has no optimization level.
        .{
            .digest = "f4d089d2d5446010b91493ccf993c13bc397f407021180340d6196f3a89eb485".*,
            .includes = &.{.{
                .path = "../libm/configure.rs",
                .digest = "20b2cd78bef3ab90b5768bae961d8ba5e8ebfaf2c5ae930d15a5cd38ccab63aa".*,
            }},
            .archs = &.{ "aarch64", "x86_64" },
            .cfgs = &.{ "intrinsics_enabled", "mem_unaligned" },
            .when = &.{
                .{ .input = "CARGO_CFG_TARGET_HAS_RELIABLE_F16", .cfg = "f16_enabled" },
                .{ .input = "CARGO_CFG_TARGET_HAS_RELIABLE_F128", .cfg = "f128_enabled" },
            },
        },
        // test. The script asks `rustc -vV` for a nightly, which `probe.zig` answers. Without it libtest refuses `--format
        // json`.
        .{
            .digest = "c56938a38c5edcd4c4e5e2e5eb64276341cab040d66de43042e57099bc44999d".*,
            .cfgs = &.{"enable_unstable_features"},
        },
    };

    fn matches(source: Str, digest: [64]u8) bool {
        var hash: [32]u8 = undefined;
        crypto.hash.sha2.Sha256.hash(source, &hash, .{});
        return mem.eql(u8, &std.fmt.bytesToHex(hash, .lower), &digest);
    }

    fn input(script: Unit, name: Str) ?Str {
        for (script.run_env) |v| if (mem.eql(u8, v.name, name)) return v.value;
        return null;
    }

    pub fn apply(facts: ScriptFacts, a: A, unit: *Unit, script: Unit, read: Read) !void {
        if (!matches(try read(a, script.root), facts.digest)) return;
        for (facts.includes) |file| {
            const path = try paths.slashed(
                a,
                try fs.path.resolve(a, &.{ fs.path.dirname(script.root) orelse ".", file.path }),
            );
            if (!matches(try read(a, path), file.digest)) return;
        }
        if (facts.archs.len != 0) {
            const arch = input(script, "CARGO_CFG_TARGET_ARCH") orelse return error.MissingBuildScriptInput;
            for (facts.archs) |known| {
                if (mem.eql(u8, arch, known)) break;
            } else return;
        }
        const Env = std.meta.Child(@TypeOf(unit.env));
        var env: ArrayList(Env) = .empty;
        try env.appendSlice(a, unit.env);
        for (facts.forward) |f| {
            try env.append(a, .{
                .name = f.output,
                .value = input(script, f.input) orelse return error.MissingBuildScriptInput,
            });
        }
        unit.env = env.items;
        var cfgs: ArrayList(Str) = .empty;
        try cfgs.appendSlice(a, unit.cfgs);
        try cfgs.appendSlice(a, facts.cfgs);
        for (facts.when) |w| if (input(script, w.input) != null) try cfgs.append(a, w.cfg);
        unit.cfgs = cfgs.items;
    }
};

/// What a crate is built from, as a digest.
pub const Key = [16]u8;

/// A host and a dynamically loaded library can compare this without running a
/// compiler probe. Include the target ABI even when the compiler cross-compiles.
fn compilerAbi(triple: Str) [16]u8 {
    const sources = @import("sources");
    var h = crypto.hash.Blake3.init(.{});
    for ([_]Str{
        &sources.names, &sources.library, &sources.checked, &sources.contracts, &sources.graphs,
        &sources.code,  &sources.native,  library_digest,   sources.version,    "\x00",
        triple,
    }) |part| {
        h.update(part);
    }
    var id: [8]u8 = undefined;
    h.final(&id);
    return std.fmt.bytesToHex(id, .lower);
}

test "rust.front what a manifest says of a lint is part of a crate's key" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lints = [_]@import("package/model.zig").Lints{ .unsaid, .{ .ruled = .initFill(.allowed) } };
    var keys: [lints.len][2]Key = undefined;
    for (lints, &keys, 0..) |given, *pair, i| {
        const unit: Unit = .{
            .package = .{ .name = "a", .version = "1.0.0", .lints = given },
            .target = .{ .kind = .lib, .name = "a", .path = "lib.rs" },
            .crate_name = "a",
            .root = "lib.rs",
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = &.{},
            .build_script = null,
            .host = false,
            .harness = false,
        };
        const plan = try Plan.init(a, &.{unit}, &.{0});
        pair.* = .{ (try plan.keys(a))[0], (try plan.asked(a))[0] };
        for (keys[0..i]) |other| {
            for (other, pair) |old, new| try std.testing.expect(!mem.eql(u8, &old, &new));
        }
    }
}

test "rust.front compiler ABI is constant, reserved and part of reuse" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixture = struct {
        fn read(_: A, _: Str) !Str {
            return
            \\#[rustc_builtin_macro(env)] macro_rules! value {()=>{}}
            \\#[rustc_builtin_macro(compile_error)] macro_rules! report {()=>{}}
            \\report!(value!("BLAZE_COMPILER_ABI"));
            ;
        }
    };
    var units = [_]Unit{.{
        .package = .{ .name = "sample", .version = "1.0.0" },
        .target = .{ .kind = .lib, .name = "sample", .path = "lib.rs" },
        .crate_name = "sample",
        .root = "lib.rs",
        .edition = .rust2024,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{.{ .name = "BLAZE_COMPILER_ABI", .value = "spoof" }},
        .run_env = &.{},
        .dependencies = &.{},
        .build_script = null,
        .host = false,
        .harness = false,
    }};
    var first: ?Key = null;
    for ([_]Str{ "aarch64-apple-darwin", "x86_64-apple-darwin" }) |triple| {
        units[0].triple = triple;
        var plan = try Plan.init(a, &units, &.{0});
        const key = (try plan.keys(a))[0];
        if (first) |prior| try t.expect(!mem.eql(u8, &prior, &key));
        first = key;
        var s = try Names.init(a, &.{});
        defer s.lane.deinit();
        const crate = (try plan.next(&s, fixture.read)).?;
        try t.expectEqual(1, crate.faults().len);
        try t.expectEqualStrings(&compilerAbi(triple), crate.faults()[0].text);
    }
}

/// The names of a crate, and the features that it uses without asking for them.
fn checked(a: A, options: names.Options, triple: Str) !Crate {
    var c = try resolved(a, options, triple);
    // What stands on no library is one itself: `core`, or a test's file with lang items of its own.
    if (options.libraries.len == 0) return c;
    const lane = options.lane.?;
    defer lane.work.reset(0);
    try @import("names/gates.zig").check(lane.work.allocator(), &c);
    return c;
}

fn resolved(a: A, options: names.Options, triple: Str) !Crate {
    var o = options;
    const env = try a.alloc(builtin.Env, o.env.len + 1);
    // env! reads the first match. A script cannot override the compiler.
    env[0] = .{ .key = "BLAZE_COMPILER_ABI", .value = try a.dupe(u8, &compilerAbi(triple)) };
    @memcpy(env[1..], o.env);
    o.env = env;
    return names.build(a, o);
}

/// Crates in the order of their numbers. `Above` has what asks about them: `Database`, `Global`, `Shared` and `queries`.
/// This file names none of it, so that an edit there does not touch the names of the library.
pub fn Front(comptime Above: type) type {
    return struct {
        const Self = @This();
        pub const queries = Above.queries;

        a: A,
        symbols: *names.Symbols,
        libraries: []const *const Crate,
        crates: ArrayList(*const Crate) = .empty,
        global: ?*Above.Global = null,
        common: ?Above.Shared = null,
        base: ?*Above.Database = null,
        /// Null: what asks about bodies goes to `mono.above`.
        above: ?*const Above.Above = null,
        lane: Lane,
        /// The system that the library is for, and so every crate here. Empty in tests that have no library.
        triple: Str = "",

        pub fn init(a: A, libraries: []const *const Crate) !Self {
            const symbols = if (libraries.len != 0) libraries[0].symbols else blk: {
                const s = try a.create(names.Symbols);
                try s.init(a);
                break :blk s;
            };
            for (libraries, 0..) |lib, i| {
                if (@backingInt(lib.options.id) != i or lib.symbols != symbols) return error.InvalidLibraryOrder;
            }
            var s: Self = .{ .a = a, .symbols = symbols, .libraries = libraries, .lane = .init(a) };
            try s.crates.appendSlice(a, libraries);
            return s;
        }

        /// The crates that can hand a crate its prelude: those given to the session, and the ones among
        /// its own dependencies.
        pub fn preludes(s: *const Self, deps: []const names.Dependency) ![]const *const Crate {
            var out: ArrayList(*const Crate) = .empty;
            try out.appendSlice(s.a, s.libraries);
            const given = out.items.len;
            for (deps) |dep| {
                const c = dep.crate;
                next: for (c.options.libraries) |lib| {
                    for (out.items) |old| if (old == lib) continue :next;
                    try out.append(s.a, lib);
                }
                if (c.table.prelude) |prelude| {
                    if (prelude.owner() == c.options.id) {
                        if (mem.findScalar(*const Crate, out.items, c) == null) try out.append(s.a, c);
                    }
                }
            }
            mem.sortUnstable(*const Crate, out.items[given..], {}, struct {
                fn before(_: void, x: *const Crate, y: *const Crate) bool {
                    return @backingInt(x.options.id) < @backingInt(y.options.id);
                }
            }.before);
            return out.items;
        }

        pub fn add(s: *Self, options: names.Options) !*const Crate {
            return s.addFor(options, s.triple, checked);
        }

        /// A probe judges gates alongside bodies, since a gap in either can outweigh a rejection.
        pub fn addProbe(s: *Self, options: names.Options) !*const Crate {
            return s.addFor(options, s.triple, resolved);
        }

        fn addFor(s: *Self, options: names.Options, triple: Str, comptime build: anytype) !*const Crate {
            if (options.symbols != s.symbols or @backingInt(options.id) != s.crates.items.len) {
                return error.InvalidCrateOrder;
            }
            const c = try s.a.create(Crate);
            var o = options;
            o.lane = &s.lane;
            c.* = try build(s.a, o, triple);
            try s.crates.append(s.a, c);
            return c;
        }

        pub fn vendored(a: A, io: std.Io, base: Str, aggregate: Str, o: graph.Options, read: Read) ![]const Unit {
            const src = try fs.path.join(a, &.{ base, "vendor" });
            var cache: graph.Cache = .{ .until = null, .a = a, .io = io, .src_dir = src, .index_dir = src };
            var dir = try std.Io.Dir.cwd().openDir(io, src, .{ .iterate = true });
            defer dir.close(io);
            var it = dir.iterate();
            const Record = @import("package/index.zig").Record;
            while (try it.next(io)) |entry| {
                if (entry.kind != .directory) continue;
                const root = try fs.path.join(a, &.{ src, entry.name });
                const doc = try read(a, try fs.path.join(a, &.{ root, "Cargo.toml" }));
                const pkg = (try manifest.parse(a, doc)).package;
                const slot = try cache.headers.getOrPut(a, pkg.name);
                if (slot.found_existing) return error.MultipleVendoredVersions;
                const list = try a.alloc(Record, 1);
                list[0] = .{
                    .version = try @import("package/semver.zig").Version.parse(pkg.version),
                    .text = pkg.version,
                    .line = doc,
                    .yanked = false,
                };
                slot.value_ptr.* = list;
            }
            // Its one default feature is the panic runtime that unwinds. A target that aborts has it too, because
            // macros and build scripts unwind there. Each program takes one of the two: `mono/dispatch.zig`.
            var opts = o;
            opts.default_features = true;
            // As in the library that rustc ships. Its debug assertions are not for the programs that use it, and
            // without the feature a panic does not name RUST_BACKTRACE.
            opts.profile = .release;
            if (o.features.len == 0) {
                opts.features = if (mem.find(u8, o.target, "-windows-") == null) &.{"backtrace"} else &.{
                    "backtrace",
                    // Each import then names its DLL, so that nothing needs the import libraries of an SDK.
                    "windows_raw_dylib",
                };
            }
            return graph.plan(a, &cache, aggregate, opts);
        }

        pub fn sysroot(a: A, io: std.Io, base: Str, o: graph.Options, read: Read) !Plan {
            const aggregate = try fs.path.join(a, &.{ base, "sysroot" });
            const units = try Self.vendored(a, io, base, aggregate, o, read);
            var plan = try Plan.init(a, units, try mainUnits(a, units, aggregate));
            plan.reviewed = &ScriptFacts.reviewed;
            plan.printed = .{
                .dir = base,
                .as = try std.fmt.allocPrint(a, "/rustc/{s}/library", .{try upstreamCommit(try read(
                    a,
                    try fs.path.join(a, &.{ base, "UPSTREAM" }),
                ))}),
            };
            return plan;
        }
    };
}

/// For names alone.
pub const Names = Front(struct {
    pub const Database = void;
    pub const Global = void;
    pub const Shared = void;
    pub const Above = void;
    pub const queries = {};
});

pub const Plan = struct {
    units: []const Unit,
    /// The library method check applies only to the requested packages.
    rust_version: ?[3]u16 = null,
    needed: []bool,
    built: []?*const Crate,
    /// How long each crate took one thread, where `all` built it.
    ns: []u64,
    /// 0 where `all` built it: threads share the files of a crate, so nobody knows.
    instructions: []u64,
    cursor: usize = 0,
    scripts: []const ?host.Output = &.{},
    /// By unit: why a script was refused.
    why: []const Str = &.{},
    /// Runs the procedural macros that crates call. Without it each call is a gap.
    macros: ?*const host.expander.Macros = null,
    // The ladder goes on without a script's output, and reports that crate as blocked.
    scoring: bool = false,
    reviewed: []const ScriptFacts = &.{},
    printed: ?names.Printed = null,
    /// By unit: the source that stands here for a macro crate of another system. See `half`.
    faces: []const ?Str = &.{},
    /// Whether a later check wants to put an edited body into the crates; see `names/splice.zig`.
    again: bool = false,
    /// See `Options.shown` of a crate.
    shown: @FieldType(names.Options, "shown") = .read,

    /// Builds the `roots` and all that they depend on.
    pub fn init(a: A, units: []const Unit, roots: []const usize) !Plan {
        if (roots.len == 0) return error.InvalidBuildOrder;
        const end = mem.max(usize, roots);
        if (end >= units.len) return error.InvalidBuildOrder;
        const need = try a.alloc(bool, end + 1);
        @memset(need, false);
        for (roots) |root| need[root] = true;
        var n = need.len;
        while (n != 0) {
            n -= 1;
            if (!need[n]) continue;
            for (units[n].dependencies) |dep| {
                if (dep.unit >= n) return error.InvalidBuildOrder;
                need[dep.unit] = true;
            }
        }
        const built = try a.alloc(?*const Crate, need.len);
        @memset(built, null);
        const ns = try a.alloc(u64, need.len);
        @memset(ns, 0);
        const instructions = try a.dupe(u64, ns);
        return .{ .units = units[0..need.len], .needed = need, .built = built, .ns = ns, .instructions = instructions };
    }

    pub fn prepareHost(p: *Plan, a: A, cache: *host.Cache, images: []const ?host.Image) !void {
        if (p.cursor != 0) return error.HostPlanAlreadyStarted;
        p.scripts = try cache.execute(a, p.units, p.needed, images);
    }

    /// Whether some crates are for another system than `triple`.
    pub fn mixed(p: *const Plan, triple: Str) bool {
        for (p.units, p.needed) |u, needed| if (needed and !mem.eql(u8, u.triple, triple)) return true;
        return false;
    }

    /// The part for `triple`. A lang item, an impl and a layout are those of one system, so a session has one, and
    /// the crates that only build scripts and macros use are in another. All that crosses is a macro crate, which
    /// stands here as `faces` has it: without its dependencies. Units keep their numbers.
    pub fn half(p: *const Plan, a: A, triple: Str, faces: []const ?Str) !Plan {
        if (p.cursor != 0 or p.faces.len != 0) return error.PlanAlreadyStarted;
        const units = try a.dupe(Unit, p.units);
        var out = p.*;
        out.units = units;
        out.needed = try a.alloc(bool, units.len);
        @memset(out.needed, false);
        out.built = try a.dupe(?*const Crate, p.built);
        out.ns = try a.dupe(u64, p.ns);
        out.instructions = try a.dupe(u64, p.instructions);
        out.faces = faces;
        for (p.units, p.needed, 0..) |u, needed, i| {
            if (!needed or !mem.eql(u8, u.triple, triple)) continue;
            out.needed[i] = true;
            for (u.dependencies) |dep| {
                const other = &units[dep.unit];
                if (mem.eql(u8, other.triple, triple)) continue;
                if (other.target.kind != .proc_macro) return error.UnitOfAnotherSystem;
                if (dep.unit >= faces.len or faces[dep.unit] == null) return error.MacroCrateWithoutFace;
                other.triple = triple;
                other.dependencies = &.{};
                out.needed[dep.unit] = true;
            }
        }
        return out;
    }

    /// The macro crates that a unit for `triple` uses and that are for another system.
    pub fn crossing(p: *const Plan, a: A, triple: Str) ![]const usize {
        var out: std.AutoArrayHashMapUnmanaged(usize, void) = .empty;
        for (p.units, p.needed) |u, needed| {
            if (!needed or !mem.eql(u8, u.triple, triple)) continue;
            for (u.dependencies) |dep| if (!mem.eql(u8, p.units[dep.unit].triple, triple)) try out.put(a, dep.unit, {});
        }
        return out.keys();
    }

    pub fn missingOutput(p: *const Plan, index: usize) bool {
        const script = p.units[index].build_script orelse return false;
        return script >= p.scripts.len or p.scripts[script] == null;
    }

    pub fn next(p: *Plan, s: anytype, read: Read) !?*const Crate {
        while (p.cursor < p.units.len and !p.needed[p.cursor]) p.cursor += 1;
        if (p.cursor == p.units.len) return null;
        const c = p.built[p.cursor] orelse blk: {
            const c = try s.addFor(
                try p.options(s, p.cursor, s.crates.items.len, read),
                p.units[p.cursor].triple,
                checked,
            );
            p.built[p.cursor] = c;
            break :blk c;
        };
        p.cursor += 1;
        return c;
    }

    /// By unit: its sources by their path, its configuration, what its script printed and the same of all that it
    /// depends on. Equal keys build equal crates, so who keeps an expanded crate, or an answer about all of one, needs
    /// these.
    pub fn keys(p: *const Plan, a: A) ![]const Key {
        return p.digests(a, .exact);
    }

    /// The same without absolute worktree paths, environment variables or what the scripts printed, so another
    /// worktree or an edit that lets a script print something else shares stored answers, and compares the expanded
    /// crates: see `names/settings.zig`.
    pub fn asked(p: *const Plan, a: A) ![]const Key {
        return p.digests(a, .portable);
    }

    /// A unit's root path stripped of its worktree or package directory prefix so two checkouts of the same project
    /// hash to the same key.
    pub fn portableRoot(p: *const Plan, u: Unit) Str {
        if (p.printed) |shown| if (paths.below(shown.dir, u.root)) |rel| return rel;
        if (u.package.workspace) |ws| if (paths.below(ws, u.root)) |rel| return rel;
        if (paths.below(u.package.dir, u.root)) |rel| return rel;
        return u.root;
    }

    fn portableDir(p: *const Plan, u: Unit) Str {
        if (u.package.workspace) |ws| {
            if (mem.eql(u8, ws, u.package.dir)) return "";
            if (paths.below(ws, u.package.dir)) |rel| return rel;
        }
        if (p.printed) |shown| {
            if (mem.eql(u8, shown.dir, u.package.dir)) return "";
            if (paths.below(shown.dir, u.package.dir)) |rel| return rel;
        }
        return "";
    }

    const DigestMode = enum { exact, portable };

    fn digests(p: *const Plan, a: A, comptime mode: DigestMode) ![]const Key {
        const out = try a.alloc(Key, p.units.len);
        for (p.units, p.needed, out, 0..) |u, need, *key, i| {
            if (!need) {
                key.* = @splat(0);
                continue;
            }
            var h = crypto.hash.Blake3.init(.{});
            h.update(&.{@intFromBool(u.harness)});
            h.update(&compilerAbi(u.triple));
            const put = struct {
                fn text(to: *crypto.hash.Blake3, s: Str) void {
                    number(to, s.len);
                    to.update(s);
                }

                fn number(to: *crypto.hash.Blake3, n: u64) void {
                    to.update(dense.one(&mem.nativeToLittle(u64, n)));
                }
            };
            if (mode == .exact) {
                for ([_]Str{ u.package.dir, u.root, u.crate_name, u.edition.name(), @tagName(u.target.kind) }) |s| {
                    put.text(&h, s);
                }
            } else {
                for ([_]Str{
                    u.package.name,
                    u.package.version,
                    p.portableDir(u),
                    p.portableRoot(u),
                    u.crate_name,
                    u.edition.name(),
                    @tagName(u.target.kind),
                }) |s| {
                    put.text(&h, s);
                }
                h.update(&.{@intFromBool(u.package.checksum != null)});
                if (u.package.checksum) |sum| h.update(&sum);
            }
            put.number(&h, u.package.limit.bits);
            put.number(&h, u.package.lints.code());
            if (mode == .exact) {
                // What a crate may name decides whether it has a fault.
                put.text(&h, u.package.workspace orelse "");
            } else {
                h.update(&.{@intFromBool(u.package.workspace != null)});
            }
            if (u.primary) {
                if (p.rust_version) |v| {
                    put.text(&h, "--rust-version");
                    for (v) |number| put.number(&h, number);
                }
            }
            for ([_][]const Str{ u.features, u.cfgs }) |list| {
                put.number(&h, list.len);
                for (list) |s| put.text(&h, s);
            }
            if (mode == .exact) {
                put.number(&h, u.env.len);
                for (u.env) |v| {
                    put.text(&h, v.name);
                    put.text(&h, v.value);
                }
            }
            put.number(&h, if (u.build_script == null) 0 else if (p.missingOutput(i)) 1 else 2);
            if (mode == .exact) {
                if (u.build_script) |script| {
                    if (!p.missingOutput(i)) {
                        h.update(&p.scripts[script].?.digest);
                        put.text(&h, p.scripts[script].?.out_dir);
                    }
                }
            }
            put.number(&h, u.dependencies.len);
            for (u.dependencies) |dep| {
                if (dep.unit >= i) return error.InvalidBuildOrder;
                put.text(&h, dep.extern_name);
                h.update(&out[dep.unit]);
            }
            h.final(key);
        }
        return out;
    }

    /// Builds the unit with everything it keeps in `a`, for `place`. Its dependencies have places.
    pub fn apart(p: *Plan, s: anytype, a: A, index: usize, id: usize, read: Read) !*const Crate {
        var o = try p.options(s, index, id, read);
        const deps = try a.dupe(names.Dependency, o.deps);
        for (deps) |*dep| dep.name = try a.dupe(u8, dep.name);
        const env = try a.dupe(builtin.Env, o.env);
        for (env) |*v| v.* = .{ .key = try a.dupe(u8, v.key), .value = try a.dupe(u8, v.value) };
        const values = try a.dupe(cfg.Value, o.cfg.values);
        for (values) |*v| v.* = .{ .key = try a.dupe(u8, v.key), .value = try a.dupe(u8, v.value) };
        o.deps = deps;
        o.env = env;
        o.libraries = try a.dupe(*const Crate, o.libraries);
        o.file = try a.dupe(u8, o.file);
        o.name = try a.dupe(u8, o.name);
        o.cfg = .{ .flags = try texts(a, o.cfg.flags), .values = values, .features = try texts(a, o.cfg.features) };
        o.lane = &s.lane;
        const c = try a.create(Crate);
        c.* = try checked(a, o, p.units[index].triple);
        // It is the plan's.
        c.unkeyed.expander = null;
        c.unkeyed.lane = null;
        return c;
    }

    fn texts(a: A, list: []const Str) ![]const Str {
        const out = try a.dupe(Str, list);
        for (out) |*s| s.* = try a.dupe(u8, s.*);
        return out;
    }

    /// Gives the unit a crate that is built, under the number that it was built with. `none` fills the numbers
    /// between.
    pub fn place(p: *Plan, s: anytype, index: usize, id: usize, c: *const Crate, none: *const Crate) !void {
        if (id < s.libraries.len or @backingInt(c.options.id) != id) return error.InvalidCrateOrder;
        const len = s.crates.items.len;
        if (id >= len) try s.crates.appendNTimes(s.a, none, id + 1 - len);
        const slot = &s.crates.items[id];
        if (slot.* != none and slot.* != c) return error.InvalidCrateOrder;
        slot.* = c;
        p.built[index] = c;
    }

    /// What `next` builds one by one, on every thread of the pool. Numbers follow the plan, not the order in which
    /// crates finish. `source.enter()` prepares a thread for `read`. `part` marks the units to build: all, or some with
    /// everything that they depend on.
    pub fn all(p: *Plan, s: anytype, pool: *WorkPool, read: Read, source: anytype, part: ?[]const bool) !void {
        const a = s.a;
        const base = s.crates.items.len;
        const n = p.units.len;
        const Shared = struct {
            plan: *Plan,
            session: @TypeOf(s),
            read: Read,
            source: @TypeOf(source),
            queue: files.Queue,
            base: usize,
            /// By unit: its place among the needed ones, and the dependencies it still waits for.
            rank: []usize,
            waits: []std.atomic.Value(u32),
            /// By unit: the units that depend on it.
            users: []ArrayList(u32),
            errors: []?anyerror,

            fn work(x: *@This(), _: usize, _: *@import("../fast/work_pool.zig").WorkerCtx) void {
                defer x.source.leave();
                var lane: Lane = .init(x.session.lane.scratch.child);
                defer lane.deinit();
                while (x.queue.next()) |job| switch (job) {
                    .file => |f| {
                        x.source.enter(f.files.unit);
                        f.run(&lane.scratch);
                    },
                    .crate => |unit| x.build(unit, &lane) catch |err| {
                        x.errors[unit] = err;
                        x.queue.finish(null) catch unreachable;
                    },
                };
            }

            fn build(x: *@This(), unit: u32, lane: *Lane) !void {
                const start = now();
                const id = x.base + x.rank[unit];
                x.source.enter(unit);
                var o = try x.plan.options(x.session, unit, id, x.read);
                o.lane = lane;
                o.queue = &x.queue;
                o.unit = unit;
                const c = try x.session.a.create(Crate);
                c.* = try checked(x.session.a, o, x.plan.units[unit].triple);
                x.plan.built[unit] = c;
                x.plan.ns[unit] = now() - start;
                x.session.crates.items[id] = c;
                const top = lane.scratch.mark();
                defer lane.scratch.rewind(top);
                var ready: ArrayList(u32) = .empty;
                for (x.users[unit].items) |user| {
                    if (x.waits[user].fetchSub(1, .acq_rel) == 1) try ready.append(lane.scratch.allocator(), user);
                }
                try x.queue.finish(ready.items);
            }
        };
        var x: Shared = .{
            .plan = p,
            .session = s,
            .read = read,
            .source = source,
            .queue = .{ .a = a, .left = 0 },
            .base = base,
            .rank = try a.alloc(usize, n),
            .waits = try a.alloc(std.atomic.Value(u32), n),
            .users = try a.alloc(ArrayList(u32), n),
            .errors = try a.alloc(?anyerror, n),
        };
        @memset(x.errors, null);
        @memset(x.users, .empty);
        if (p.cursor != 0) return error.PlanAlreadyStarted;
        for (p.units, p.needed, 0..) |unit, need, i| {
            if (!need or p.built[i] != null) continue;
            if (part) |marked| if (!marked[i]) continue;
            x.rank[i] = x.queue.left;
            x.queue.left += 1;
            var waits: u32 = 0;
            for (unit.dependencies) |dep| {
                if (dep.unit >= i) return error.InvalidBuildOrder;
                if (p.built[dep.unit] != null) continue;
                if (part) |marked| if (!marked[dep.unit]) return error.InvalidBuildOrder;
                try x.users[dep.unit].append(a, @intCast(i));
                waits += 1;
            }
            x.waits[i] = .init(waits);
            if (waits == 0) try x.queue.crates.append(a, @intCast(i));
        }
        const total = x.queue.left;
        if (total == 0) return;
        try s.crates.ensureUnusedCapacity(a, total);
        s.crates.items.len += total;
        errdefer s.crates.items.len = base;
        pool.parallelFor(pool.threadCount(), &x, Shared.work);
        for (x.errors) |e| if (e) |err| return err;
    }

    /// Gives `u`, which is unit `index`, what its build script left.
    fn scripted(p: *const Plan, a: A, u: *Unit, index: usize) !?host.Output {
        const script = u.build_script orelse return null;
        if (script >= index or p.units[script].target.kind != .build) return error.InvalidBuildOrder;
        const output = (if (script < p.scripts.len) p.scripts[script] else null) orelse
            return if (p.scoring) null else error.MissingBuildScriptOutput;
        u.* = try output.apply(a, u.*);
        return output;
    }

    fn expander(
        p: *const Plan,
        a: A,
        built: []const ?*const Crate,
        index: usize,
        u: Unit,
        given: ?host.Output,
    ) !?@import("names/proc.zig").Expander {
        return if (p.macros) |m| try m.expander(a, p.units, built, index, u.env, given) else null;
    }

    /// Answers the macro calls of unit `index` as when the unit is read. `built` has all that it depends on.
    pub fn answering(
        p: *const Plan,
        a: A,
        built: []const ?*const Crate,
        index: usize,
    ) !?@import("names/proc.zig").Expander {
        var u = p.units[index];
        const given = try p.scripted(a, &u, index);
        return p.expander(a, built, index, u, given);
    }

    /// Reads only what `index` depends on, so any thread can ask once those are built.
    fn options(p: *Plan, s: anytype, index: usize, id: usize, read: Read) !names.Options {
        var u = p.units[index];
        if (s.triple.len != 0 and !mem.eql(u8, s.triple, u.triple)) return error.UnitOfAnotherSystem;
        // A face has no code, so of its configuration only what its whole session agrees on counts.
        if (index < p.faces.len) if (p.faces[index]) |source| return .{
            .cfg = .{ .values = try s.a.dupe(
                cfg.Value,
                &.{.{ .key = "target_pointer_width", .value = try @import("package/cfg.zig").pointerWidth(u.triple) }},
            ) },
            .id = @fromBackingInt(@as(u32, @intCast(id))),
            .symbols = s.symbols,
            .file = u.root,
            .source = source,
            .printed = p.printed,
            .read = read,
            .edition = u.edition,
            .limit = u.package.limit,
            .name = u.crate_name,
            .proc_macro_target = u.target.kind == .proc_macro,
        };
        const given = try p.scripted(s.a, &u, index);
        if (given == null) {
            if (u.build_script) |script| for (p.reviewed) |facts| try facts.apply(s.a, &u, p.units[script], read);
        }
        const a = s.a;
        var deps: ArrayList(names.Dependency) = .empty;
        for (u.dependencies) |dep| {
            try deps.append(a, .{
                .name = dep.extern_name,
                .crate = p.built[dep.unit] orelse return error.InvalidBuildOrder,
            });
        }
        // Cargo passes `--extern proc_macro` for these targets, so 2018 paths need no
        // `extern crate`. Without that library, their uses are reported as unresolved.
        if (u.target.kind == .proc_macro) given: {
            for (deps.items) |dep| if (mem.eql(u8, dep.name, "proc_macro")) break :given;
            for (s.libraries) |lib| {
                if (mem.eql(u8, lib.options.name, "proc_macro")) {
                    try deps.append(a, .{ .name = "proc_macro", .crate = lib });
                    break;
                }
            }
        }
        var links: ArrayList(Str) = .empty;
        var link_dirs: ArrayList(Str) = .empty;
        if (given) |o| {
            for (o.ordered) |item| switch (item) {
                .link_lib => |text| try links.append(a, text),
                .link_search => |text| try link_dirs.append(a, text),
                .cfg, .env, .err, .metadata, .rerun_path, .rerun_env, .warning, .check_cfg, .link_arg => {},
            };
        }
        const env = try a.alloc(builtin.Env, u.env.len);
        for (env, u.env) |*out, v| out.* = .{ .key = v.name, .value = v.value };
        return .{
            .id = @fromBackingInt(@as(u32, @intCast(id))),
            .symbols = s.symbols,
            .again = p.again,
            .shown = p.shown,
            .libraries = try s.preludes(deps.items),
            .file = u.root,
            .printed = p.printed,
            .read = read,
            .edition = u.edition,
            .limit = u.package.limit,
            .program = u.target.kind != .lib and u.target.kind != .proc_macro and !u.harness,
            .rust_version = if (u.primary) p.rust_version else null,
            .cfg = try cfg.Set.fromFlags(a, u.cfgs, u.features),
            .deps = deps.items,
            .without = if (given) |o| o.without else &.{},
            .links = links.items,
            .link_dirs = link_dirs.items,
            .env = env,
            .expander = try p.expander(a, p.built, index, u, given),
            .name = u.crate_name,
            .proc_macro_target = u.target.kind == .proc_macro,
            .harness = u.harness,
            .published = u.package.checksum != null,
            .lints = u.package.lints,
        };
    }
};
