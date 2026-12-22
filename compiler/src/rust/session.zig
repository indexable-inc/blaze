//! One arena per plan. Unit numbers include build scripts and unrelated
//! targets, so assign dense crate numbers only as dependencies become ready.
const std = @import("std");
const names = @import("names/crate.zig");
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
pub const Database = @import("items/mod.zig").CrateDatabase;
const Global = @import("types/ty.zig").Global;
pub const Common = @import("mono/record.zig").Common;
const Read = @import("names/modules.zig").Read;
const Lane = @import("scratch.zig").Lane;

pub fn pinned(a: A) !Str {
    const home = std.mem.span(@import("../fast/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
    return std.fs.path.join(a, &.{ home, ".blaze", "library", "5767e5cf3bb939536b8df172852ff7f804eb02e929fe997db22cfc24338172e6", "library" });
}

/// The library's own record of the Rust commit it is. Panics name its files under it, as rustc's do.
fn upstreamCommit(record: Str) !Str {
    var lines = std.mem.splitScalar(u8, record, '\n');
    while (lines.next()) |line| {
        const hash = std.mem.cutPrefix(u8, std.mem.trimEnd(u8, line, "\r"), "commit ") orelse continue;
        if (hash.len != 40) break;
        for (hash) |c| if (!std.ascii.isHex(c)) return error.InvalidLibraryRecord;
        return hash;
    }
    return error.InvalidLibraryRecord;
}

/// What a package in `dir` is judged by: its library, or its programs where it has none.
pub fn mainUnits(a: A, units: []const graph.Unit, dir: []const u8) ![]const usize {
    var programs: std.ArrayList(usize) = .empty;
    for (units, 0..) |u, i| if (!u.harness and std.mem.eql(u8, u.package.dir, dir)) switch (u.target.kind) {
        .lib, .proc_macro => return a.dupe(usize, &.{i}),
        .bin => try programs.append(a, i),
        .build => {},
    };
    if (programs.items.len == 0) return error.NoTargets;
    return programs.items;
}

// Outputs reviewed against the exact bytes of a script and of the files it includes.
// Scoring still reports a missing output. Compilation requires the host.
const ScriptFacts = struct {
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
            .includes = &.{.{ .path = "../libm/configure.rs", .digest = "20b2cd78bef3ab90b5768bae961d8ba5e8ebfaf2c5ae930d15a5cd38ccab63aa".* }},
            .archs = &.{ "aarch64", "x86_64" },
            .cfgs = &.{ "intrinsics_enabled", "mem_unaligned" },
            .when = &.{
                .{ .input = "CARGO_CFG_TARGET_HAS_RELIABLE_F16", .cfg = "f16_enabled" },
                .{ .input = "CARGO_CFG_TARGET_HAS_RELIABLE_F128", .cfg = "f128_enabled" },
            },
        },
    };

    fn matches(source: Str, digest: [64]u8) bool {
        var hash: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(source, &hash, .{});
        return std.mem.eql(u8, &std.fmt.bytesToHex(hash, .lower), &digest);
    }
    fn input(script: Unit, name: Str) ?Str {
        for (script.run_env) |v| if (std.mem.eql(u8, v.name, name)) return v.value;
        return null;
    }

    fn apply(facts: ScriptFacts, a: A, unit: *Unit, script: Unit, read: Read) !void {
        if (!matches(try read(a, script.root), facts.digest)) return;
        for (facts.includes) |file| {
            const path = try @import("paths.zig").slashed(a, try std.fs.path.resolve(a, &.{ std.fs.path.dirname(script.root) orelse ".", file.path }));
            if (!matches(try read(a, path), file.digest)) return;
        }
        if (facts.archs.len != 0) {
            const arch = input(script, "CARGO_CFG_TARGET_ARCH") orelse return error.MissingBuildScriptInput;
            for (facts.archs) |known| {
                if (std.mem.eql(u8, arch, known)) break;
            } else return;
        }
        const Env = std.meta.Child(@TypeOf(unit.env));
        var env: std.ArrayList(Env) = .empty;
        try env.appendSlice(a, unit.env);
        for (facts.forward) |f| {
            try env.append(a, .{ .name = f.output, .value = input(script, f.input) orelse return error.MissingBuildScriptInput });
        }
        unit.env = env.items;
        var cfgs: std.ArrayList(Str) = .empty;
        try cfgs.appendSlice(a, unit.cfgs);
        try cfgs.appendSlice(a, facts.cfgs);
        for (facts.when) |w| if (input(script, w.input) != null) try cfgs.append(a, w.cfg);
        unit.cfgs = cfgs.items;
    }
};

/// What a crate is built from, as a digest.
pub const Key = [16]u8;
pub const most_crates = @import("items/mod.zig").most_crates;

pub const Session = struct {
    a: A,
    symbols: *names.Symbols,
    libraries: []const *const Crate,
    crates: std.ArrayList(*const Crate) = .empty,
    global: ?*Global = null,
    /// Terms and instances for the crates that keep their numbers. `own` are the numbers of the others.
    common: ?struct { of: *Common, own: Global.Numbers } = null,
    base: ?*Database = null,
    lane: Lane,

    pub fn init(a: A, libraries: []const *const Crate) !Session {
        const symbols = if (libraries.len != 0) libraries[0].symbols else blk: {
            const s = try a.create(names.Symbols);
            try s.init(a);
            break :blk s;
        };
        for (libraries, 0..) |lib, i| {
            if (@backingInt(lib.options.id) != i or lib.symbols != symbols) return error.InvalidLibraryOrder;
        }
        var s: Session = .{ .a = a, .symbols = symbols, .libraries = libraries, .lane = .init(a) };
        try s.crates.appendSlice(a, libraries);
        return s;
    }

    /// The crates that can hand a crate its prelude: those given to the session, and the ones among
    /// its own dependencies.
    pub fn preludes(s: *const Session, deps: []const names.Dependency) ![]const *const Crate {
        var out: std.ArrayList(*const Crate) = .empty;
        try out.appendSlice(s.a, s.libraries);
        const given = out.items.len;
        for (deps) |dep| {
            const c = dep.crate;
            next: for (c.options.libraries) |lib| {
                for (out.items) |old| if (old == lib) continue :next;
                try out.append(s.a, lib);
            }
            if (c.table.prelude) |prelude| if (prelude.owner() == c.options.id) {
                if (std.mem.findScalar(*const Crate, out.items, c) == null) try out.append(s.a, c);
            };
        }
        std.mem.sortUnstable(*const Crate, out.items[given..], {}, struct {
            fn before(_: void, x: *const Crate, y: *const Crate) bool {
                return @backingInt(x.options.id) < @backingInt(y.options.id);
            }
        }.before);
        return out.items;
    }

    pub fn add(s: *Session, options: names.Options) !*const Crate {
        if (options.symbols != s.symbols or @backingInt(options.id) != s.crates.items.len) return error.InvalidCrateOrder;
        const c = try s.a.create(Crate);
        var o = options;
        o.lane = &s.lane;
        c.* = try names.build(s.a, o);
        try s.crates.append(s.a, c);
        return c;
    }

    pub fn vendored(a: A, io: std.Io, base: Str, aggregate: Str, o: graph.Options, read: Read) ![]const Unit {
        const src = try std.fs.path.join(a, &.{ base, "vendor" });
        var cache: graph.Cache = .{ .a = a, .io = io, .src_dir = src, .index_dir = src };
        var dir = try std.Io.Dir.cwd().openDir(io, src, .{ .iterate = true });
        defer dir.close(io);
        var it = dir.iterate();
        const Record = @import("package/index.zig").Record;
        while (try it.next(io)) |entry| {
            if (entry.kind != .directory) continue;
            const root = try std.fs.path.join(a, &.{ src, entry.name });
            const doc = try read(a, try std.fs.path.join(a, &.{ root, "Cargo.toml" }));
            const pkg = (try manifest.parse(a, doc)).package;
            const slot = try cache.headers.getOrPut(a, pkg.name);
            if (slot.found_existing) return error.MultipleVendoredVersions;
            const list = try a.alloc(Record, 1);
            list[0] = .{ .version = try @import("package/semver.zig").Version.parse(pkg.version), .text = pkg.version, .line = doc, .yanked = false };
            slot.value_ptr.* = list;
        }
        // The library's one default feature is the panic runtime that unwinds. A program holds one runtime.
        var opts = o;
        opts.default_features = try @import("package/cfg.zig").panic(o.target, .target) == .unwind;
        // As in the library that rustc ships. Without it a panic does not name RUST_BACKTRACE.
        if (o.features.len == 0) opts.features = &.{"backtrace"};
        return graph.plan(a, &cache, aggregate, opts);
    }

    pub fn sysroot(a: A, io: std.Io, base: Str, o: graph.Options, read: Read) !Plan {
        const aggregate = try std.fs.path.join(a, &.{ base, "sysroot" });
        const units = try Session.vendored(a, io, base, aggregate, o, read);
        var plan = try Plan.init(a, units, try mainUnits(a, units, aggregate));
        plan.reviewed = &ScriptFacts.reviewed;
        plan.printed = .{ .dir = base, .as = try std.fmt.allocPrint(a, "/rustc/{s}/library", .{try upstreamCommit(try read(a, try std.fs.path.join(a, &.{ base, "UPSTREAM" })))}) };
        return plan;
    }

    pub fn queries(s: *Session, lanes: u32) !Database {
        // The front of the plan is built. A crate added later fills a new lane.
        s.lane.release();
        const counts = try s.a.alloc(usize, s.crates.items.len);
        for (s.crates.items, counts) |c, *count| {
            count.* = c.rows.len;
        }
        if (s.global == null) {
            const g = try s.a.create(Global);
            if (s.base) |b| try g.initAbove(s.a, b.types.global, @intCast(b.crates.len)) else try g.init(s.a);
            if (s.common) |c| {
                g.deps = &c.of.words;
                g.roots = c.own;
            }
            s.global = g;
        }
        var db = try Database.initWithBase(s.a, s.lane.scratch.child, s.symbols, s.global.?, s.crates.items, counts, lanes, s.base, &@import("mono/mod.zig").above);
        if (s.common) |c| db.deps.store = c.of;
        return db;
    }

    pub const Plan = struct {
        units: []const Unit,
        needed: []bool,
        built: []?*const Crate,
        /// How long each crate took one thread, where `all` built it.
        ns: []u64,
        /// 0 where `all` built it: threads share the files of a crate, so nobody knows.
        instructions: []u64,
        cursor: usize = 0,
        scripts: []const ?@import("host/mod.zig").Output = &.{},
        /// Runs the procedural macros that crates call. Without it each call is a gap.
        macros: ?*const @import("host/mod.zig").expander.Macros = null,
        // The ladder goes on without a script's output, and reports that crate as blocked.
        scoring: bool = false,
        reviewed: []const ScriptFacts = &.{},
        printed: ?names.Printed = null,

        /// Builds the `roots` and all that they depend on.
        pub fn init(a: A, units: []const Unit, roots: []const usize) !Plan {
            if (roots.len == 0) return error.InvalidBuildOrder;
            const end = std.mem.max(usize, roots);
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

        pub fn prepareHost(p: *Plan, a: A, cache: *@import("host/mod.zig").Cache, images: []const ?@import("host/mod.zig").Image) !void {
            if (p.cursor != 0) return error.HostPlanAlreadyStarted;
            p.scripts = try cache.execute(a, p.units, p.needed, images);
        }

        pub fn missingOutput(p: *const Plan, index: usize) bool {
            const script = p.units[index].build_script orelse return false;
            return script >= p.scripts.len or p.scripts[script] == null;
        }

        pub fn next(p: *Plan, s: *Session, read: Read) !?*const Crate {
            while (p.cursor < p.units.len and !p.needed[p.cursor]) p.cursor += 1;
            if (p.cursor == p.units.len) return null;
            const c = p.built[p.cursor] orelse blk: {
                const c = try s.add(try p.options(s, p.cursor, s.crates.items.len, read));
                p.built[p.cursor] = c;
                break :blk c;
            };
            p.cursor += 1;
            return c;
        }

        /// By unit: its sources by their path, its configuration, what its script printed and the same of all that it
        /// depends on. Equal keys build equal crates.
        pub fn keys(p: *const Plan, a: A) ![]const Key {
            const out = try a.alloc(Key, p.units.len);
            for (p.units, p.needed, out, 0..) |u, need, *key, i| {
                if (!need) continue;
                var h = std.crypto.hash.Blake3.init(.{});
                const put = struct {
                    fn text(to: *std.crypto.hash.Blake3, s: Str) void {
                        number(to, s.len);
                        to.update(s);
                    }
                    fn number(to: *std.crypto.hash.Blake3, n: u64) void {
                        to.update(std.mem.asBytes(&std.mem.nativeToLittle(u64, n)));
                    }
                };
                for ([_]Str{ u.package.dir, u.root, u.crate_name, u.edition.name(), @tagName(u.target.kind) }) |s| put.text(&h, s);
                for ([_][]const Str{ u.features, u.cfgs }) |list| {
                    put.number(&h, list.len);
                    for (list) |s| put.text(&h, s);
                }
                put.number(&h, u.env.len);
                for (u.env) |v| {
                    put.text(&h, v.name);
                    put.text(&h, v.value);
                }
                put.number(&h, if (u.build_script == null) 0 else if (p.missingOutput(i)) 1 else 2);
                if (u.build_script) |script| if (!p.missingOutput(i)) {
                    h.update(&p.scripts[script].?.digest);
                    put.text(&h, p.scripts[script].?.out_dir);
                };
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
        pub fn apart(p: *Plan, s: *Session, a: A, index: usize, id: usize, read: Read) !*const Crate {
            var o = try p.options(s, index, id, read);
            const deps = try a.dupe(names.Dependency, o.deps);
            for (deps) |*dep| dep.name = try a.dupe(u8, dep.name);
            const env = try a.dupe(@import("names/builtin.zig").Env, o.env);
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
            c.* = try names.build(a, o);
            // It is the plan's.
            c.options.expander = null;
            c.options.lane = null;
            return c;
        }
        fn texts(a: A, list: []const Str) ![]const Str {
            const out = try a.dupe(Str, list);
            for (out) |*s| s.* = try a.dupe(u8, s.*);
            return out;
        }

        /// Gives the unit a crate that is built, under the number that it was built with. `none` fills the numbers
        /// between.
        pub fn place(p: *Plan, s: *Session, index: usize, id: usize, c: *const Crate, none: *const Crate) !void {
            if (id < s.libraries.len or @backingInt(c.options.id) != id) return error.InvalidCrateOrder;
            const len = s.crates.items.len;
            if (id >= len) try s.crates.appendNTimes(s.a, none, id + 1 - len);
            const slot = &s.crates.items[id];
            if (slot.* != none and slot.* != c) return error.InvalidCrateOrder;
            slot.* = c;
            p.built[index] = c;
        }

        /// What `next` builds one by one, on every thread of the pool. Numbers follow the plan, not
        /// the order in which crates finish. `source.enter()` prepares a thread for `read`.
        pub fn all(p: *Plan, s: *Session, pool: *WorkPool, read: Read, source: anytype) !void {
            const a = s.a;
            const base = s.crates.items.len;
            const n = p.units.len;
            const Shared = struct {
                plan: *Plan,
                session: *Session,
                read: Read,
                source: @TypeOf(source),
                queue: files.Queue,
                base: usize,
                /// By unit: its place among the needed ones, and the dependencies it still waits for.
                rank: []usize,
                waits: []std.atomic.Value(u32),
                /// By unit: the units that depend on it.
                users: []std.ArrayList(u32),
                errors: []?anyerror,

                fn work(x: *@This(), _: usize, _: *@import("../fast/work_pool.zig").WorkerCtx) void {
                    x.source.enter();
                    defer x.source.leave();
                    var lane: Lane = .init(x.session.lane.scratch.child);
                    defer lane.deinit();
                    while (x.queue.next()) |job| switch (job) {
                        .file => |f| f.run(&lane.scratch),
                        .crate => |unit| x.build(unit, &lane) catch |err| {
                            x.errors[unit] = err;
                            x.queue.finish(null) catch unreachable;
                        },
                    };
                }

                fn build(x: *@This(), unit: u32, lane: *Lane) !void {
                    const start = now();
                    const id = x.base + x.rank[unit];
                    var o = try x.plan.options(x.session, unit, id, x.read);
                    o.lane = lane;
                    o.queue = &x.queue;
                    const c = try x.session.a.create(Crate);
                    c.* = try names.build(x.session.a, o);
                    x.plan.built[unit] = c;
                    x.plan.ns[unit] = now() - start;
                    x.session.crates.items[id] = c;
                    const top = lane.scratch.mark();
                    defer lane.scratch.rewind(top);
                    var ready: std.ArrayList(u32) = .empty;
                    for (x.users[unit].items) |user| if (x.waits[user].fetchSub(1, .acq_rel) == 1) try ready.append(lane.scratch.allocator(), user);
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
                .users = try a.alloc(std.ArrayList(u32), n),
                .errors = try a.alloc(?anyerror, n),
            };
            @memset(x.errors, null);
            @memset(x.users, .empty);
            if (p.cursor != 0) return error.PlanAlreadyStarted;
            for (p.units, p.needed, 0..) |unit, need, i| {
                if (!need) continue;
                x.rank[i] = x.queue.left;
                x.queue.left += 1;
                x.waits[i] = .init(@intCast(unit.dependencies.len));
                for (unit.dependencies) |dep| {
                    if (dep.unit >= i) return error.InvalidBuildOrder;
                    try x.users[dep.unit].append(a, @intCast(i));
                }
                if (unit.dependencies.len == 0) try x.queue.crates.append(a, @intCast(i));
            }
            const total = x.queue.left;
            try s.crates.ensureUnusedCapacity(a, total);
            s.crates.items.len += total;
            errdefer s.crates.items.len = base;
            pool.parallelFor(pool.threadCount(), &x, Shared.work);
            for (x.errors) |e| if (e) |err| return err;
        }

        /// Reads only what `index` depends on, so any thread can ask once those are built.
        fn options(p: *Plan, s: *Session, index: usize, id: usize, read: Read) !names.Options {
            var u = p.units[index];
            var given: ?@import("host/mod.zig").Output = null;
            if (u.build_script) |script| {
                if (script >= index or p.units[script].target.kind != .build) return error.InvalidBuildOrder;
                const output = if (script < p.scripts.len) p.scripts[script] else null;
                given = output;
                if (output) |o| {
                    u = try o.apply(s.a, u);
                } else if (!p.scoring) {
                    return error.MissingBuildScriptOutput;
                } else for (p.reviewed) |facts| try facts.apply(s.a, &u, p.units[script], read);
            }
            const a = s.a;
            var deps: std.ArrayList(names.Dependency) = .empty;
            for (u.dependencies) |dep| {
                try deps.append(a, .{ .name = dep.extern_name, .crate = p.built[dep.unit] orelse return error.InvalidBuildOrder });
            }
            // Cargo passes `--extern proc_macro` for these targets, so 2018 paths need no
            // `extern crate`. Without that library, their uses are reported as unresolved.
            if (u.target.kind == .proc_macro) given: {
                for (deps.items) |dep| if (std.mem.eql(u8, dep.name, "proc_macro")) break :given;
                for (s.libraries) |lib| if (std.mem.eql(u8, lib.options.name, "proc_macro")) {
                    try deps.append(a, .{ .name = "proc_macro", .crate = lib });
                    break;
                };
            }
            var flags: std.ArrayList(Str) = .empty;
            var values: std.ArrayList(cfg.Value) = .empty;
            for (u.cfgs) |flag| {
                if (std.mem.indexOfScalar(u8, flag, '=')) |eq| {
                    try values.append(a, .{ .key = flag[0..eq], .value = std.mem.trim(u8, flag[eq + 1 ..], "\"") });
                } else try flags.append(a, flag);
            }
            const env = try a.alloc(@import("names/builtin.zig").Env, u.env.len);
            for (env, u.env) |*out, v| out.* = .{ .key = v.name, .value = v.value };
            return .{
                .id = @fromBackingInt(@as(u32, @intCast(id))),
                .symbols = s.symbols,
                .libraries = try s.preludes(deps.items),
                .file = u.root,
                .printed = p.printed,
                .read = read,
                .edition = u.edition,
                .cfg = .{ .flags = flags.items, .values = values.items, .features = u.features },
                .deps = deps.items,
                .without = if (given) |o| o.without else &.{},
                .env = env,
                .expander = if (p.macros) |m| try m.expander(a, p.units, p.built, index, u.env, given) else null,
                .name = u.crate_name,
            };
        }
    };
};

test "rust.session plans host macros, skips unrelated targets and shares item queries" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (std.mem.eql(u8, file, "input")) return "#![blaze::arbitrary_ints] pub struct Marker; fn broken(_: Missing) {} extern \"Rust\" { #[lang=\"copy\"] fn hook(); } extern \"Rust\" { #[lang=\"copy\"] fn again(); } impl u24 {}";
            if (std.mem.eql(u8, file, "host")) return "#[cfg(proc_macro)] pub fn build(x: dep::Marker) { let _ = [0; 2]; } mod u8 {} macro_rules! ident { ($t:ty)=>{$t} } fn typed(_:ident!(u8)) {}";
            if (std.mem.eql(u8, file, "dir/script")) return "abc";
            if (std.mem.eql(u8, file, "dir/changed")) return "abcd";
            if (std.mem.eql(u8, file, "shared/include")) return "included";
            return error.FileNotFound;
        }
        fn unit(name: Str) Unit {
            return .{ .package = .{ .name = name, .version = "1.0.0" }, .target = .{ .kind = .lib, .name = name, .path = name }, .crate_name = name, .root = name, .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
        }
    };
    var units = [_]Unit{ Fixture.unit("unrelated"), Fixture.unit("input"), Fixture.unit("host") };
    units[0].target.kind = .build;
    const facts: ScriptFacts = .{
        .digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".*,
        .includes = &.{.{ .path = "../shared/include", .digest = "7f0f70e643bcb02dfc5f7e678cc06d692e53875ee9ead594e50bae7d3354b305".* }},
        .archs = &.{"known"},
        .cfgs = &.{"enabled"},
        .when = &.{ .{ .input = "X", .cfg = "has_x" }, .{ .input = "Z", .cfg = "has_z" } },
        .forward = &.{.{ .input = "X", .output = "Y" }},
    };
    var example = units[1];
    units[0].root = "dir/changed";
    try facts.apply(a, &example, units[0], Fixture.read);
    units[0].root = "dir/script";
    units[0].run_env = &.{.{ .name = "CARGO_CFG_TARGET_ARCH", .value = "other" }};
    try facts.apply(a, &example, units[0], Fixture.read);
    try t.expectEqual(0, example.cfgs.len);
    units[0].run_env = &.{.{ .name = "CARGO_CFG_TARGET_ARCH", .value = "known" }};
    try t.expectError(error.MissingBuildScriptInput, facts.apply(a, &example, units[0], Fixture.read));
    units[0].run_env = &.{ .{ .name = "CARGO_CFG_TARGET_ARCH", .value = "known" }, .{ .name = "X", .value = "supplied" } };
    try facts.apply(a, &example, units[0], Fixture.read);
    try t.expectEqual(2, example.cfgs.len);
    try t.expectEqualStrings("enabled", example.cfgs[0]);
    try t.expectEqualStrings("has_x", example.cfgs[1]);
    try t.expectEqualStrings("Y", example.env[0].name);
    try t.expectEqualStrings("supplied", example.env[0].value);
    units[1].build_script = 0;
    var partial = try Session.Plan.init(a, &units, &.{1});
    var measured = try Session.init(a, &.{});
    try t.expectError(error.MissingBuildScriptOutput, partial.next(&measured, Fixture.read));
    partial.scoring = true;
    try t.expect(try partial.next(&measured, Fixture.read) != null);
    units[1].build_script = null;
    units[2].target.kind = .proc_macro;
    units[2].cfgs = &.{"proc_macro"};
    units[2].dependencies = &.{.{ .extern_name = "dep", .unit = 1 }};
    var p = try Session.Plan.init(a, &units, &.{2});
    var s = try Session.init(a, &.{});
    const dep = (try p.next(&s, Fixture.read)).?;
    var prefix = try s.queries(1);
    var previous = prefix.worker(a, 0);
    try previous.buildIndex();
    s.base = &prefix;
    const root = (try p.next(&s, Fixture.read)).?;
    try t.expect(try p.next(&s, Fixture.read) == null);
    try t.expectEqual(6, root.rows.len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    try t.expect(dep.faults().len != 0);
    try t.expect(q.lang(.copy) == null);
    try q.buildIndex();
    const candidates = q.inherentImpls(.{ .arbitrary_int = .{ .signed = false, .bits = 24 } });
    try t.expectEqual(1, candidates.len);
    const integer = q.types.get((try q.impl(candidates[0])).self).arbitrary_int.value;
    try t.expect(!integer.signed and integer.bits == 24);
    try t.expectEqual(0, q.inherentImpls(.{ .arbitrary_int = .{ .signed = true, .bits = 24 } }).len);
    try t.expectError(error.Reported, q.answer(dep.children(dep.table.root)[1]));
    try q.answer(root.children(root.table.root)[0]);
    try q.answer(root.children(root.table.root)[3]);
    const len = root.children(root.children(root.table.root)[0])[0];
    try t.expectEqual(@import("types/ty.zig").Term.prim(.usize), try q.typeOf(len));
    const sig = try q.signature(root.children(root.table.root)[0]);
    const input = q.types.items(q.types.get(sig.sig).sig.tys)[0].term();
    try t.expectEqual(dep.children(dep.table.root)[0], q.types.get(input).adt.def);
    units[2].dependencies = &.{.{ .extern_name = "cycle", .unit = 2 }};
    try t.expectError(error.InvalidBuildOrder, Session.Plan.init(a, &units, &.{2}));
}

test "rust.session sibling closures share an inferred parent signature table" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var s = try Session.init(a, &.{});
    const fixture = struct {
        fn read(_: A, _: Str) !Str {
            return "fn run(y:i32)->i32 { let a=|x:i32| x+y; let b=|x:i32| x+1; b(a(2)) }";
        }
    };
    const cr = try s.add(.{ .symbols = s.symbols, .id = @fromBackingInt(0), .name = "client", .file = "file", .read = fixture.read, .edition = .rust2021 });
    const owner = cr.children(cr.table.root)[0];
    const defs = cr.children(owner);
    try t.expectEqual(2, defs.len);
    var db = try s.queries(1);
    var q = db.worker(a, 0);
    q.query_scratch = t.allocator;
    defer @import("body/mod.zig").stored.release(&q);
    try t.expectError(error.Reported, q.signature(defs[0]));
    try q.buildIndex();
    for (defs, 0..) |d, i| {
        const sig = try q.signature(d);
        const types = q.types.items(q.types.get(sig.sig).sig.tys);
        try t.expectEqual(2, types.len);
        for (types) |arg| try t.expectEqual(@import("types/ty.zig").Term.prim(.i32), arg.term());
        try t.expectEqual(1 - i, q.types.items((try q.callable(d)).captures).len);
    }
    try t.expectEqual((try q.closures(owner)).ptr, (try q.closures(owner)).ptr);
}

test "rust.session threads build the same crates in the plan's order" {
    const t = std.testing;
    const Source = struct {
        const text = std.StaticStringMap(Str).initComptime(.{
            .{ "/s/core/lib.rs", "#![no_core] #[macro_use] mod m; pub mod prelude { pub mod rust_2021 { pub use crate::a::Shared; } } #[prelude_import] use prelude::rust_2021::*; pub mod a; pub mod b; #[cfg(off)] mod absent; #[path=\"odd/place.rs\"] pub mod c; #[path=\"odd/place.rs\"] pub mod again; mod missing; mod twice;" },
            .{ "/s/core/m.rs", "macro_rules! make { ($x:ident) => { pub struct $x; mod late; } }" },
            .{ "/s/core/a.rs", "pub struct Shared; make!(Made); pub mod deep { pub mod er; }" },
            .{ "/s/core/a/late.rs", "pub struct Late;" },
            .{ "/s/core/a/deep/er.rs", "pub fn er(x: crate::b::B) {}" },
            .{ "/s/core/b/mod.rs", "pub struct B; mod bad;" },
            .{ "/s/core/b/bad.rs", "fn (" },
            .{ "/s/core/odd/place.rs", "#[derive(Nope)] pub struct Placed; mod beside;" },
            .{ "/s/core/odd/beside.rs", "pub struct Beside;" },
            .{ "/s/core/twice.rs", "" },
            .{ "/s/core/twice/mod.rs", "" },
            .{ "/s/other/lib.rs", "#![no_core] pub struct Other(Shared);" },
            .{ "/s/left/lib.rs", "#![no_std] pub fn left(x: Shared) {} mod one; mod two;" },
            .{ "/s/left/one.rs", "pub struct One;" },
            .{ "/s/left/two.rs", "use crate::one::One; fn f(x: One) {}" },
            .{ "/s/top/lib.rs", "#![no_std] pub fn top(x: Shared) { left::left(x) }" },
        });
        pub fn enter(_: @This()) void {}
        pub fn leave(_: @This()) void {}
        fn read(_: A, file: Str) !Str {
            return text.get(file) orelse error.FileNotFound;
        }
        fn unit(name: Str, root: Str, dependencies: []const @import("package/units.zig").Dependency) Unit {
            return .{ .package = .{ .name = name, .version = "1.0.0" }, .target = .{ .kind = .lib, .name = name, .path = root }, .crate_name = name, .root = root, .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = dependencies, .build_script = null, .host = false, .harness = false };
        }
        fn describe(a: A, s: *const Session) !Str {
            var out: std.Io.Writer.Allocating = .init(a);
            const w = &out.writer;
            for (s.crates.items, 0..) |c, i| {
                try t.expectEqual(i, @backingInt(c.options.id));
                try w.print("{s} {d}/{d}\n", .{ c.options.name, c.resolved, c.total });
                for (c.options.libraries) |lib| try w.print(" sees {s}\n", .{lib.options.name});
                for (c.sources()) |x| try w.print(" {s} {d}\n", .{ if (x.from == .file) x.from.file else "call", x.tree.rows.len });
                for (0..c.rows.len) |n| {
                    const r = c.rows.get(n);
                    try w.print(" {s} {t} {any} {any}\n", .{ c.text(r.name), r.kind, r.parent, r.place });
                }
                for (c.faults()) |f| try w.print(" {t} {s} {any}\n", .{ f.code, f.text, f.place });
            }
            return out.written();
        }
    };
    const units = [_]Unit{
        Source.unit("core", "/s/core/lib.rs", &.{}),
        Source.unit("other", "/s/other/lib.rs", &.{}),
        Source.unit("left", "/s/left/lib.rs", &.{.{ .extern_name = "core", .unit = 0 }}),
        Source.unit("unused", "/s/unused/lib.rs", &.{}),
        Source.unit("top", "/s/top/lib.rs", &.{ .{ .extern_name = "left", .unit = 2 }, .{ .extern_name = "other", .unit = 1 } }),
    };
    const pool = try WorkPool.initWithArena(t.allocator, t.io, 4, 0);
    defer pool.deinit();
    var want: ?Str = null;
    var kept = std.heap.ArenaAllocator.init(t.allocator);
    defer kept.deinit();
    for (0..40) |round| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var s = try Session.init(a, &.{});
        defer s.lane.deinit();
        var p = try Session.Plan.init(a, &units, &.{4});
        if (round != 0) try p.all(&s, pool, Source.read, Source{});
        while (try p.next(&s, Source.read)) |_| {}
        try t.expectEqual(4, s.crates.items.len);
        const got = try Source.describe(a, &s);
        if (want) |x| try t.expectEqualStrings(x, got) else want = try kept.allocator().dupe(u8, got);
    }
    // `other` depends on nothing, so no prelude reaches it. `top` gets the one of `left`.
    try t.expect(std.mem.find(u8, want.?, "other 0/1\n") != null);
    try t.expect(std.mem.find(u8, want.?, " sees core") != null);
}

test "rust.session a procedural macro crate sees the proc_macro library, another crate does not" {
    const t = std.testing;
    const Source = struct {
        fn read(_: A, file: Str) !Str {
            return if (std.mem.eql(u8, file, "library")) "#![no_core] pub struct TokenStream;" else "#![no_core] use proc_macro::TokenStream; fn f(_: TokenStream) {}";
        }
    };
    for ([_]bool{ true, false }) |macros| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var first = try Session.init(a, &.{});
        defer first.lane.deinit();
        const library = try first.add(.{ .symbols = first.symbols, .id = @fromBackingInt(0), .name = "proc_macro", .file = "library", .read = Source.read, .edition = .rust2021 });
        var s = try Session.init(a, &.{library});
        defer s.lane.deinit();
        const units = [_]Unit{.{ .package = .{ .name = "m", .version = "1.0.0" }, .target = .{ .kind = if (macros) .proc_macro else .lib, .name = "m", .path = "m" }, .crate_name = "m", .root = "m", .edition = .rust2018, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false }};
        var p = try Session.Plan.init(a, &units, &.{0});
        const c = (try p.next(&s, Source.read)).?;
        try t.expectEqual(macros, c.faults().len == 0);
    }
}
