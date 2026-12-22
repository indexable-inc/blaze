//! One arena per plan. Unit numbers include build scripts and unrelated
//! targets, so assign dense crate numbers only as dependencies become ready.
const std = @import("std");
const names = @import("names/crate.zig");
const cfg = @import("names/cfg.zig");
const graph = @import("package/mod.zig");
const Unit = graph.Unit;
const manifest = @import("package/manifest.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const Crate = names.Crate;
pub const Database = @import("items/mod.zig").Database(Crate);
const Global = @import("types/ty.zig").Global;
const Read = @import("names/modules.zig").Read;
const Lane = @import("scratch.zig").Lane;

pub fn pinned(a: A) !Str {
    const home = std.mem.span(@import("../store/os_fast.zig").getenv("HOME") orelse return error.MissingHome);
    return std.fs.path.join(a, &.{ home, ".blaze", "library", "5767e5cf3bb939536b8df172852ff7f804eb02e929fe997db22cfc24338172e6", "library" });
}

pub fn libraryUnit(units: []const graph.Unit, root: []const u8) !usize {
    for (units, 0..) |u, i| if (std.mem.eql(u8, u.package.dir, root) and (u.target.kind == .lib or u.target.kind == .proc_macro) and !u.harness) return i;
    return error.MissingLibraryTarget;
}

// Only unconditional outputs reviewed against the exact script bytes.
// Scoring still reports a missing output. Compilation requires the host.
const ScriptFacts = struct {
    digest: [64]u8,
    cfgs: []const Str,
    forward: []const struct { input: Str, output: Str },

    const reviewed = ScriptFacts{
        .digest = "f5510c905e126f1de772d73c02cacb7a5ed0a485a22fb99f395593b16a9de8b2".*,
        .cfgs = &.{"backtrace_in_libstd"},
        .forward = &.{.{ .input = "CARGO_CFG_TARGET_ARCH", .output = "STD_ENV_ARCH" }},
    };

    fn apply(facts: ScriptFacts, a: A, unit: *Unit, script: Unit, source: Str) !void {
        var hash: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(source, &hash, .{});
        if (!std.mem.eql(u8, &std.fmt.bytesToHex(hash, .lower), &facts.digest)) return;
        const Env = std.meta.Child(@TypeOf(unit.env));
        var env: std.ArrayList(Env) = .empty;
        try env.appendSlice(a, unit.env);
        for (facts.forward) |f| {
            for (script.run_env) |v| {
                if (!std.mem.eql(u8, v.name, f.input)) continue;
                try env.append(a, .{ .name = f.output, .value = v.value });
                break;
            } else return error.MissingBuildScriptInput;
        }
        unit.env = env.items;
        unit.cfgs = try std.mem.concat(a, Str, &.{ unit.cfgs, facts.cfgs });
    }
};

pub const Session = struct {
    a: A,
    symbols: *names.Symbols,
    libraries: []const *const Crate,
    crates: std.ArrayList(*const Crate) = .empty,
    global: ?*Global = null,
    base: ?*const Database = null,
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

    pub fn add(s: *Session, options: names.Options) !*const Crate {
        if (options.symbols != s.symbols or @backingInt(options.id) != s.crates.items.len) return error.InvalidCrateOrder;
        const c = try s.a.create(Crate);
        var o = options;
        o.lane = &s.lane;
        c.* = try names.build(s.a, o);
        try s.crates.append(s.a, c);
        return c;
    }

    pub fn vendored(a: A, io: std.Io, base: Str, aggregate: Str, read: Read) ![]const Unit {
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
        return graph.plan(a, &cache, aggregate, .{});
    }

    pub fn sysroot(a: A, io: std.Io, base: Str, read: Read) !Plan {
        const aggregate = try std.fs.path.join(a, &.{ base, "sysroot" });
        const units = try Session.vendored(a, io, base, aggregate, read);
        var plan = try Plan.init(a, units, try libraryUnit(units, aggregate));
        plan.reviewed = ScriptFacts.reviewed;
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
            try g.init(s.a);
            s.global = g;
        }
        return Database.initWithBase(s.a, s.symbols, s.global.?, s.crates.items, counts, lanes, s.base);
    }

    pub const Plan = struct {
        units: []const Unit,
        needed: []bool,
        built: []?*const Crate,
        cursor: usize = 0,
        scripts: []const ?@import("host/mod.zig").Output = &.{},
        expansions: []const []const names.Proc = &.{},
        // The ladder goes on without a script's output, and reports that crate as blocked.
        scoring: bool = false,
        reviewed: ?ScriptFacts = null,

        pub fn init(a: A, units: []const Unit, root: usize) !Plan {
            if (root >= units.len) return error.InvalidBuildOrder;
            const need = try a.alloc(bool, root + 1);
            @memset(need, false);
            need[root] = true;
            var n = root + 1;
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
            return .{ .units = units[0..need.len], .needed = need, .built = built };
        }

        pub fn prepareHost(p: *Plan, a: A, cache: *@import("host/mod.zig").Cache, compiler: [32]u8, images: []const ?@import("host/mod.zig").Image) !void {
            if (p.cursor != 0) return error.HostPlanAlreadyStarted;
            p.scripts = try cache.execute(a, compiler, p.units, p.needed, images);
        }

        pub fn missingOutput(p: *const Plan, index: usize) bool {
            const script = p.units[index].build_script orelse return false;
            return script >= p.scripts.len or p.scripts[script] == null;
        }

        pub fn next(p: *Plan, s: *Session, read: Read) !?*const Crate {
            while (p.cursor < p.units.len and !p.needed[p.cursor]) p.cursor += 1;
            if (p.cursor == p.units.len) return null;
            var u = p.units[p.cursor];
            if (u.build_script) |index| {
                if (index >= p.cursor or p.units[index].target.kind != .build) return error.InvalidBuildOrder;
                const output = if (index < p.scripts.len) p.scripts[index] else null;
                if (output) |o| {
                    u = try o.apply(s.a, u);
                } else if (!p.scoring) {
                    return error.MissingBuildScriptOutput;
                } else if (p.reviewed) |facts| {
                    const script = p.units[index];
                    try facts.apply(s.a, &u, script, try read(s.a, script.root));
                }
            }
            const a = s.a;
            var deps: std.ArrayList(names.Dependency) = .empty;
            for (u.dependencies) |dep| {
                try deps.append(a, .{ .name = dep.extern_name, .crate = p.built[dep.unit] orelse return error.InvalidBuildOrder });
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
            const c = try s.add(.{
                .id = @fromBackingInt(@as(u32, @intCast(s.crates.items.len))),
                .symbols = s.symbols,
                .libraries = s.libraries,
                .file = u.root,
                .read = read,
                .edition = u.edition,
                .cfg = .{ .flags = flags.items, .values = values.items, .features = u.features },
                .deps = deps.items,
                .env = env,
                .outputs = if (p.cursor < p.expansions.len) p.expansions[p.cursor] else &.{},
                .name = u.crate_name,
            });
            if (c.table.prelude) |prelude| if (prelude.owner() == c.options.id) {
                s.libraries = try std.mem.concat(a, *const Crate, &.{ s.libraries, &.{c} });
            };
            p.built[p.cursor] = c;
            p.cursor += 1;
            return c;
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
        .cfgs = &.{"enabled"},
        .forward = &.{.{ .input = "X", .output = "Y" }},
    };
    var example = units[1];
    try facts.apply(a, &example, units[0], "abcd");
    try t.expectEqual(0, example.cfgs.len);
    try t.expectError(error.MissingBuildScriptInput, facts.apply(a, &example, units[0], "abc"));
    units[0].run_env = &.{.{ .name = "X", .value = "supplied" }};
    try facts.apply(a, &example, units[0], "abc");
    try t.expectEqualStrings("enabled", example.cfgs[0]);
    try t.expectEqualStrings("Y", example.env[0].name);
    try t.expectEqualStrings("supplied", example.env[0].value);
    units[1].build_script = 0;
    var partial = try Session.Plan.init(a, &units, 1);
    var measured = try Session.init(a, &.{});
    try t.expectError(error.MissingBuildScriptOutput, partial.next(&measured, Fixture.read));
    partial.scoring = true;
    try t.expect(try partial.next(&measured, Fixture.read) != null);
    units[1].build_script = null;
    units[2].target.kind = .proc_macro;
    units[2].cfgs = &.{"proc_macro"};
    units[2].dependencies = &.{.{ .extern_name = "dep", .unit = 1 }};
    var p = try Session.Plan.init(a, &units, 2);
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
    try t.expectError(error.InvalidBuildOrder, Session.Plan.init(a, &units, 2));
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
