//! `blaze check`, `blaze build` and `blaze run` for a package or a single source file on disk.
const std = @import("std");
const Arena = @import("../fast/arena.zig");
const general = @import("../fast/general.zig").general;
const builtin = @import("builtin");
const caps = @import("caps.zig");
const project = @import("package.zig");
const rust_world = @import("../rust/world/mod.zig");
const reuse = @import("../rust/reuse.zig");
const files = @import("files.zig");
const inputs = @import("inputs.zig");
const pins = @import("../store/pins.zig");
const publication = @import("../store/publication.zig");
const Rows = @import("rows.zig").Rows;
const report = @import("report.zig");
const Library = @import("library.zig").Library;
const Scripts = @import("scripts.zig").Command;
pub const ScriptInputs = @import("../rust/host/script_inputs.zig").Report;
const checker = @import("../rust/check.zig");
const session = @import("../rust/session.zig");
const test_folders = @import("test_folders.zig");
const names = @import("../rust/names/crate.zig");
const verdicts = @import("verdicts.zig");
const instances = @import("instances.zig");
const Settled = @import("settled.zig").Settled;
const ProgramImage = @import("program_image.zig").Program;
const library_names = @import("library_names.zig");
const Team = @import("../fast/team.zig").Team;
const ids = @import("../rust/ids.zig");
const Def = ids.Def;
const archives = @import("archives.zig");
const mono = @import("../rust/mono/mod.zig");
const native = @import("../codegen/native.zig");
const confined = @import("confined.zig");
const TestOutput = @import("test_image.zig").Output;
const passed = @import("passed.zig");
const remote = @import("../rust/package/gh_fetch.zig");
const executable = @import("../codegen/executable.zig");
const graph = @import("../rust/package/mod.zig");
const Target = executable.Target;
const pool = @import("../fast/work_pool.zig");
const now = @import("../accel/platform.zig").now;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const os_fast = @import("../fast/os_fast.zig");
const ArrayList = std.ArrayList;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const json = std.json;
const meta = std.meta;
const testing = std.testing;
const process = std.process;
const assert = std.debug.assert;
const ssa = @import("../ir/ssa/mod.zig");

const read_word = "read";
const home_folder = ".blaze";
const print_prefix = "t_print_";

/// A package with every body checked.
const Loaded = struct {
    dir: S,
    name: S,
    alone: bool,
    package: project.Package,
    db: *session.Database,
    report: checker.Report,
    times: Times,
    library: ?*Library,
    settling: ?Settling,
    program: ?*ProgramImage,
    own: Own,
    judged: *const verdicts.Own,
};

/// What the check of the crates that run here left, for a package for another system.
const Own = struct { faces: []const ?S = &.{}, status: u8 = 0, stopped: []const report.Where = &.{} };

/// What makes a check with no fault the last one until something changes.
const Settling = struct { record: *Settled, compared: ?Settled.Compared, witness: *const files.Witness };

/// Nanoseconds from the source to a program on disk, one stage after the other.
pub const Times = struct {
    /// The manifest, the library and every crate, up to resolved names.
    read: u64 = 0,
    check: u64 = 0,
    /// The part of `check` in moves and borrows, by its share of the time of all threads.
    borrow: u64 = 0,
    lower: u64 = 0,
    native: u64 = 0,
    write: u64 = 0,

    pub fn total(t: Times) u64 {
        return t.read + t.check + t.lower + t.native + t.write;
    }
};

const timing = @import("../accel/platform.zig").timing;

// Only the sequential driver enters this scope. Workers receive the pool explicitly.
threadlocal var active: ?*Persistent = null;

pub fn testLibrary() ?*Library {
    if (!builtin.is_test) return null;
    const p = active orelse return null;
    return if (p.test_home != null) p.lib.? else null;
}

pub const Persistent = struct {
    lease: pool.SharedPoolLease,
    memory: heap.ArenaAllocator = .init(general),
    lib: ?*Library = null,
    key: S = "",
    lib_profile: @FieldType(graph.Options, "profile") = .dev,
    lib_single: bool = false,
    test_home: if (builtin.is_test) ?S else void = if (builtin.is_test) null else {},

    pub fn init(io: Io) !Persistent {
        return .{ .lease = try pool.acquirePool(io, try threads()) };
    }

    /// Integration tests that inspect and then run a package share one indexed
    /// standard library. Keep their generated cells under the test directory.
    pub fn loadTestLibrary(p: *Persistent, home: S) !void {
        const io = testing.io;
        const a = p.memory.allocator();
        // The variable can have other separators than the paths of its files.
        const source = try Io.Dir.cwd().realPathFileAlloc(
            io,
            os_fast.envVar("BLAZE_STD") orelse try session.pinned(a),
            a,
        );
        const lib = try a.create(Library);
        lib.* = try Library.open(a, general, io, source, .to(checked.triple()), null, p.lease.pool);
        p.lib = lib;
        _ = try lib.index(a, general, @intCast(p.lease.pool.threadCount()));
        p.test_home = home;
    }

    pub fn enter(self: *Persistent) void {
        debug.assert(active == null);
        active = self;
    }

    pub fn exit(self: *Persistent) void {
        debug.assert(active == self);
        active = null;
    }

    pub fn deinit(self: *Persistent) void {
        if (self.lib) |l| l.close();
        self.memory.deinit();
        self.lease.release();
    }

    // The process fixes the compiler and pinned library. Recheck script inputs, target, profile and mode.
    fn library(self: *Persistent, a: A, io: Io, options: graph.Options) !*Library {
        const corpus = try files.corpus(a);
        const key = try @import("replay.zig").identity(a, io, corpus);
        const lib_opts = options.library();
        if (self.lib) |l| {
            if (std.mem.eql(u8, self.key, key) and
                std.mem.eql(u8, l.triple, lib_opts.target) and
                self.lib_profile == lib_opts.profile and
                self.lib_single == lib_opts.single_package and
                try l.uses.current(a, io, corpus))
            {
                return l;
            }
            l.close();
            self.lib = null;
        }
        _ = self.memory.reset(.free_all);
        const memory = self.memory.allocator();
        self.key = try memory.dupe(u8, key);
        self.lib_profile = lib_opts.profile;
        self.lib_single = lib_opts.single_package;
        const l = try memory.create(Library);
        l.* = try Library.load(memory, general, io, options, self.lease.pool);
        self.lib = l;
        return l;
    }
};

// Workers allocate scratch that the caller frees. The SMP allocator can strand
// those pages on the caller's free list for the lifetime of a session.
fn scratchBacking() A {
    return if (active != null) heap.c_allocator else general;
}

fn acquire(io: Io) !pool.SharedPoolLease {
    if (active) |x| return .{ .pool = x.lease.pool, .from = .borrowed };
    return pool.acquirePool(io, try threads());
}

fn threads() !u32 {
    return pool.defaultJobs();
}

/// What a command takes from earlier checks of the package.
pub const From = union(enum) {
    /// `error.Unchanged` when an earlier one found nothing and all is as it was then.
    kept,
    /// Nothing, and it leaves nothing. The library and the published packages still come from their images.
    fresh,
    /// The verdicts on whole crates.
    verdicts,
    /// These, and `error.Unchanged` when an earlier build wrote the same programs and all is as it was then.
    built: *Built,
};

const Built = struct {
    /// All that decides which programs there are, apart from the package.
    what: S,
    /// Set with `error.Unchanged`.
    dir: S = "",
    alone: bool = false,
    programs: @import("settled.zig").Programs = .{},
    test_plan: ?session.Plan = null,
    /// The programs are as they were, but tests are to run that nobody has read yet.
    unread: bool = false,
};

/// What `load` does beside loading.
const How = struct {
    select: ?passed.Filter = null,
    script_inputs: ?*ScriptInputs = null,
    rows: ?*Rows = null,
    from: From,
    depth: checker.Depth,
    goal: @FieldType(project.Options, "goal") = .targets,
    member: ?S = null,
    bins: []const S = &.{},
    missing_bin: ?*?S = null,
    single_package: bool = false,
    tests: bool = false,
    stored_macros: bool = false,
    records: ?*Records = null,
    features: []const S = &.{},
    all_features: bool = false,
    default_features: bool = true,
    until: ?S = null,
    profile: @FieldType(graph.Options, "profile") = .dev,
    opt: native.Goal = .build,
    rust_version: ?[3]u16 = null,
};

fn matchesTarget(bins: []const S, name: S) bool {
    if (bins.len == 0) return true;
    for (bins) |bin| if (std.mem.eql(u8, bin, name)) return true;
    return false;
}

/// The crates of a package that `world` writes, which are chosen before the check: their records are made at the end of
/// that.
const Records = struct {
    o: *const WorldOptions,
    /// By unit. None after the reason was written.
    units: []const usize = &.{},
    asked: []rust_world.Asked = &.{},
    exact: []const reuse.Key = &.{},

    fn choose(x: *Records, a: A, p: *const project.Package, w: *Io.Writer) !?reuse.Also {
        const units = p.plan.units;
        var chosen: ArrayList(usize) = .empty;
        const selected: []const S = if (x.o.bin) |*bin| bin[0..1] else &.{};
        if (x.o.tests) {
            for (units, 0..) |u, i| if (u.harness and matchesTarget(selected, u.target.name)) try chosen.append(a, i);
        } else {
            for (p.roots) |i| if (matchesTarget(selected, units[i].target.name)) try chosen.append(a, i);
        }
        if (chosen.items.len == 0) {
            try w.print("this package has no {s} {s}\n", .{
                if (x.o.tests) "tests of" else "program",
                x.o.bin orelse "or library",
            });
            return null;
        }
        const first = units[chosen.items[0]].package.dir;
        const several = for (chosen.items) |i| {
            if (!std.mem.eql(u8, units[i].package.dir, first)) break true;
        } else false;
        if (x.o.reached and chosen.items.len > 1 and !several and x.o.tests) {
            try w.writeAll("--graphs --reached needs one test target. Select it with --bin NAME.\n");
            return null;
        }
        if (several and x.o.graphs) {
            try w.writeAll(
                "the lines of --graphs do not say which crate they are of; name the directory of one member\n",
            );
            return null;
        }
        if (chosen.items.len != 1 and !several and !x.o.tests) {
            try w.writeAll("this package has no library and several programs; name one with --bin:");
            for (p.roots) |root| try w.print(" {s}", .{units[root].target.name});
            try w.writeByte('\n');
            return null;
        }
        for (chosen.items) |i| {
            if (p.plan.built[i] == null) {
                try w.print("the crate {s} was not read\n", .{units[i].crate_name});
                return null;
            }
        }
        x.units = chosen.items;
        if (x.o.graphs) return null;
        x.asked = try a.alloc(rust_world.Asked, x.units.len);
        for (x.units, x.asked) |i, *to| {
            to.* = .{
                .a = a,
                .backing = scratchBacking(),
                .c = p.plan.built[i].?,
                .dir = units[i].package.dir,
                .read = files.again,
                .request = x.o.facts,
            };
        }
        const machine = if (x.o.facts) |r| r.machine() else false;
        return .{ .of = x, .run = each, .exact = if (machine) &x.exact else null };
    }

    fn each(of: *anyopaque, db: *session.Database, keeping: ?reuse.Keeping) A.Error!void {
        const x: *Records = @ptrCast(@alignCast(of));
        for (x.asked, x.units) |*one, unit| {
            const start = now();
            try one.run(db, keeping);
            if (one.request) |r| {
                if (r.machine()) {
                    if (one.made) |*result| {
                        const input = if (x.exact.len == 0) null else x.exact[unit];
                        machineFacts(one.a, db, result, r, keeping, input) catch |err| {
                            if (err == error.OutOfMemory) return error.OutOfMemory;
                            try result.outline.unread.append(one.a, .{
                                .id = r.definition orelse "crate",
                                .why = try fmt.allocPrint(one.a, "optimizer: {t}", .{err}),
                            });
                        };
                    } else |_| {}
                }
            }
            if (timing()) {
                if (one.made) |result| {
                    debug.print("world us {d} made {any}\n", .{ (now() - start) / 1000, result.made });
                } else |_| {}
            }
        }
    }
};

/// Machine rows share the checked-body store. A changed dependency, compiler,
/// target or optimization goal invalidates the whole optimizer observation.
fn machineFacts(
    a: A,
    db: *session.Database,
    answer: *rust_world.World,
    request: rust_world.fact.Request,
    keeping: ?reuse.Keeping,
    input: ?reuse.Key,
) !void {
    if (answer.outline.unread.items.len != 0) return;
    const cpu = checked.triple();
    const goal = "speed";
    const sources = @import("sources");
    var hash = std.crypto.hash.Blake3.init(.{});
    for ([_]S{ "machine facts 1", &sources.code, &sources.native, cpu, goal, request.definition orelse "" }) |part| {
        hash.update(part);
    }
    if (input) |key| hash.update(&key);
    var bytes: [16]u8 = undefined;
    hash.final(&bytes);
    const name = std.mem.readInt(u128, &bytes, .little);
    const cache = if (input != null) keeping else null;
    if (cache) |k| {
        if (try rust_world.Decision.read(a, k, name)) |rows| {
            answer.table = try rust_world.machine.join(a, answer.table, rows, request, cpu, goal);
            return;
        }
    }
    const o = answer.outline;
    var args: []const ?u128 = &.{};
    var product: mono.Product = .{ .target = checked.convention(), .arguments = &args };
    if (!o.c.options.program and o.c.harness == Def.none) {
        var roots: ArrayList(Def) = .empty;
        for (o.definitions) |d| {
            if (d.kind != .@"fn" or !rust_world.hasBody(o.c, d.def, o.c.column(d.def, .kind))) continue;
            if (request.definition) |wanted| if (!std.mem.eql(u8, d.id, wanted)) continue;
            try roots.append(a, d.def);
        }
        if (roots.items.len == 0) return;
        product.inspect_roots = roots.items;
    }
    try mono.fromDatabase(a, db, o.c, null, &product, null);
    if (product.owners.len == 0) return;
    var sink: rust_world.machine.Sink = .{ .a = a, .o = o, .owners = product.owners, .arguments = args };
    const selected = try sink.select(request.definition);
    try native.inspect(a, general, &product.module, selected, &sink);
    const decisions = sink.decisions.items;
    answer.table = try rust_world.machine.join(a, answer.table, decisions, request, cpu, goal);
    if (cache) |k| try rust_world.Decision.write(a, k, name, decisions);
}

const Opened = struct {
    dir: S,
    name: S,
    alone: bool,
    package: project.Package,
    db: *session.Database,
    library: ?*Library,
    settling: ?Settling,
    program: ?*ProgramImage,
    own: Own,
    start: u64,
    built: u64,
};

fn load(
    a: A,
    io: Io,
    shared: ?*Library,
    given: S,
    target: Target,
    workers: *pool.WorkPool,
    w: *Io.Writer,
    how: How,
) !Loaded {
    const backing = scratchBacking();
    const opened = try openQueries(a, io, shared, given, target, workers, w, how);
    errdefer if (opened.library) |l| done(l, w, false);
    errdefer if (opened.program) |p| p.close();
    const start = opened.start;
    const built = opened.built;
    const dir = opened.dir;
    const db = opened.db;
    const all = opened.library orelse shared;
    const settling = opened.settling;
    var p = opened.package;
    errdefer p.release();
    const at: ?verdicts.At = if (how.from == .fresh) null else placed(all);
    var relief = if (all) |l| if (l.dependencies) |*d| try d.relief(a, backing) else null else null;
    const also = if (how.records) |x| try x.choose(a, &p, w) else null;
    const judged = try a.create(verdicts.Own);
    judged.* = .{};
    const found = try verdicts.judge(
        a,
        backing,
        io,
        db,
        try p.crates(a),
        &p.plan,
        at,
        if (opened.program) |x| &x.own else judged,
        .{ .pool = workers },
        how.depth,
        if (relief) |*r| r.pause() else null,
        also,
    );
    const whole = now() - built;
    if (timing()) {
        debug.print("us read through names {d} check incl world {d} worker types {d} flow {d} bodies made {d}\n", .{
            (built - start) / 1000, whole / 1000,                    found.typed_ns / 1000,
            found.flow_ns / 1000,   db.memo.bodies.load(.monotonic),
        });
    }
    const share = @as(f64, @floatFromInt(found.flow_ns)) / @as(
        f64,
        @floatFromInt(@max(1, found.typed_ns + found.flow_ns)),
    );
    return .{
        .dir = dir,
        .name = opened.name,
        .alone = opened.alone,
        .package = p,
        .db = db,
        .report = found,
        .library = opened.library,
        .settling = settling,
        .own = opened.own,
        .judged = if (opened.program) |x| &x.own else judged,
        .program = opened.program,
        .times = .{
            .read = built - start,
            .check = whole,
            .borrow = @intFromFloat(share * @as(f64, @floatFromInt(whole))),
        },
    };
}

const SourceLocation = struct { real: S, dir: S, file: ?S };

fn sourceLocation(a: A, io: Io, given: S) !SourceLocation {
    const real = try Io.Dir.cwd().realPathFileAlloc(io, given, a);
    const file: ?S = if (@import("../rust/paths.zig").isSource(real) and try files.hasFile(io, real))
        fs.path.basename(real)
    else
        null;
    const dir = if (file != null) fs.path.dirname(real).? else real;
    return .{ .real = real, .dir = dir, .file = file };
}

fn reportMissingProgram(messages: *Io.Writer, rows: ?*Rows, name: S, dir: S) !void {
    try messages.print("there is no program `{s}` in {s}\n", .{ name, dir });
    if (rows) |result| {
        try result.add(.{
            .crate = name,
            .file = dir,
            .code = "missing_target",
            .message = "no matching program to build",
        });
    }
}

fn openQueries(
    a: A,
    io: Io,
    shared: ?*Library,
    given: S,
    target: Target,
    workers: *pool.WorkPool,
    messages: *Io.Writer,
    how: How,
) !Opened {
    const backing = scratchBacking();
    const start = now();
    const loc = try sourceLocation(a, io, given);
    const real = loc.real;
    const file = loc.file;
    const dir = loc.dir;
    var cache = try project.registry(a, io, how.until);
    if (how.until == null) cache.configure_registry = project.configureRegistry;
    errdefer if (cache.last_missing) |name|
        messages.print("not found among the fetched sources: {s}\n", .{name}) catch {};
    errdefer if (cache.clash.len != 0) messages.print("{s}\n", .{cache.clash}) catch {};
    const options: graph.Options = .{
        .host = graph.machine,
        .target = target.triple(),
        .testing = how.tests,
        .single_package = how.single_package,
        .features = how.features,
        .all_features = how.all_features,
        .default_features = how.default_features,
        .profile = how.profile,
    };
    if (!builtin.is_test) try inputs.need(a, io, pins.library, try session.pinned(a), messages);
    var scripts: ?Scripts = if (builtin.is_test)
        null
    else
        try Scripts.open(a, io, try files.corpus(a), try userHome(), workers, messages);
    defer if (scripts) |*s| s.close();
    if (scripts) |*s| {
        s.stored_macros = how.stored_macros;
        s.script_inputs = how.script_inputs;
        s.build = .{
            .goal = switch (how.opt) {
                .build => .build,
                .speed => .speed,
                .size => .size,
            },
            .profile = how.profile,
        };
        if (target == Target.host) {
            s.making.library = shared orelse if (active) |x| try x.library(a, io, options) else null;
        }
    }
    var lib: ?*Library = null;
    // A script that ran has loaded it.
    errdefer if (lib orelse if (scripts) |*s| s.making.loaded else null) |loaded_library|
        done(loaded_library, messages, false);
    const project_options: project.Options = .{
        .dir = dir,
        .backing = backing,
        .file = file,
        .goal = how.goal,
        .member = how.member,
        .bins = how.bins,
        .missing_bin = how.missing_bin,
        .graph = options,
        .pool = workers,
        .rust_version = how.rust_version,
    };
    const from: ?project.Scripts = if (scripts) |*s| .{ .made = s } else null;
    const planned = project.Ready.of(a, &cache, from, project_options);
    if (cache.note.len != 0) try messages.print("{s}\n", .{cache.note});
    var ready: project.Ready = planned catch |err| switch (err) {
        error.BuildScriptInBlaze2027 => {
            if (how.rows) |rows| {
                const refusal = cache.script_refusal.?;
                if (refusal.rows.len == 0) {
                    try rows.add(.{ .file = refusal.file, .code = @errorName(err), .message = cache.clash });
                }
                for (refusal.rows) |row| try rows.add(.{
                    .file = refusal.file,
                    .line = row.line,
                    .code = @errorName(err),
                    .message = try fmt.allocPrint(a, "{s}  {s}", .{ row.directive, row.home }),
                });
            }
            return err;
        },
        // The index here may also be older than the lock file.
        error.MissingIndex, error.MissingRegistrySource, error.VersionConflict => blk: {
            // A score asks for what was published by a day, and fetches nothing.
            if (builtin.is_test or how.until != null or cache.project_root != null) return err;
            try project.fetchMissing(a, io, dir, options, messages);
            cache = try project.registry(a, io, null);
            cache.configure_registry = project.configureRegistry;
            break :blk try .of(a, &cache, from, project_options);
        },
        else => return err,
    };
    if (how.script_inputs) |trace| {
        try trace.plan(ready.plan.printed.?.dir, ready.plan.units, ready.plan.needed, ready.keys);
    }
    var settling: ?Settling = null;
    const witness = try a.create(files.Witness);
    witness.* = .{ .a = a, .io = io };
    const what: ?S = switch (how.from) {
        .kept => try checkIdentity(a, how.features, how.all_features, how.default_features),
        .built => |b| b.what,
        .fresh, .verdicts => null,
    };
    if (what) |build_of| {
        if (!builtin.is_test) {
            const home = try userHome();
            const corpus = try files.corpus(a);
            const below: library_names.Place = try .of(
                a,
                io,
                home,
                try session.pinned(a),
                options,
                try @import("replay.zig").identity(a, io, corpus),
            );
            const record = try a.create(Settled);
            record.* = .of(
                io,
                home,
                below.key,
                try @import("../store/artifact_cache.zig").compilerId(io),
                &ready,
                dir,
                file,
                build_of,
            );
            const compared = try reuseSettled(
                a,
                io,
                record,
                try record.holds(a, corpus, ready.reader(io), .{ .pool = workers }),
                how,
                ready.plan,
                dir,
                file,
                messages,
            );
            if (cache.project_root) |root| {
                try witness.note(try fs.path.join(a, &.{ root, "project.bl" }));
                try witness.note(try fs.path.join(a, &.{ root, "blaze.lock" }));
            }
            // Macros read it.
            for (ready.plan.units) |u| {
                if (file == null) {
                    for ([_]S{ "Cargo.toml", "package.bl" }) |of_package| {
                        try witness.note(try fs.path.join(a, &.{ u.package.dir, of_package }));
                    }
                }
            }
            settling = .{ .record = record, .compared = compared, .witness = witness };
        }
    }
    var own: Own = .{};
    const mixed = ready.plan.mixed(options.target);
    if (mixed) {
        const loaded = if (scripts) |*s| s.making.loaded else null;
        if (scripts) |*s| s.making.loaded = null;
        own = try here(
            a,
            io,
            loaded,
            try ready.half(a, options.host, &.{}),
            project_options,
            cache.src_dir,
            dir,
            fs.path.stem(real),
            messages,
            how,
        );
        ready = try ready.half(a, options.target, own.faces);
    }
    // Tests write packages that need no library.
    if (!builtin.is_test and shared == null) {
        lib = if (active) |x|
            try x.library(a, io, options)
        else
            (if (scripts) |*s| (if (target == Target.host) s.making.loaded else null) else null) orelse blk: {
                const loaded_library = try a.create(Library);
                loaded_library.* = try Library.load(a, backing, io, options, workers);
                break :blk loaded_library;
            };
        if (lib.?.refused) |err| {
            try messages.print("the library is read again, because its image is refused: {t}\n", .{err});
        }
    }
    // The caller keeps what a shared one learns, and calls `leave` before `a` ends.
    const all = lib orelse shared;
    var above = project_options;
    if (all) |loaded_library| {
        above.kept = .{ .library = loaded_library, .published = cache.src_dir };
        // The image holds one plan, and a mixed one is checked as two.
        if ((how.from == .kept or how.from == .built) and !mixed) {
            if (settling) |s| {
                const image = try a.create(ProgramImage);
                image.* = .{ .key = s.record.key, .compared = s.compared, .witness = witness };
                above.program = image;
            }
        }
    }
    errdefer if (above.program) |p| p.close();
    const reading = now();
    var opened_package = try ready.open(a, all, io, above, if (settling != null) witness else null);
    errdefer opened_package.release();
    if (opened_package.plan.macros) |m| {
        if (m.sawAll()) {
            settling = null;
        }
    }
    if (all) |loaded_library| {
        if (loaded_library.dependencies) |d| {
            if (d.refused) |err| {
                try messages.print("the dependencies are read again, because their image is refused: {t}\n", .{err});
            }
        }
    }
    if (all) |loaded_library| {
        if (loaded_library.dependencies) |d| {
            for (d.db.crates.unkept, 0..) |c, i| {
                if (d.bodies.refusal(i)) |err| {
                    try messages.print("the bodies of {s} are checked again, because their file is refused: {t}\n", .{
                        c.options.name,
                        err,
                    });
                }
            }
        }
    }
    const mapped = if (above.program) |x| x.db else null;
    if (above.program) |x| {
        if (x.refused) |err| {
            try messages.print("the package is read again, because its image is refused: {t}\n", .{err});
        }
    }
    const db = mapped orelse blk: {
        const db = try a.create(session.Database);
        db.* = try opened_package.front.queries(@intCast(workers.threadCount()));
        break :blk db;
    };
    const built = now();
    if (timing()) debug.print("us package parse and names {d}\n", .{(built - reading) / 1000});
    return .{
        .dir = dir,
        .name = fs.path.stem(real),
        .alone = file != null,
        .package = opened_package,
        .db = db,
        .library = lib,
        .settling = settling,
        .own = own,
        .program = above.program,
        .start = start,
        .built = built,
    };
}

/// Turns a settled check result into the `Settled.Compared` fed to `ProgramImage`, or `error.Unchanged` when the
/// previous check or built programs can be returned directly.
fn reuseSettled(
    a: A,
    io: Io,
    record: *Settled,
    held: Settled.Held,
    how: How,
    ready_plan: session.Plan,
    dir: S,
    file: ?S,
    messages: *Io.Writer,
) !?Settled.Compared {
    return switch (held) {
        .yes => reuse: {
            if (how.from == .built and !record.outputs_settled) {
                break :reuse .{ .files = record.known, .edited = .empty };
            }
            if (how.tests and how.from == .built and !try passed.ready(a, io, record.built.made, how.select)) {
                how.from.built.unread = true;
                break :reuse .{ .files = record.known, .edited = .empty };
            }
            if (how.from == .built) {
                how.from.built.dir = dir;
                how.from.built.alone = file != null;
                how.from.built.programs = record.built;
                if (how.tests) how.from.built.test_plan = ready_plan;
            }
            if (how.from == .kept and record.unchecked_lints) try messages.writeAll(lint_warning);
            return error.Unchanged;
        },
        .no => null,
        .edited => |x| x,
    };
}

/// Checks the build scripts, the macro crates and what they use, with the library of this system. Each library's image
/// has one address, so this one is closed before the target's is opened.
fn here(
    a: A,
    io: Io,
    loaded: ?*Library,
    ready: project.Ready,
    options: project.Options,
    published: S,
    dir: S,
    name: S,
    w: *Io.Writer,
    how: How,
) !Own {
    var o = options;
    o.graph.target = o.graph.host;
    var arena = heap.ArenaAllocator.init(general);
    defer arena.deinit();
    const scratch = arena.allocator();
    const lib: ?*Library = loaded orelse if (builtin.is_test) null else blk: {
        const l = try scratch.create(Library);
        l.* = try Library.load(scratch, general, io, o.graph, o.pool);
        break :blk l;
    };
    defer if (lib) |l| {
        keep(l, w);
        l.close();
    };
    if (lib) |l| o.kept = .{ .library = l, .published = published };
    var p = try ready.open(scratch, lib, io, o, null);
    defer p.release();
    const db = try scratch.create(session.Database);
    db.* = try p.front.queries(@intCast(o.pool.?.threadCount()));
    var relief = if (lib) |l| if (l.dependencies) |*d| try d.relief(a, general) else null else null;
    const found = try verdicts.judge(
        scratch,
        general,
        io,
        db,
        try p.crates(scratch),
        &p.plan,
        if (how.from == .fresh) null else placed(lib),
        null,
        .{ .pool = o.pool },
        how.depth,
        if (relief) |*r| r.pause() else null,
        null,
    );
    if (found.status() != 0) try report.diagnose(scratch, w, dir, name, found, how.rows, db);
    const stopped = try a.dupe(report.Where, try report.places(scratch, found));
    for (stopped) |*at| at.file = try a.dupe(u8, at.file);
    const faces = try a.alloc(?S, p.plan.units.len);
    for (faces, p.plan.units, p.plan.built) |*face, u, built| {
        face.* = if (built != null and u.target.kind == .proc_macro)
            try @import("../rust/host/macros.zig").face(a, built.?)
        else
            null;
    }
    return .{ .faces = faces, .status = found.status(), .stopped = stopped };
}

fn placed(lib: ?*const Library) ?verdicts.At {
    const l = lib orelse return null;
    const place = l.place orelse return null;
    return .{ .home = place.home, .base = place.key, .contents = if (l.dependencies) |d| d.contents else &.{} };
}

/// Leaves the next build what this one found out about the library. The build is done, so a failure only costs time.
pub fn keep(l: *Library, w: *Io.Writer) void {
    if (l.dependencies) |d| {
        for (d.db.records, d.db.crates.unkept) |record, c| {
            var n: u32 = 0;
            for (record) |file| {
                if (file) |r| {
                    n += r.missed.load(.monotonic);
                }
            }
            if (n != 0) {
                w.print(
                    "{d} bodies of {s} were checked again, because their file does not fit this compiler; it is written again\n",
                    .{ n, c.options.name },
                ) catch {};
            }
        }
    }
    if (l.keep(general)) |_| {} else |err| w.print("the image of the library is not written: {t}\n", .{err}) catch {};
}

/// What `check` checks for.
pub const checked: Target = Target.parse(graph.machine).?;

/// Why a package was not looked at. What this machine lacks is named with the place where it belongs.
fn notDone(a: A, w: *Io.Writer, what: S, dir: S, err: anyerror) !void {
    try w.print("not {s}: {s}: ", .{ what, dir });
    switch (err) {
        error.MissingLibrarySource => try w.print(
            "the source of the standard library is not on this machine. It belongs in {s}\n",
            .{try session.pinned(a)},
        ),
        error.MissingScriptCompiler => try w.print(
            "the build scripts of the standard library run first and get Zig {s} as their C compiler, which is not on this machine. It belongs in {s}\n",
            .{
                builtin.zig_version_string,
                try @import("../rust/host/mod.zig").images.Parts.compiler(a, try userHome()),
            },
        ),
        else => try w.print("{t}\n", .{err}),
    }
}

fn loadFailure(a: A, w: *Io.Writer, rows: ?*Rows, action: S, dir: S, err: anyerror) !u8 {
    if (err == error.BuildScriptInBlaze2027) return 1;
    if (rows) |result| try result.add(.{ .file = dir, .code = "incomplete", .message = @errorName(err) });
    try notDone(a, w, action, dir, err);
    return 2;
}

pub const Command = union(enum) {
    commands: struct { filter: S, collect: *const fn (A, Io, *Io.Writer, *Rows, S) anyerror!u8 },
    check: CheckOptions,
    build: BuildOptions,
    tests: struct { options: TestOptions, args: []const S },

    pub const Result = struct { status: u8, rows: Rows };

    pub fn execute(command: Command, io: Io, w: *Io.Writer, initial: Rows) !Result {
        var rows = initial;
        const status = switch (command) {
            .commands => |o| try o.collect(rows.a, io, w, &rows, o.filter),
            .check => |o| try checkWith(io, checked, o, w, &rows),
            .build => |o| try buildRows(io, o, w, &rows),
            .tests => |o| try runTestsRows(io, o.options, o.args, w, &rows),
        };
        return .{ .status = status, .rows = rows };
    }
};

/// 0 when every body was checked, 1 for an error, 2 when something was skipped or a system library is not here.
pub fn check(io: Io, dir: S, from: From, w: *Io.Writer) !u8 {
    return checkRows(io, dir, from, w, null, false);
}

/// `stays`: see `BuildOptions`.
pub fn checkRows(io: Io, dir: S, from: From, w: *Io.Writer, requested: ?*Rows, stays: bool) !u8 {
    return checkTarget(io, dir, checked, from, w, requested, stays);
}

pub fn checkTarget(io: Io, dir: S, target: Target, from: From, w: *Io.Writer, requested: ?*Rows, stays: bool) !u8 {
    return checkWith(io, target, .{ .dir = dir, .from = from, .stays = stays }, w, requested);
}

const lint_warning =
    "warning: blaze check does not enforce every Rust lint set to deny or forbid in this project. Check those lints with the Rust toolchain.\n";

fn uncheckedLints(p: *const project.Package) bool {
    for (p.roots) |i| {
        const u = &p.plan.units[i];
        if (!u.primary or u.edition.isBlaze()) continue;
        if (u.package.unchecked_lints) return true;
        const c = p.plan.built[i] orelse continue;
        if (c.unchecked_lints) return true;
    }
    return false;
}

fn checkWith(io: Io, target: Target, o: CheckOptions, w: *Io.Writer, requested: ?*Rows) !u8 {
    const dir = o.dir;
    const stays = o.stays;
    var arena: Arena = .init(scratchBacking());
    defer arena.deinit();
    const a = arena.allocator();
    var local: Rows = .{ .a = a, .count_only = true };
    const rows = requested orelse &local;
    const lease = try acquire(io);
    defer lease.release();
    const l = load(a, io, testLibrary(), dir, target, lease.pool, w, .{
        .rows = rows,
        .from = o.from,
        .depth = .flow,
        .features = o.features,
        .all_features = o.all_features,
        .default_features = o.default_features,
        .rust_version = o.rust_version,
    }) catch |err| {
        if (err == error.Unchanged) return 0;
        return loadFailure(a, w, rows, "checked", dir, err);
    };
    defer if (l.library) |x| done(x, w, stays);
    // It lies above the library.
    defer if (l.program) |p| p.close();
    try report.diagnose(a, w, l.dir, l.name, l.report, rows, l.db);
    const lacks = try l.package.without(a);
    try report.without(w, lacks);
    for (lacks) |lack| try rows.add(.{ .crate = lack.crate, .code = "missing_library", .message = lack.library });
    const status = l.report.status();
    const unchecked = uncheckedLints(&l.package);
    if (unchecked) try w.writeAll(lint_warning);
    if (status == 0 and lacks.len == 0) {
        if (l.settling) |s| s.record.unchecked_lints = unchecked;
        if (l.settling) |s| {
            s.record.keep(a, l.library.?.uses, s.witness, try l.package.made(a), null) catch |err|
                try w.print("the next check reads all of this again, because its record is not written: {t}\n", .{err});
        }
        if (l.settling != null) {
            if (l.program) |p| {
                try w.flush();
                var front = l.package.front;
                p.keep(a, general, l.library.?, &front, l.db, &l.report, lease.pool.threadCount()) catch |err|
                    try w.print(
                        "the next check reads the package again, because its image is not written: {t}\n",
                        .{err},
                    );
            }
        }
    }
    try w.flush();
    return if (status == 0 and lacks.len != 0) 2 else status;
}

/// Run an item query while the package and the library it borrows are live.
pub fn inspect(a: A, io: Io, dir: S, member: ?S, w: *Io.Writer, request: anytype) !u8 {
    return inspectTarget(a, io, dir, member, checked, w, request);
}

pub fn inspectTarget(a: A, io: Io, dir: S, member: ?S, target: Target, w: *Io.Writer, request: anytype) !u8 {
    const lease = try acquire(io);
    defer lease.release();
    var opened = openQueries(a, io, testLibrary(), dir, target, lease.pool, w, .{
        .from = .fresh,
        .goal = .items,
        .member = member,
        .depth = .types,
    }) catch |err| {
        if (err == error.NoItemTarget) {
            try w.print(
                "no target for {s}. Use -p with a workspace member that has a library or binary.\n",
                .{member orelse dir},
            );
            return 1;
        }
        try notDone(a, w, read_word, dir, err);
        return 2;
    };
    defer if (opened.library) |l| {
        keep(l, w);
        l.close();
    };
    const p = &opened.package;
    defer p.release();
    var roots: ArrayList(*const names.Crate) = .empty;
    for (p.roots) |i| {
        const c = p.plan.built[i] orelse {
            try w.print("could not read {s}. Check its crate root with blaze check.\n", .{p.plan.units[i].crate_name});
            return 2;
        };
        try roots.append(a, c);
    }
    var q = opened.db.worker(a, 0);
    q.query_scratch = general;
    defer @import("../rust/body/mod.zig").stored.release(&q);
    q.current = roots.items[0].options.id;
    q.buildWholeIndex() catch |err| {
        if (err != error.Reported or !q.db.indexed) return err;
        try w.writeAll("Some impls could not be indexed. Run blaze check to see their errors.\n");
    };
    return request.write(a, opened.dir, roots.items, &q, w) catch |err| {
        if (q.behind(err)) |fault| {
            try w.print(
                "Cannot read the declaration ({s}). Run blaze check to see the source.\n",
                .{q.text(fault.reason)},
            );
            return 2;
        }
        return err;
    };
}

const Words = struct {
    args: []const S,
    index: usize = 0,

    fn nonempty(words: *Words) ?S {
        const word = words.next() orelse return null;
        return if (word.len == 0) null else word;
    }

    fn next(words: *Words) ?S {
        if (words.index == words.args.len) return null;
        defer words.index += 1;
        return words.args[words.index];
    }
};

const FeatureArgs = struct {
    list: ArrayList(S) = .empty,
    all_features: bool = false,
    no_default_features: bool = false,

    const Match = enum { consumed, unmatched, invalid };
    const Flag = enum {
        @"--features",
        @"--all-features",
        @"--no-default-features",
    };

    fn take(self: *FeatureArgs, a: A, arg: S, words: *Words) A.Error!Match {
        const flag = meta.stringToEnum(Flag, arg) orelse return .unmatched;
        switch (flag) {
            .@"--all-features" => {
                if (self.all_features) return .invalid;
                self.all_features = true;
            },
            .@"--no-default-features" => {
                if (self.no_default_features) return .invalid;
                self.no_default_features = true;
            },
            .@"--features" => {
                const raw = words.nonempty() orelse return .invalid;
                if (raw[0] == '-') return .invalid;
                const before = self.list.items.len;
                var it = std.mem.tokenizeAny(u8, raw, ", \t\r\n");
                while (it.next()) |name| {
                    if (name[0] == '-') return .invalid;
                    try self.list.append(a, name);
                }
                if (self.list.items.len == before) return .invalid;
            },
        }
        return .consumed;
    }

    fn apply(self: FeatureArgs, target: anytype) void {
        target.features = self.list.items;
        target.all_features = self.all_features;
        target.default_features = !self.no_default_features;
    }
};

fn featureKey(a: A, features: []const S, all_features: bool, default_features: bool) !S {
    if (default_features and !all_features and features.len == 0) return "";
    var out: Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    if (!default_features) try w.writeAll("no-default ");
    if (all_features) try w.writeAll("all-features ");
    if (features.len != 0) {
        const sorted = try a.dupe(S, features);
        std.mem.sort(S, sorted, {}, struct {
            fn less(_: void, lhs: S, rhs: S) bool {
                return std.mem.order(u8, lhs, rhs) == .lt;
            }
        }.less);
        try w.writeAll("features ");
        var prev: ?S = null;
        for (sorted) |name| {
            if (prev) |p| if (std.mem.eql(u8, p, name)) continue;
            prev = name;
            try w.print("{d}:{s} ", .{ name.len, name });
        }
    }
    return out.written();
}

fn binKey(a: A, bins: []const S) !S {
    if (bins.len == 0) return "";
    const sorted = try a.dupe(S, bins);
    std.mem.sort(S, sorted, {}, struct {
        fn less(_: void, lhs: S, rhs: S) bool {
            return std.mem.order(u8, lhs, rhs) == .lt;
        }
    }.less);
    var out: Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeAll("bins ");
    var prev: ?S = null;
    for (sorted) |name| {
        if (prev) |p| if (std.mem.eql(u8, p, name)) continue;
        prev = name;
        try w.print("{d}:{s} ", .{ name.len, name });
    }
    return out.written();
}

fn checkIdentity(a: A, features: []const S, all_features: bool, default_features: bool) !S {
    const key = try featureKey(a, features, all_features, default_features);
    return if (key.len == 0) "" else fmt.allocPrint(a, "check {s}", .{key});
}

pub const Rename = struct { id: S, label: S };

/// One selected crate, one checked fix. The rows writer still owns the
/// stale-source check, the grant and the transaction across files.
pub fn renameRows(io: Io, request: Rename, w: *Io.Writer, rows: *Rows) !u8 {
    var arena = heap.ArenaAllocator.init(scratchBacking());
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try acquire(io);
    defer lease.release();
    const options: WorldOptions = .{ .dir = "." };
    var asking: Records = .{ .o = &options };
    const l = try load(a, io, null, ".", checked, lease.pool, w, .{
        .from = .verdicts,
        .depth = .flow,
        .goal = .main,
        .records = &asking,
    });
    defer if (l.library) |lib| done(lib, w, false);
    if (l.report.status() != 0) {
        try report.flat(a, w, l.dir, l.report);
        return l.report.status();
    }
    if (asking.asked.len != 1) {
        try w.writeAll("rename needs one package. Run it in the package directory.\n");
        return 2;
    }
    const records = try asking.asked[0].made;
    if (try records.outline.broken()) |why| {
        try w.print("cannot rename with incomplete records: {s}\n", .{why});
        return 2;
    }
    const edits = switch (try records.rename(a, request.id, request.label)) {
        .refusal => |why| {
            try w.print("cannot rename {s}: {s}\n", .{ request.id, why });
            return 1;
        },
        .edits => |edits| edits,
    };
    const result = try @import("recheck.zig").trial(a, records.outline.c, edits, l.db);
    if (result.status() != 0) {
        try w.writeAll("the renamed crate did not pass its check\n");
        try report.flat(a, w, l.dir, result);
        return result.status();
    }
    try rows.add(.{ .code = "rename", .message = request.id, .fixes = &.{.{
        .name = request.label,
        .edits = edits,
        .kind = .sure,
        .outcome = .checks,
        .scope = "current crate",
    }} });
    return 0;
}

pub const WorldOptions = struct {
    dir: S,
    bin: ?S = null,
    graphs: bool = false,
    facts: ?rust_world.fact.Request = null,
    duplicates: bool = false,
    /// Follow references to bodies outside the selected crate.
    reached: bool = false,
    /// Beside the default ones.
    features: []const S = &.{},
    all_features: bool = false,
    default_features: bool = true,
    /// Each crate that `test` builds, one record after the other.
    tests: bool = false,
    both: bool = false,

    /// Null for what the usage does not have.
    pub fn parse(a: A, args: []const S) !?WorldOptions {
        var o: WorldOptions = .{ .dir = "" };
        var feature_args: FeatureArgs = .{};
        var words: Words = .{ .args = args };
        const Flag = enum {
            @"--definition",
            @"--graphs",
            @"--duplicates",
            @"--reached",
            @"--tests",
            @"--both",
            @"--bin",
        };
        while (words.next()) |arg| {
            switch (try feature_args.take(a, arg, &words)) {
                .consumed => continue,
                .invalid => return null,
                .unmatched => {},
            }
            if (std.mem.eql(u8, arg, "--facts") or std.mem.startsWith(u8, arg, "--facts=")) {
                if (o.facts != null) return null;
                o.facts = .{
                    .kind = if (arg.len == "--facts".len)
                        null
                    else
                        meta.stringToEnum(rust_world.fact.Kind, arg["--facts=".len..]) orelse return null,
                };
                continue;
            }
            const flag = meta.stringToEnum(Flag, arg) orelse {
                if (o.dir.len != 0 or arg.len == 0 or arg[0] == '-') return null;
                o.dir = arg;
                continue;
            };
            switch (flag) {
                .@"--definition" => {
                    const request = if (o.facts) |*r| r else return null;
                    if (request.definition != null) return null;
                    request.definition = words.nonempty() orelse return null;
                },
                .@"--graphs" => o.graphs = true,
                .@"--duplicates" => o.duplicates = true,
                .@"--reached" => o.reached = true,
                .@"--tests" => o.tests = true,
                .@"--both" => o.both = true,
                .@"--bin" => {
                    const word = words.nonempty() orelse return null;
                    if (o.bin != null or word[0] == '-') return null;
                    o.bin = word;
                },
            }
        }
        if (o.facts != null and (o.graphs or o.duplicates)) return null;
        feature_args.apply(&o);
        if (o.duplicates and (o.graphs or o.both)) return null;
        return if (o.dir.len == 0 or (o.reached and !o.graphs) or (o.both and (o.graphs or o.tests))) null else o;
    }
};

test "project.commands what blaze world is asked" {
    const t = testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o = (try WorldOptions.parse(
        a,
        &.{ "x", "--features", "a,b", "--reached", "--graphs", "--bin", "p", "--features", "c" },
    )).?;
    try t.expect((try WorldOptions.parse(a, &.{ ".", "--duplicates" })).?.duplicates);
    try t.expectEqual(null, try WorldOptions.parse(a, &.{ ".", "--duplicates", "--graphs" }));
    try t.expectEqualDeep(
        WorldOptions{ .dir = "x", .bin = "p", .graphs = true, .reached = true, .features = &.{ "a", "b", "c" } },
        o,
    );
    try t.expectEqualDeep(WorldOptions{ .dir = "x", .both = true }, (try WorldOptions.parse(a, &.{ "--both", "x" })).?);
    try t.expectEqualDeep(
        WorldOptions{ .dir = "x", .all_features = true, .tests = true },
        (try WorldOptions.parse(a, &.{ "--all-features", "--tests", "x" })).?,
    );
    for ([_][]const S{
        &.{},                                  &.{ "x", "--reached" },
        &.{ "x", "--tests", "--both" },        &.{ "x", "--both", "--graphs" },
        &.{ "x", "y" },                        &.{ "x", "--features" },
        &.{ "x", "--other" },                  &.{"--graphs"},
        &.{ "x", "--bin", "a", "--bin", "b" }, &.{ "x", "--bin", "--graphs" },
    }) |args| {
        try t.expectEqual(null, try WorldOptions.parse(a, args));
    }
}

/// One crate of a package, or of each member of a workspace, as records for a database, see `rust/world/`. All of it is
/// written even where something is wrong or was not checked; then the answer is that of `check`. `o.graphs`: its
/// checked bodies in their place.
pub fn world(io: Io, o: WorldOptions, out: *Io.Writer, w: *Io.Writer) !u8 {
    var arena = heap.ArenaAllocator.init(scratchBacking());
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try acquire(io);
    defer lease.release();
    var library: ?*Library = null;
    defer if (library) |lib| done(lib, w, false);
    const first = try worldPlan(a, io, o, lease.pool, &library, out, w);
    if (!o.both) return first;

    // Dev dependencies and feature resolution can differ. Only the standard library is common.
    if (library) |lib| {
        keep(lib, w);
        lib.leave();
    }
    var tests = o;
    tests.tests = true;
    const second = try worldPlan(a, io, tests, lease.pool, &library, out, w);
    return if (first == 1 or second == 1) 1 else @max(first, second);
}

fn worldPlan(
    a: A,
    io: Io,
    o: WorldOptions,
    workers: *pool.WorkPool,
    library: *?*Library,
    out: *Io.Writer,
    w: *Io.Writer,
) !u8 {
    const dir = o.dir;
    var asking: Records = .{ .o = &o };
    const l = load(a, io, library.*, dir, checked, workers, w, .{
        .from = .verdicts,
        .depth = .flow,
        .goal = if (o.tests) .targets else .main,
        .tests = o.tests,
        .records = &asking,
        .features = o.features,
        .all_features = o.all_features,
        .default_features = o.default_features,
    }) catch |err| {
        try notDone(a, w, read_word, dir, err);
        return 2;
    };
    if (l.library) |lib| library.* = lib;
    const printing = now();
    defer if (timing()) debug.print("us print {d}\n", .{(now() - printing) / 1000});
    if (asking.units.len == 0) return 2;
    for (try rust_world.openClaims(a, asking.asked), 1..) |row, rank| {
        row.claim.rank = rank;
        row.claim.dependents = row.dependents;
    }

    var copies: rust_world.Copies = .{};
    for (asking.units, 0..) |i, n| {
        const unit = l.package.plan.units[i];
        if (o.graphs) {
            try @import("../rust/world/graphs.zig").Graphs.write(
                a,
                l.package.plan.built[i].?,
                l.db,
                if (o.reached) w else null,
                out,
            );
            continue;
        }
        const records = try asking.asked[n].made;
        if (try records.outline.broken()) |what| {
            try w.print("blaze world is wrong here: {s}\n", .{what});
            return 2;
        }
        if (o.facts != null) {
            try records.writeFacts(out);
            continue;
        }
        if (o.duplicates) {
            try copies.collect(a, unit.package.name, &records);
            continue;
        }
        try records.write(
            a,
            .{
                .name = unit.package.name,
                .version = unit.package.version,
                .edition = unit.edition.name(),
                .target = checked.triple(),
                .program = if (unit.target.kind == .bin and !o.tests) unit.target.name else null,
                .tests = if (o.tests) try testsOf(a, unit.target) else null,
            },
            out,
        );
    }
    if (o.duplicates) try copies.write(out);
    try report.flat(a, w, l.dir, l.report);
    return l.report.status();
}

/// Ends the use of a library. A process that ends anyway saves itself the time that closing takes.
pub fn done(l: *Library, w: *Io.Writer, stays: bool) void {
    keep(l, w);
    if (active != null) l.leave() else if (stays) l.close();
}

const samples = @import("../ir/opt.zig").profile;
const passes = @import("../ir/opt.zig").passes;
pub const Inventory = native.Inventory;

pub const Artifact = struct {
    pub const Info = struct {
        digest: S,
        functions: []const native.Inventory.Function,
        size_bytes: u64,
        target: S,
        touches: []const S,
    };
    info: Info,
    bytes: S,

    fn link(inv: native.Inventory, image: *const executable.Image, product: *const mono.Product, name: S) !Artifact {
        const a = inv.a;
        const names_list = switch (image.*) {
            inline else => |*machine| machine.names,
        };
        if (names_list.len != inv.functions.len) return error.InvalidSymbol;
        for (inv.functions, names_list) |*row, symbol| row.name = try a.dupe(u8, symbol);
        const bytes = try image.link(a, product.entry, name);
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(bytes, &digest, .{});
        const target: Target = meta.activeTag(image.*);
        return .{ .bytes = bytes, .info = .{
            .digest = try a.dupe(u8, &fmt.bytesToHex(digest, .lower)),
            .functions = inv.functions,
            .size_bytes = bytes.len,
            .target = target.triple(),
            .touches = try caps.touches(a, product.capabilities),
        } };
    }
};

pub const FunctionRef = mono.FunctionRef;

pub const Compiled = struct { a: A, function: FunctionRef, program: ?Artifact = null };

pub fn sampleProgram(a: A, q: anytype, product: *const mono.Product, target: Target) !samples.Program {
    const symbols = try @import("../rust/mono/symbols.zig").of(
        a,
        q,
        product.owners,
        product.module.functions.items.len,
    );
    return .{ .module = &product.module, .target = target.triple(), .symbols = symbols };
}

const Optimization = struct {
    function: ?FunctionRef = null,
    inventory: ?*Inventory = null,
    goal: native.Goal,
    explanation: ?*native.Explanation = null,
    freeze: ?S = null,
    counts: ?S = null,
    project_samples: bool = false,
    opportunistic: bool = false,
    map: ?*S = null,
    pack_shelf: ?*native.PackShelf = null,

    fn identity(opt: Optimization, a: A, key: S) !S {
        const data = opt.counts orelse return key;
        return fmt.allocPrint(a, "{s} {x} {s}", .{
            if (opt.project_samples) "bodies" else "samples",
            std.hash.Wyhash.hash(0, data),
            key,
        });
    }
};

/// A later pass must see the original argument even if it looks like another flag.
fn expectsValue(args: []const S, i: usize) bool {
    if (i == 0) return false;
    const prev = args[i - 1];
    return std.mem.eql(u8, prev, "--opt") or
        std.mem.eql(u8, prev, "--features") or
        std.mem.eql(u8, prev, "--bin");
}

pub const CheckOptions = struct {
    dir: S,
    from: From,
    stays: bool = false,
    features: []const S = &.{},
    all_features: bool = false,
    default_features: bool = true,
    rust_version: ?[3]u16 = null,
};

pub fn checkOptions(a: A, args: []const S) !?CheckOptions {
    var fresh = false;
    var selected: ?S = null;
    var release: ?[3]u16 = null;
    var feature_args: FeatureArgs = .{};
    var words: Words = .{ .args = args };
    while (words.next()) |arg| {
        switch (try feature_args.take(a, arg, &words)) {
            .consumed => continue,
            .invalid => return null,
            .unmatched => {},
        }
        if (std.mem.eql(u8, arg, "--fresh")) {
            if (fresh) return null;
            fresh = true;
        } else if (std.mem.eql(u8, arg, "--rust-version")) {
            if (release != null) return null;
            release = @import("../rust/names/cfg.zig").version(words.next() orelse return null) orelse return null;
        } else {
            if (selected != null or std.mem.startsWith(u8, arg, "-")) return null;
            selected = arg;
        }
    }
    var o: CheckOptions = .{
        .dir = selected orelse ".",
        .from = if (fresh) .fresh else .kept,
        .rust_version = release,
    };
    feature_args.apply(&o);
    return o;
}

test "rust.check rust-version accepts a single explicit release" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const selected = (try checkOptions(a, &.{ "pkg", "--rust-version", "1.81", "--fresh" })).?;
    try t.expectEqualStrings("pkg", selected.dir);
    try t.expect(selected.from == .fresh);
    try t.expectEqual([3]u16{ 1, 81, 0 }, selected.rust_version.?);
    try t.expectEqual(null, (try checkOptions(a, &.{})).?.rust_version);
    for ([_][]const S{
        &.{"--rust-version"},
        &.{ "--rust-version", "old" },
        &.{ "--rust-version", "1.81", "--rust-version", "1.82" },
    }) |args| {
        try t.expect(try checkOptions(a, args) == null);
    }
}

pub const BuildOptions = struct {
    inventory: ?*Inventory = null,
    /// Return one linked value in the caller's arena without publishing a file.
    result: ?*Compiled = null,
    profile: ?union(enum) { counts: S, map: S } = null,
    script_inputs: ?*ScriptInputs = null,
    explain: ?S = null,
    explain_only: ?S = null,
    /// Also writes what the optimizer gets, for `lab_main.zig`.
    freeze: ?S = null,
    sample_run: bool = false,
    goal: native.Goal = .build,
    /// Passes of the optimizer that the build goes without.
    without: passes.Set = .empty,
    limits: []const caps.Limit = &.{},
    caps_default: ?u16 = null,
    rows: ?*Rows = null,
    /// This process builds more after this, as a session does. The next library needs the address of this one.
    stays: bool = false,
    single_package: bool = false,
    dir: S = ".",
    bins: []const S = &.{},
    /// Only the code of this `#[blaze::module]` function, for a running program.
    module: ?S = null,
    output: ?S = null,
    /// Without it, this machine.
    target: ?Target = null,
    /// The programs that run the package's tests, in place of its own.
    tests: bool = false,
    /// Feature selection for the root package(s).
    features: []const S = &.{},
    all_features: bool = false,
    default_features: bool = true,
    /// Those of them that are to run, or null for all. The programs have all of them in any case.
    select: ?passed.Filter = null,
    /// Skip native codegen and linking for test harnesses whose matched tests all have valid cached passes.
    skip_passed: bool = false,
    /// See `scripts.Command`.
    stored_macros: bool = false,
    /// Resolves with what was published by then, and fetches nothing.
    until: ?S = null,
    /// Builds each program whose crates are clean also when another has an error, for a score. The status stays.
    each: bool = false,

    /// Null when the words do not fit.
    pub fn parse(a: A, args: []const S) !?BuildOptions {
        return parseArgs(a, args, true, true);
    }

    fn parseArgs(a: A, args: []const S, allow_dir: bool, allow_multi_bin: bool) !?BuildOptions {
        var o: BuildOptions = .{};
        var feature_args: FeatureArgs = .{};
        var bin_args: ArrayList(S) = .empty;
        var has_goal = false;
        var given = !allow_dir;
        var words: Words = .{ .args = args };
        const Flag = enum {
            @"--opt",
            @"--target",
            @"--profile",
            @"--profile-map",
            @"--explain",
            @"--explain-only",
            @"--freeze",
            @"--without",
            @"--bin",
            @"--module",
            @"-o",
        };
        while (words.next()) |arg| {
            switch (try feature_args.take(a, arg, &words)) {
                .consumed => continue,
                .invalid => return null,
                .unmatched => {},
            }
            const flag = meta.stringToEnum(Flag, arg) orelse {
                if (given or std.mem.startsWith(u8, arg, "-")) return null;
                given = true;
                o.dir = arg;
                continue;
            };
            const word = words.next() orelse return null;
            switch (flag) {
                .@"--opt" => {
                    if (has_goal) return null;
                    o.goal = meta.stringToEnum(native.Goal, word) orelse return null;
                    has_goal = true;
                },
                .@"--target" => {
                    if (o.target != null) return null;
                    o.target = Target.parse(word) orelse return null;
                },
                .@"--profile", .@"--profile-map" => {
                    if (o.profile != null or word.len == 0 or word[0] == '-') return null;
                    o.profile = if (flag == .@"--profile") .{ .counts = word } else .{ .map = word };
                },
                .@"--explain", .@"--explain-only" => {
                    const slot = if (flag == .@"--explain") &o.explain else &o.explain_only;
                    if (slot.* != null or word.len == 0 or word[0] == '-') return null;
                    slot.* = word;
                },
                .@"--freeze" => o.freeze = if (o.freeze == null) word else return null,
                .@"--without" => {
                    if (o.without.count() != 0) return null;
                    o.without = passes.parse(word) orelse return null;
                },
                .@"--bin" => {
                    if (word.len == 0 or word[0] == '-' or (!allow_multi_bin and bin_args.items.len != 0)) return null;
                    var seen = false;
                    for (bin_args.items) |old| {
                        if (std.mem.eql(u8, old, word)) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) try bin_args.append(a, word);
                },
                .@"--module" => o.module = if (o.module == null) word else return null,
                .@"-o" => o.output = if (o.output == null) word else return null,
            }
        }
        feature_args.apply(&o);
        o.bins = bin_args.items;
        if (o.explain_only != null and o.explain == null) return null;
        if (o.explain != null and o.module != null) return null;
        if (o.freeze != null and (o.goal != .speed or o.module != null)) return null;
        if (o.profile != null and (o.goal != .speed or o.module != null)) return null;
        return if (o.bins.len != 0 and o.module != null) null else o;
    }

    fn withoutKey(o: BuildOptions, a: A) !S {
        return if (o.without.count() == 0) "" else fmt.allocPrint(a, "without {x} ", .{o.without.bits.mask});
    }

    // Both target build scripts and executables depend on the goal. Retain the existing key for ordinary builds.
    fn identity(o: BuildOptions, a: A, target: Target) !S {
        const prefix: S = switch (o.goal) {
            .build => "",
            inline .speed, .size => |goal| @tagName(goal) ++ " ",
        };
        return fmt.allocPrint(a, "{s}{s}{s}{s}{s}{t} {} {} {} {s} {s}{s}{s}", .{
            try o.withoutKey(a),
            if (o.sample_run) "sample-map " else "",
            prefix,
            if (o.single_package) "package " else "",
            try featureKey(a, o.features, o.all_features, o.default_features),
            target,
            o.tests,
            o.stored_macros,
            o.each,
            o.until orelse "",
            try binKey(a, o.bins),
            if (o.module == null) "" else " module ",
            o.module orelse "",
        });
    }
};

/// Writes the package's programs, once every body is checked. Statuses are those of `check`.
pub fn build(io: Io, given: BuildOptions, w: *Io.Writer) !u8 {
    return buildRows(io, given, w, null);
}

pub fn buildRows(io: Io, given: BuildOptions, w: *Io.Writer, requested: ?*Rows) !u8 {
    return buildWith(io, given, w, requested, {});
}

pub fn buildWith(io: Io, given: BuildOptions, w: *Io.Writer, requested: ?*Rows, sink: anytype) !u8 {
    return compile(io, .{ .build = given }, null, w, requested, sink);
}

const grants = @import("grants.zig");
const machine_files = @import("loaded.zig");

const Permissions = struct {
    read: ArrayList(S) = .empty,
    write: ArrayList(S) = .empty,
    env: ArrayList(S) = .empty,
    net: bool = false,
    stdin: bool = false,
    audio: bool = false,

    fn add(self: *Permissions, a: A, grant: grants.Grant) !void {
        switch (grant) {
            .net => self.net = true,
            .stdin => self.stdin = true,
            .audio => self.audio = true,
            .read => |path_name| try self.read.append(a, path_name),
            .write => |path_name| try self.write.append(a, path_name),
            .env => |name| try self.env.append(a, name),
        }
    }

    fn apply(self: Permissions, o: *RunOptions) void {
        o.read = self.read.items;
        o.write = self.write.items;
        o.env = self.env.items;
        o.net = self.net;
        o.stdin = self.stdin;
        o.audio = self.audio;
    }
};

/// `blaze run`'s words before `--`: those of a build, and what the program is given.
pub const RunOptions = struct {
    input_file: ?Io.File = null,
    input: ?S = null,
    output: ?Io.File = null,
    errors: ?Io.File = null,
    /// Generated cells retain their read-only workspace.
    restricted: bool = false,
    stdin: bool = false,
    saved: bool = false,
    build: BuildOptions,
    member: ?S = null,
    net: bool = false,
    audio: bool = false,
    read: []const S = &.{},
    write: []const S = &.{},
    /// Variables of the environment, for a program that does not get all of them.
    env: []const S = &.{},
    /// Of the package of the program.
    variables: @FieldType(confined.May, "variables") = &.{},

    /// Null when the words do not fit.
    pub fn parse(a: A, args: []const S) !?RunOptions {
        var rest: ArrayList(S) = .empty;
        var permissions: Permissions = .{};
        var limits: ArrayList(caps.Limit) = .empty;
        var caps_default: ?u16 = null;
        var o: RunOptions = .{ .build = .{} };
        const Flag = enum { @"-p", @"--package", @"--caps-default", @"--caps", @"--use-grants", @"--grant" };
        var words: Words = .{ .args = args };
        while (words.next()) |arg| {
            if (expectsValue(args, words.index - 1) and std.mem.startsWith(u8, arg, "-")) return null;
            const flag = meta.stringToEnum(Flag, arg) orelse {
                try rest.append(a, arg);
                continue;
            };
            switch (flag) {
                .@"-p", .@"--package" => {
                    const word = words.nonempty() orelse return null;
                    if (o.member != null or word[0] == '-') return null;
                    for (word) |c| if (!std.ascii.isAlphanumeric(c) and c != '_' and c != '-') return null;
                    o.member = word;
                },
                .@"--caps-default" => {
                    if (caps_default != null) return null;
                    caps_default = caps.parseList(words.next() orelse return null) orelse return null;
                },
                .@"--caps" => {
                    const limit = caps.parse(words.next() orelse return null) orelse return null;
                    for (limits.items) |old| if (std.mem.eql(u8, old.package, limit.package)) return null;
                    try limits.append(a, limit);
                },
                .@"--use-grants" => o.saved = if (o.saved) return null else true,
                .@"--grant" => try permissions.add(a, grants.parse(words.next() orelse return null) orelse return null),
            }
        }
        permissions.apply(&o);
        if (o.saved and
            (o.net or o.stdin or o.audio or o.read.len != 0 or o.write.len != 0 or o.env.len != 0 or o.member != null))
        {
            return null;
        }
        o.build = try BuildOptions.parseArgs(a, rest.items, o.member == null, false) orelse return null;
        if (o.build.explain != null or o.build.profile != null) return null;
        o.build.limits = limits.items;
        o.build.caps_default = caps_default;
        return o;
    }

    pub fn loadGrants(o: *RunOptions, a: A, io: Io, name: S) !void {
        const home = try userHome();
        if (!fs.path.isAbsolute(home)) return error.ExpectedAbsoluteHome;
        const file_name = try fs.path.join(a, &.{ home, home_folder, "grants.bl" });
        const bytes = try Io.Dir.cwd().readFileAlloc(io, file_name, a, .limited(64 * 1024));
        if (o.build.bins.len != 1) return error.MissingPinnedBinary;
        const selected = try grants.select(
            a,
            bytes,
            name,
            o.build.dir,
            o.build.bins[0],
        );
        var permissions: Permissions = .{};
        for (selected) |grant| try permissions.add(a, grant);
        permissions.apply(o);
        o.saved = false;
    }
};

fn memberDir(a: A, io: Io, dir: S, name: S, w: *Io.Writer) !?S {
    var cache: graph.Cache = .{ .a = a, .io = io, .index_dir = "", .src_dir = "", .until = null };
    if (try graph.locateProject(a, &cache, dir)) |location| {
        errdefer if (cache.clash.len != 0) w.print("{s}\n", .{cache.clash}) catch {};
        if ((try graph.Project.open(a, &cache, location.root)).find(name)) |member| return member.dir;
        try w.print("no package named `{s}` in this project\n", .{name});
        return null;
    }
    const workspace = try @import("../rust/package/workspace.zig").readSelected(a, io, dir, .all);
    var found: ?S = null;
    for (workspace.roots) |member| {
        if (!std.mem.eql(u8, member.name, name)) continue;
        if (found) |other| {
            try w.print("ambiguous workspace package `{s}`: {s} and {s}\n", .{ name, other, member.dir });
            return null;
        }
        found = member.dir;
    }
    if (found == null) try w.print("no package named `{s}` in this workspace\n", .{name});
    return found;
}

/// Puts the folder of a package of GitHub in the place of its name. True when it was one.
fn fetched(a: A, io: Io, o: *BuildOptions, w: *Io.Writer) !bool {
    const spec = remote.parseRemoteSpec(o.dir) catch {
        try w.print(
            "not a package of GitHub: {s}. Its form is github:OWNER/REPO[@BRANCH, TAG or COMMIT][/FOLDER]\n",
            .{o.dir},
        );
        return error.Diagnosed;
    } orelse return false;
    const at = try checkout(a, io, spec, w);
    try w.print("{s}/{s} at {s}\n", .{ spec.owner, spec.repo, at.commit[0..12] });
    try w.flush();
    o.dir = at.path;
    return true;
}

pub fn checkout(a: A, io: Io, spec: remote.RemoteSpec, w: *Io.Writer) !remote.Checkout {
    var env = try confined.environment(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    return remote.checkout(a, io, &env, try userHome(), spec, w) catch |err|
        return if (err == error.NotFetched) error.Diagnosed else err;
}

/// Builds one program and runs it. After that the status is the program's own.
/// Fetched programs receive only explicit user grants and the runtime baseline.
pub fn run(io: Io, given: RunOptions, args: []const S, w: *Io.Writer) !u8 {
    return compile(io, given, args, w, null, {});
}

fn compile(io: Io, given: RunOptions, launch: ?[]const S, w: *Io.Writer, requested: ?*Rows, sink: anytype) !u8 {
    var run_arena: Arena = .init(scratchBacking());
    defer run_arena.deinit();
    const run_a = run_arena.allocator();
    var local: Rows = .{ .a = run_a, .count_only = true };
    var o = given.build;
    if (launch != null) {
        if (Target.host == null or (o.target orelse Target.host) != Target.host) return error.GapConfinedRunner;
        try confined.supported();
        if (given.member) |name| {
            o.dir = (memberDir(run_a, io, o.dir, name, w) catch |err| {
                try notDone(run_a, w, read_word, o.dir, err);
                return 2;
            }) orelse return 1;
            o.single_package = true;
        }
        if (given.saved) return error.UnresolvedGrants;
    } else o.rows = requested orelse &local;
    const isolated = try fetched(run_a, io, &o, w);
    const others = isolated or given.restricted;
    const saved_left_out = passes.left_out;
    defer passes.left_out = saved_left_out;
    passes.left_out = o.without;
    o.sample_run = launch != null and !others and o.goal != .size and Target.host == .aarch64_macos;
    const lease = try acquire(io);
    // `keep` uses it too.
    defer lease.release();
    const args = launch orelse {
        const made = try make(run_a, io, try store(o), testLibrary(), o, lease.pool, w);
        // The program does not wait for this.
        defer if (made.library) |l| done(l, w, o.stays);
        if (@TypeOf(sink) != void and made.status == 0) {
            for (made.programs) |file| try sink.program(file);
            for (made.modules) |file| try sink.program(file);
        }
        for (made.programs) |file| try w.print("built {s}\n", .{file});
        for (made.modules) |file| try w.print("built {s}\n", .{file});
        try w.flush();
        if (o.script_inputs) |trace| try trace.finish(made.status);
        return made.status;
    };
    const Launch = struct { file: S, package_dir: ?S, variables: @FieldType(confined.May, "variables") };
    const ready: Launch = blk: {
        var build_arena: Arena = .init(scratchBacking());
        defer build_arena.deinit();
        const build_a = build_arena.allocator();
        const made = try make(build_a, io, try store(o), testLibrary(), o, lease.pool, w);
        var library = made.library;
        defer if (library) |l| done(l, w, o.stays);
        if (made.status != 0) return made.status;
        if (made.programs.len != 1) {
            try w.writeAll("the package has several programs: add --bin NAME\n");
            return 1;
        }
        try w.flush();
        if (try machine_files.refused(build_a, io, made.programs[0], w)) return 1;
        // One that others wrote gets only what it was granted.
        const variables: @FieldType(confined.May, "variables") = if (!others)
            if (try unitOf(build_a, made, made.programs[0], false)) |u|
                try dupeEnv(run_a, u.package.env)
            else
                given.variables
        else
            given.variables;
        const file = try run_a.dupe(u8, made.programs[0]);
        const package_dir: ?S = if (made.alone) null else try run_a.dupe(u8, made.dir);
        if (library) |l| {
            library = null;
            done(l, w, true);
        }
        break :blk .{ .file = file, .package_dir = package_dir, .variables = variables };
    };
    var run_options = given;
    run_options.build.sample_run = o.sample_run;
    run_options.variables = ready.variables;
    return runFile(run_a, io, run_options, ready.package_dir, isolated, ready.file, args);
}

/// Session images and fetched programs receive only explicit grants.
pub fn runFile(a: A, io: Io, given: RunOptions, package_dir: ?S, isolated: bool, file: S, args: []const S) !u8 {
    const others = isolated or given.restricted;
    const started: []const S = if (given.restricted and !isolated) &.{"."} else &.{};
    var captured: S = "";
    const status = try confined.run(a, io, .{
        .sample_report = if (given.build.sample_run and package_dir != null) &captured else null,
        .package = if (isolated) null else package_dir,
        .isolated = isolated,
        .protected = if (isolated) try fs.path.join(a, &.{ try userHome(), home_folder }) else null,
        .keep = others,
        .input = if (isolated and !given.stdin) "" else given.input,
        .input_file = given.input_file,
        .output = given.output,
        .errors = given.errors,
        .read = try std.mem.concat(a, S, &.{ started, given.read }),
        .write = given.write,
        .net = given.net or !others,
        // Never without a word, also for the own package: what it plays reaches everybody in the room.
        .audio = given.audio,
        .env = if (others) given.env else null,
        .variables = given.variables,
    }, file, args);
    if (status == 0 and captured.len != 0) {
        const counts = importSamples(a, io, file, captured) catch return status;
        saveSamples(io, package_dir.?, "run-samples", counts) catch {};
    }
    return status;
}

fn importSamples(a: A, io: Io, file: S, captured: S) !S {
    const map_file = try std.mem.concat(a, u8, &.{ file, ".sample-map" });
    const map = try Io.Dir.cwd().readFileAlloc(io, map_file, a, .limited(samples.max_bytes));
    return @import("sample_report.zig").convert(a, map, captured);
}

fn saveSamples(io: Io, root: S, name: S, counts: S) !void {
    const package = try Io.Dir.cwd().openDir(io, root, .{});
    defer package.close(io);
    try publishSamples(io, package, name, counts);
}

pub fn publishSamples(io: Io, package: Io.Dir, name: S, counts: S) !void {
    const dir = try package.createDirPathOpen(io, home_folder, .{ .open_options = .{ .follow_symlinks = false } });
    defer dir.close(io);
    try publication.write(io, dir, name, &.{counts}, .{ .kind = .private });
}

/// Builds the package's tests and runs them, one program after the other. The status is the first that is not 0.
/// Those that passed before and that nothing has changed since stay out: see `passed.zig`.
pub fn runTests(io: Io, asked: TestOptions, args: []const S, w: *Io.Writer) !u8 {
    return runTestsRows(io, asked, args, w, null);
}

fn runTestsRows(io: Io, asked: TestOptions, args: []const S, w: *Io.Writer, requested: ?*Rows) !u8 {
    var run_arena: Arena = .init(scratchBacking());
    defer run_arena.deinit();
    const run_a = run_arena.allocator();
    var local: Rows = .{ .a = run_a, .count_only = true };
    const rows = requested orelse &local;
    var o = asked.build;
    o.rows = rows;
    o.tests = true;
    if (Target.host == null or (o.target orelse Target.host) != Target.host) return error.GapConfinedRunner;
    try confined.supported();
    const lease = try acquire(io);
    // `keep` uses it too.
    defer lease.release();
    if (asked.weak) {
        if (args.len != 0) {
            try w.writeAll("--weak runs all tests: take away what is after --\n");
            return 1;
        }
        if (builtin.os.tag == .windows) return error.GapConfinedRunner;
        var with_rows = asked;
        with_rows.build = o;
        return @import("weak.zig").run(run_a, io, with_rows, lease.pool, w);
    }
    const made = blk: {
        var build_arena: Arena = .init(scratchBacking());
        defer build_arena.deinit();
        const build_a = build_arena.allocator();
        o.select = try passed.Filter.of(build_a, args);
        o.skip_passed = !asked.rerun and
            !asked.list and
            !asked.inventory and
            asked.events == null and
            asked.trial == null and
            o.select != null;
        const built = try make(build_a, io, try store(o), testLibrary(), o, lease.pool, w);
        var library = built.library;
        defer if (library) |l| done(l, w, o.stays);
        if (built.status != 0) return built.status;
        const detached = try detachForRun(run_a, built);
        if (library) |l| {
            library = null;
            done(l, w, true);
        }
        break :blk detached;
    };
    o.select = null;
    o.skip_passed = false;
    var with_rows = asked;
    with_rows.build = o;
    return runMade(run_a, io, made, with_rows, args, w);
}

fn dupeStrings(a: A, list: []const S) ![]const S {
    if (list.len == 0) return &.{};
    const out = try a.alloc(S, list.len);
    for (out, list) |*to, item| to.* = try a.dupe(u8, item);
    return out;
}

fn dupeEnv(a: A, list: @FieldType(confined.May, "variables")) !@FieldType(confined.May, "variables") {
    if (list.len == 0) return &.{};
    const Entry = meta.Elem(@FieldType(confined.May, "variables"));
    const out = try a.alloc(Entry, list.len);
    for (out, list) |*to, item| to.* = .{ .name = try a.dupe(u8, item.name), .value = try a.dupe(u8, item.value) };
    return out;
}

/// Copies only the paths and unit metadata `runMade` and `runSuites` read,
/// allowing the build arena and loaded compiler database to be freed first.
fn detachForRun(a: A, made: Made) !Made {
    const plan: ?session.Plan = if (made.plan) |p| blk: {
        const PackageMeta = @FieldType(project.Unit, "package");
        const TargetMeta = @FieldType(project.Unit, "target");
        var packages: std.StringHashMapUnmanaged(PackageMeta) = .empty;
        const units = try a.alloc(project.Unit, p.units.len);
        for (units, p.units) |*to, u| {
            const slot = try packages.getOrPut(a, u.package.dir);
            if (!slot.found_existing) {
                const targets = try a.alloc(TargetMeta, u.package.targets.len);
                for (targets, u.package.targets) |*dst, src| {
                    dst.* = .{ .name = try a.dupe(u8, src.name), .path = "", .kind = src.kind, .tests = src.tests };
                }
                const dir = try a.dupe(u8, u.package.dir);
                slot.key_ptr.* = dir;
                slot.value_ptr.* = .{
                    .name = "",
                    .version = "",
                    .dir = dir,
                    .targets = targets,
                    .env = try dupeEnv(a, u.package.env),
                    .test_writes = .{
                        .root = try a.dupe(u8, u.package.test_writes.root),
                        .paths = try dupeStrings(a, u.package.test_writes.paths),
                        .project = u.package.test_writes.project,
                    },
                };
            }
            to.* = .{
                .package = slot.value_ptr.*,
                .target = .{
                    .name = try a.dupe(u8, u.target.name),
                    .path = "",
                    .kind = u.target.kind,
                    .tests = u.target.tests,
                },
                .crate_name = "",
                .root = "",
                .edition = u.edition,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = u.host,
                .harness = u.harness,
            };
        }
        break :blk .{ .units = units, .needed = &.{}, .built = &.{}, .ns = &.{}, .instructions = &.{} };
    } else null;
    return .{
        .status = made.status,
        .dir = try a.dupe(u8, made.dir),
        .alone = made.alone,
        .programs = try dupeStrings(a, made.programs),
        .kept = if (made.kept.len == 0) &.{} else try a.dupe(usize, made.kept),
        .started = try dupeStrings(a, made.started),
        .modules = try dupeStrings(a, made.modules),
        .plan = plan,
        .times = made.times,
    };
}

fn appendStopped(a: A, to: *ArrayList(report.Where), from: []const report.Where) !void {
    try to.ensureUnusedCapacity(a, from.len);
    for (from) |at| to.appendAssumeCapacity(.{ .file = try a.dupe(u8, at.file), .line = at.line });
}

fn runMade(a: A, io: Io, made: Made, asked: TestOptions, args: []const S, w: *Io.Writer) !u8 {
    var status: u8 = 0;
    if (made.plan) |plan| {
        for (try ownHarnesses(a, plan.units, asked.build.dir)) |name| {
            if (!matchesTarget(asked.build.bins, name)) continue;
            if (asked.build.rows) |result| {
                try result.add(.{ .crate = name, .code = "incomplete", .message = "has its own test harness" });
            }
            try w.print("not run: `{s}` has its own test harness\n", .{name});
            status = 2;
        }
    }
    const running = now();
    var inventory: ?passed.Inventory = null;
    if (asked.events) |out| {
        inventory = passed.Inventory.open(a, io, made.programs, args, out, asked.list) catch |err| {
            if (err != error.InventoryRequiresNameFilters) return err;
            try w.writeAll("test inventory accepts only test names and --exact after --\n");
            return 2;
        };
        inventory.?.complete = status == 0;
    }
    const said = if (asked.list) 0 else try runSuites(a, io, made, asked, args, w, if (inventory) |*inv| inv else null);
    if (status == 0) status = said;
    if (inventory) |*inv| try inv.finish(status, asked.list);
    if (timing()) {
        debug.print("us lower {d} native {d} link and write {d} run {d}\n", .{
            made.times.lower / 1000,
            made.times.native / 1000,
            made.times.write / 1000,
            (now() - running) / 1000,
        });
    }
    return status;
}

fn reportKept(w: *Io.Writer, count: usize, file: S) !void {
    try w.print(
        "{d} {s} not run in {s}: passed before, and nothing they use has changed (--rerun runs them)\n",
        .{ count, if (count == 1) "test" else "tests", fs.path.basename(file) },
    );
}

pub fn runSuites(
    a: A,
    io: Io,
    made: Made,
    asked: TestOptions,
    args: []const S,
    w: *Io.Writer,
    inventory: ?*passed.Inventory,
) !u8 {
    assert(made.kept.len == 0 or made.kept.len == made.programs.len);
    if (asked.why) for (made.started) |exe| try passed.explainProgram(a, io, exe, w);
    var status: u8 = 0;
    var sampled: ArrayList(u8) = .empty;
    for (made.programs, 0..) |file, i| {
        if (asked.trial != null and status != 0) break;
        if (i < made.kept.len and made.kept[i] != 0) {
            assert(inventory == null);
            assert(!asked.rerun);
            try reportKept(w, made.kept[i], file);
            continue;
        }
        const unit = try unitOf(a, made, file, true);
        const env = try testEnvironment(a, io, made, unit);
        const guard = try passed.lock(a, io, file);
        defer guard.close(io);
        if (inventory) |inv| try inv.verify(io, file, i);
        var p = try passed.plan(
            a,
            io,
            file,
            args,
            &env,
            asked.rerun,
            if (made.alone) "." else made.dir,
            asked.build.goal,
        );
        if (asked.why) {
            if (p) |*x| {
                x.why = w;
                for (x.record.tests, x.takes) |t, takes| {
                    if (takes) {
                        if (t.outside) |why| try w.print("{s} runs every time: {s}\n", .{ t.path, why });
                    }
                }
            }
        }
        if (p) |x| {
            if (x.left != 0) {
                try reportKept(w, x.left, file);
                if (x.rest == 0) {
                    if (inventory) |inv| try inv.report(a, io, file, i, p, null, 0);
                    continue;
                }
            }
        }
        if (try machine_files.refused(a, io, file, w)) return 1;
        try w.print("running {s}\n", .{file});
        try w.flush();
        var retries: passed.Retries = .{};
        while (true) {
            const folder = try passed.room(a, io, file);
            defer Io.Dir.cwd().deleteTree(io, folder) catch |err|
                debug.print("not removed: {s}: {t}\n", .{ folder, err });
            try passed.tell(a, io, file, p, folder, &retries);
            // Compiled into the program, so it has one place, and `guard` keeps another run of it away.
            var target: ?test_folders.Target = null;
            defer if (target) |*t| t.close(io);
            var writes: ArrayList(S) = .empty;
            if (unit) |u| {
                try writes.appendSlice(a, u.package.test_writes.paths);
                if (u.target.kind == .@"test") {
                    if (test_folders.Target.open(a, io, u.package.dir, u.target.name)) |made_now| {
                        target = made_now;
                        try writes.append(a, made_now.path);
                    } else |err| try w.print(
                        "CARGO_TARGET_TMPDIR of {s} is not made, because `target/blaze/tmp` in the package is reached through a link or cannot be written: {t}\n",
                        .{ u.target.name, err },
                    );
                }
            }
            const launch = now();
            var may: confined.May = .{
                .package = if (made.alone) null else made.dir,
                .write = writes.items,
                .refusal = if (unit) |u| refusalOf(u) else null,
                .keep = if (unit) |u| u.edition == .blaze2027 else false,
                .test_of = made.started,
                .told = folder,
                .variables = if (unit) |u| u.package.env else &.{},
                .quiet = asked.quiet,
                .deadline = asked.trial,
                .input = if (asked.trial != null)
                    ""
                else if (asked.build.rows) |rows|
                    (if (rows.count_only) null else "")
                else
                    null,
            };
            var captured: S = "";
            if (asked.trial == null and !made.alone and asked.build.goal != .size and Target.host == .aarch64_macos) {
                may.sample_report = &captured;
            }
            if (inventory != null and asked.capture == null and !asked.quiet) may.output = Io.File.stderr();
            const said = if (asked.capture) |out|
                try runCaptured(a, io, &may, folder, file, args, out, w)
            else
                try confined.run(a, io, may, file, args);
            if (asked.why) {
                const why = Io.Dir.cwd().readFileAlloc(
                    io,
                    try fs.path.join(a, &.{ folder, "outside" }),
                    a,
                    .limited(1 << 20),
                ) catch |err| if (err == error.FileNotFound) "" else return err;
                try w.writeAll(why);
            }
            if (timing()) debug.print("us confined program {d}\n", .{(now() - launch) / 1000});
            if (said == 86) {
                if (try retries.retry(a, io, file, p, folder)) |name| {
                    try w.print(
                        "{s} will run every time because the fixed scheduler could not safely switch threads. Retrying with the system scheduler.\n",
                        .{name},
                    );
                    try w.flush();
                    continue;
                }
            }
            if (asked.trial != null) {} else if (retries.failed or (p == null and said != 0)) {
                try passed.forget(a, io, file);
            } else if (p) |*x| passed.learn(a, io, file, x, folder) catch |err| {
                try passed.forget(a, io, file);
                try w.print("the next run runs all of these again, because what passed is not written: {t}\n", .{err});
            };
            const verdict: u8 = if (retries.failed) 101 else said;
            if (verdict == 0 and captured.len != 0) {
                const counts = importSamples(a, io, file, captured) catch "";
                if (counts.len <= samples.max_bytes - sampled.items.len) sampled.appendSlice(a, counts) catch {};
            }
            if (inventory) |inv| try inv.report(a, io, file, i, p, folder, verdict);
            if (verdict != 0) if (asked.build.rows) |result| try result.add(.{
                .crate = fs.path.basename(file),
                .file = file,
                .code = "test_failed",
                .message = try fmt.allocPrint(a, "test harness exited with status {d}", .{verdict}),
            });
            if (status == 0) status = verdict;
            break;
        }
    }
    if (sampled.items.len != 0) saveSamples(io, made.dir, "test-samples", sampled.items) catch {};
    return status;
}

/// The unit that a program is of, or with `tests` a test program. Null for a file alone.
fn unitOf(a: A, made: Made, file: S, tests: bool) !?*const project.Unit {
    const plan = made.plan orelse return null;
    if (made.alone) return null;
    const base = fs.path.basename(file);
    const name = std.mem.cutSuffix(u8, base, ".exe") orelse base;
    for (plan.units) |*u| {
        if (u.harness != tests or !tests and u.target.kind != .bin) continue;
        if (std.mem.eql(u8, name, if (tests) try testsOf(a, u.target) else u.target.name)) return u;
    }
    return null;
}

/// What a test program of `unit` is started with, which is part of why its tests may stay out.
fn testEnvironment(a: A, io: Io, made: Made, unit: ?*const project.Unit) !process.Environ.Map {
    return testEnvironmentFor(a, io, made.started, unit);
}

fn testEnvironmentFor(a: A, io: Io, started: []const S, unit: ?*const project.Unit) !process.Environ.Map {
    var env = try confined.environment(a);
    _ = try confined.programPaths(a, io, &env, started);
    if (unit) |u| for (u.package.env) |v| try env.put(v.name, v.value);
    return env;
}

fn refusalOf(u: *const project.Unit) confined.Refusal {
    const root = u.package.test_writes.root;
    return if (u.package.test_writes.project)
        .{ .root = root, .before = "`test_writes: [\"", .after = "\"]` in its package.bl" }
    else
        .{
            .root = root,
            .before = "`test-writes = [\"",
            .after = "\"]` below `[package.metadata.blaze]` in its Cargo.toml",
        };
}

/// Runs a test program with its output in files of `folder`, and hands it on when the program has ended.
fn runCaptured(
    a: A,
    io: Io,
    may: *confined.May,
    folder: S,
    file: S,
    args: []const S,
    out: *Io.Writer,
    w: *Io.Writer,
) !u8 {
    var dir = try Io.Dir.cwd().openDir(io, folder, .{});
    defer dir.close(io);
    const output = try dir.createFile(io, "stdout", .{ .read = true, .exclusive = true });
    defer output.close(io);
    const errors = try dir.createFile(io, "stderr", .{ .read = true, .exclusive = true });
    defer errors.close(io);
    may.input = "";
    may.output = output;
    may.errors = errors;
    const status = confined.run(a, io, may.*, file, args);
    var buf: [8192]u8 = undefined;
    for ([_]Io.File{ output, errors }, [_]*Io.Writer{ out, w }) |f, to| {
        var reader = f.reader(io, &buf);
        _ = try reader.interface.streamRemaining(to);
    }
    return status;
}

/// `blaze test`'s words before `--`: those of a build, and which tests run.
pub const TestOptions = struct {
    capture: ?*Io.Writer = null,
    inventory: bool = false,
    list: bool = false,
    events: ?*Io.Writer = null,
    build: BuildOptions = .{},
    /// Also those that passed and did not change.
    rerun: bool = false,
    /// Says why a test runs every time.
    why: bool = false,
    /// Changes the code instead, and lists what no test notices: `weak.zig`.
    weak: bool = false,
    limit: ?u32 = null,
    /// The code was changed on purpose. The first failure ends the run, and what passes is not recorded.
    trial: ?*confined.Deadline = null,
    /// Nobody sees what the tests print. For tests, whose runner talks through this process's output.
    quiet: bool = false,

    /// Null when the words do not fit.
    pub fn parse(a: A, args: []const S) !?TestOptions {
        var o: TestOptions = .{};
        var rest: ArrayList(S) = .empty;
        for (args, 0..) |arg, i| {
            if (i != 0 and std.mem.eql(u8, args[i - 1], "--limit")) {
                if (o.limit != null) return null;
                o.limit = fmt.parseInt(u32, arg, 10) catch return null;
                continue;
            }
            if (std.mem.eql(u8, arg, "--limit") and !expectsValue(args, i)) {
                if (i + 1 == args.len) return null;
                continue;
            }
            const flag = if (std.mem.eql(u8, arg, "--rerun"))
                &o.rerun
            else if (std.mem.eql(u8, arg, "--weak"))
                &o.weak
            else if (std.mem.eql(u8, arg, "--why"))
                &o.why
            else if (std.mem.eql(u8, arg, "--inventory"))
                &o.inventory
            else if (std.mem.eql(u8, arg, "--list"))
                &o.list
            else {
                try rest.append(a, arg);
                continue;
            };
            if (flag.* or expectsValue(args, i)) return null;
            flag.* = true;
        }
        if (o.inventory and o.list) return null;
        o.build = try BuildOptions.parse(a, rest.items) orelse return null;
        if (o.build.explain != null or o.build.profile != null) return null;
        if (!o.weak and o.limit != null) return null;
        if (o.weak and (o.rerun or o.why or o.inventory or o.list or o.build.output != null or o.build.bins.len != 0)) {
            return null;
        }
        return o;
    }
};

test "rust.check test inventory stays out of the executable identity" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const plain = (try TestOptions.parse(a, &.{ "app", "--bin", "unit" })).?;
    for ([_]S{ "--inventory", "--list" }) |flag| {
        const opt = (try TestOptions.parse(a, &.{ flag, "app", "--bin", "unit" })).?;
        try t.expect(opt.inventory != opt.list);
        try t.expectEqualDeep(plain.build, opt.build);
        try t.expectEqual(null, try TestOptions.parse(a, &.{ flag, flag }));
    }
    try t.expectEqual(null, try TestOptions.parse(a, &.{ "--inventory", "--list" }));
}

test "rust.check weak takes a limit and none of the words that choose tests" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o = (try TestOptions.parse(a, &.{ "--limit", "7", "app", "--weak" })).?;
    try t.expect(o.weak and o.limit == 7);
    try t.expectEqualStrings("app", o.build.dir);
    for ([_][]const S{
        &.{ "--limit", "7" },                           &.{ "--weak", "--limit" }, &.{ "--weak", "--limit", "x" },
        &.{ "--weak", "--limit", "1", "--limit", "2" }, &.{ "--weak", "--weak" },  &.{ "--weak", "--rerun" },
        &.{ "--weak", "--why" },                        &.{ "--weak", "--list" },  &.{ "--weak", "--bin", "a" },
    }) |words| try t.expectEqual(null, try TestOptions.parse(a, words));
}

pub const Made = struct {
    status: u8,
    /// Where something is wrong, was not checked or has no machine code.
    stopped: []const report.Where = &.{},
    dir: S = "",
    alone: bool = false,
    programs: []const S = &.{},
    /// By program in `programs`: tests proved unchanged before native codegen and linking, or 0 when built.
    kept: []const usize = &.{},
    /// The package's own programs, which `programs` start when they are tests.
    started: []const S = &.{},
    /// Code for running programs, one file for each `#[blaze::module]` function.
    modules: []const S = &.{},
    plan: ?session.Plan = null,
    times: Times = .{},
    library: ?*Library = null,

    /// `programs` stay. The next build of this process needs this.
    pub fn close(m: Made, w: *Io.Writer) void {
        const l = m.library orelse return;
        keep(l, w);
        l.close();
    }
};

/// Tests keep machine code beside their own package.
pub fn store(o: BuildOptions) !S {
    return if (builtin.is_test)
        (if (std.mem.endsWith(u8, o.dir, ".rs")) fs.path.dirname(o.dir).? else o.dir)
    else
        userHome();
}

/// `home` holds the machine code of earlier builds. Without `lib`, for this machine, it loads the library.
pub fn make(
    a: A,
    io: Io,
    home: S,
    lib: ?*Library,
    build_options: BuildOptions,
    workers: *pool.WorkPool,
    messages: *Io.Writer,
) !Made {
    const target = build_options.target orelse Target.host orelse return error.GapNativeTarget;
    if (!target.programs() and (build_options.tests or build_options.module != null or build_options.explain != null)) {
        try messages.print(
            "{s} makes a library that its host calls, so --explain, --module and tests do not go with it\n",
            .{target.triple()},
        );
        return .{ .status = 1 };
    }
    var map: ?ProfileMap = null;
    var inventory: native.Inventory = .{ .a = if (build_options.result) |result| result.a else a };
    var optimization = Optimization{
        .freeze = build_options.freeze,
        .function = if (build_options.result) |result| result.function else null,
        .inventory = if (build_options.result != null) &inventory else build_options.inventory,
        .goal = build_options.goal,
    };
    if (build_options.profile) |profile| {
        if (build_options.goal != .speed or build_options.module != null or build_options.tests) {
            return error.InvalidProfileOptions;
        }
        switch (profile) {
            .map => |file| {
                map = .{ .file = file };
                optimization.map = &map.?.template;
            },
            .counts => |file| optimization.counts = if (std.mem.eql(u8, file, "none"))
                null
            else
                Io.Dir.cwd().readFileAlloc(io, file, a, .limited(samples.max_bytes)) catch |err| {
                    try notDone(a, messages, read_word, file, err);
                    return .{ .status = 2 };
                },
        }
    } else if (build_options.goal == .speed and build_options.module == null and !build_options.tests) {
        const file = try fs.path.join(a, &.{ build_options.dir, ".blaze-samples" });
        optimization.counts = Io.Dir.cwd().readFileAlloc(
            io,
            file,
            a,
            .limited(samples.max_bytes),
        ) catch |err| switch (err) {
            error.FileNotFound, error.NotDir => null,
            else => {
                try notDone(a, messages, read_word, file, err);
                return .{ .status = 2 };
            },
        };
        for ([_]S{ "live-samples", "test-samples", "run-samples" }) |name| {
            const sample_file = try fs.path.join(a, &.{ build_options.dir, home_folder, name });
            const window = Io.Dir.cwd().readFileAlloc(io, sample_file, a, .limited(samples.max_bytes)) catch continue;
            optimization.counts = if (optimization.counts) |manual|
                try std.mem.concat(a, u8, &.{ manual, "\n", window })
            else
                window;
        }
        optimization.project_samples = optimization.counts != null;
    }
    var built: Built = .{ .what = try optimization.identity(a, try build_options.identity(a, target)) };
    if (build_options.script_inputs) |trace| trace.options = built.what;
    // The library of a caller has no record of what it used, and `-o` is a place from the current directory.
    // `--freeze` writes a second program, and the record does not cover it.
    // A reused executable has no per-instance capability evidence.
    const audit_caps = build_options.result != null or
        build_options.limits.len != 0 or
        build_options.caps_default != null;
    const from: From = if (lib == null and
        build_options.output == null and
        build_options.freeze == null and
        optimization.map == null and
        optimization.inventory == null and
        build_options.explain == null and
        !audit_caps) .{ .built = &built } else .verdicts;
    const target_bins: []const S = if (target.programs() and
        build_options.result == null and
        build_options.module == null)
        build_options.bins
    else
        &.{};
    var missing_bin: ?S = null;
    const loaded_package = load(a, io, lib, build_options.dir, target, workers, messages, .{
        .select = build_options.select,
        .script_inputs = build_options.script_inputs,
        .rows = build_options.rows,
        .from = from,
        .depth = .graph,
        .bins = target_bins,
        .missing_bin = &missing_bin,
        .single_package = build_options.single_package,
        .tests = build_options.tests,
        .stored_macros = build_options.stored_macros,
        .features = build_options.features,
        .all_features = build_options.all_features,
        .default_features = build_options.default_features,
        .until = build_options.until,
        .opt = build_options.goal,
        .profile = if (build_options.goal == .build or build_options.tests) .dev else .optimized,
    }) catch |err| {
        if (err == error.Unchanged) {
            return .{
                .status = 0,
                .dir = built.dir,
                .alone = built.alone,
                .programs = built.programs.made,
                .started = built.programs.started,
                .modules = built.programs.modules,
                .plan = built.test_plan,
            };
        }
        if (err == error.MissingTarget) {
            assert(missing_bin != null);
            const loc = try sourceLocation(a, io, build_options.dir);
            try reportMissingProgram(messages, build_options.rows, missing_bin.?, loc.dir);
            return .{ .status = 1 };
        }
        return .{ .status = try loadFailure(a, messages, build_options.rows, "built", build_options.dir, err) };
    };
    errdefer if (loaded_package.library) |x| done(x, messages, false);
    defer if (loaded_package.program) |p| p.close();
    try report.diagnose(
        a,
        messages,
        loaded_package.dir,
        loaded_package.name,
        loaded_package.report,
        build_options.rows,
        loaded_package.db,
    );
    // Also after an error: whoever waits for a module tries again when one of these files changes.
    if (build_options.module) |name| {
        if (loaded_package.settling) |settlement| {
            for (loaded_package.package.roots) |unit_index| {
                const unit = loaded_package.package.plan.units[unit_index];
                if (ownLibrary(&unit, loaded_package.dir)) {
                    try writeInputs(
                        a,
                        io,
                        try placeFor(
                            a,
                            io,
                            loaded_package.dir,
                            try fmt.allocPrint(a, "{s}/target/blaze/{s}.{s}.inputs", .{
                                loaded_package.dir,
                                unit.crate_name,
                                name,
                            }),
                        ),
                        settlement.witness,
                    );
                }
            }
        }
    }
    if (loaded_package.own.status != 0) {
        return .{
            .status = loaded_package.own.status,
            .stopped = loaded_package.own.stopped,
            .plan = loaded_package.package.plan,
            .library = loaded_package.library,
        };
    }
    if (!loaded_package.report.starts() and !build_options.each) {
        return .{
            .status = loaded_package.report.status(),
            .stopped = try report.places(a, loaded_package.report),
            .plan = loaded_package.package.plan,
            .library = loaded_package.library,
        };
    }
    if (loaded_package.report.status() == 0) {
        if (loaded_package.settling) |settlement| {
            try settlement.record.noteSources(a, try loaded_package.package.made(a));
            if (loaded_package.program) |p| {
                var front = loaded_package.package.front;
                p.keep(
                    a,
                    general,
                    loaded_package.library.?,
                    &front,
                    loaded_package.db,
                    &loaded_package.report,
                    workers.threadCount(),
                ) catch |err|
                    try messages.print(
                        "the next build reads the package again, because its image is not written: {t}\n",
                        .{err},
                    );
            }
        }
    }
    const clean = try cleanUnits(a, &loaded_package.package.plan, loaded_package.report.runs);
    var bins: ArrayList(usize) = .empty;
    var starts = false;
    for (loaded_package.package.plan.units, 0..) |unit, unit_index| {
        if (build_options.result != null) {
            if (ownLibrary(&unit, loaded_package.dir) and std.mem.eql(u8, unit.package.dir, loaded_package.dir)) {
                try bins.append(a, unit_index);
            }
            continue;
        }
        if (!target.programs()) {
            if (build_options.bins.len == 0 and
                ownLibrary(&unit, loaded_package.dir) and
                std.mem.eql(u8, unit.package.dir, loaded_package.dir))
            {
                try bins.append(a, unit_index);
            }
            continue;
        }
        if (build_options.module != null or
            unit.harness != build_options.tests or
            (unit.target.kind != .bin and !build_options.tests))
        {
            continue;
        }
        if (!matchesTarget(build_options.bins, unit.target.name)) continue;
        starts = starts or unit.target.kind == .@"test";
        try bins.append(a, unit_index);
    }
    if (target_bins.len != 0) {
        for (target_bins) |wanted| {
            const found = for (bins.items) |unit_index| {
                if (std.mem.eql(u8, loaded_package.package.plan.units[unit_index].target.name, wanted)) break true;
            } else false;
            assert(found);
        }
    }
    var entries: []const Def = if (build_options.result != null or
        build_options.tests or
        build_options.bins.len != 0 or
        !target.programs())
        &.{}
    else
        try moduleEntries(a, loaded_package.db, &loaded_package.package, loaded_package.dir, build_options.module);
    if (bins.items.len == 0 and entries.len == 0) {
        if (build_options.module) |name| {
            try messages.print("there is no `#[blaze::module]` function `{s}` in {s}\n", .{ name, loaded_package.dir });
        } else if (build_options.bins.len != 0) {
            try reportMissingProgram(messages, build_options.rows, build_options.bins[0], loaded_package.dir);
            return .{
                .status = 1,
                .plan = loaded_package.package.plan,
                .library = loaded_package.library,
            };
        } else {
            try messages.print("{s} has no {s} to build\n", .{
                loaded_package.dir,
                if (build_options.tests) "tests" else if (target.programs()) "program" else "library",
            });
        }
        // As for cargo, a package without tests has passed them.
        const none = build_options.tests;
        if (!none) {
            if (build_options.rows) |result| {
                try result.add(.{
                    .crate = loaded_package.name,
                    .file = loaded_package.dir,
                    .code = "missing_target",
                    .message = "no matching program to build",
                });
            }
        }
        return .{
            .status = if (none) loaded_package.report.status() else 1,
            .plan = loaded_package.package.plan,
            .library = loaded_package.library,
        };
    }
    const asked = bins.items.len;
    if (starts) {
        for (loaded_package.package.plan.units, 0..) |unit, unit_index| {
            if (project.startsBin(loaded_package.package.plan.units, bins.items[0..asked], unit)) {
                try bins.append(a, unit_index);
            }
        }
    }
    if (entries.len != 0 and !executable.loads(target)) {
        try messages.print("not built: `{s}`: a module can be built for {s} only\n", .{
            loaded_package.db.crates.unkept[entries[0].crate].text(
                loaded_package.db.crates.unkept[entries[0].crate].row(entries[0]).name,
            ),
            Target.aarch64_macos.triple(),
        });
        // Its programs do not need it: they load the module while they run.
        if (asked == 0) return .{ .status = 2, .plan = loaded_package.package.plan, .library = loaded_package.library };
        entries = &.{};
    }
    if (build_options.profile != null and (asked != 1 or entries.len != 0)) {
        try messages.writeAll("A profile describes one program. Select it with --bin NAME.\n");
        return .{ .status = 1, .library = loaded_package.library };
    }
    if (build_options.result != null and
        (asked != 1 or
            entries.len != 0 or
            build_options.bins.len != 0 or
            build_options.tests or
            build_options.goal == .size or
            build_options.profile != null or
            build_options.output != null))
    {
        return error.InvalidTarget;
    }
    if (build_options.explain != null and (bins.items.len != 1 or entries.len != 0 or build_options.tests)) {
        try messages.writeAll("An explanation describes one program. Select it with --bin NAME.\n");
        return .{ .status = 1, .library = loaded_package.library };
    }
    if (build_options.output != null and asked + entries.len != 1) {
        try messages.writeAll("-o names one file, but the package has several: add --bin NAME or --module NAME\n");
        return .{ .status = 1, .library = loaded_package.library };
    }
    if (loaded_package.library) |x| {
        if (x.dependencies) |*d| {
            d.settle(general) catch |err|
                try messages.print("the bodies of the dependencies stay in memory: {t}\n", .{err});
        }
    }
    var made: ArrayList(S) = .empty;
    var kept: ArrayList(usize) = .empty;
    var started: ArrayList(S) = .empty;
    var times = loaded_package.times;
    var status = if (loaded_package.report.starts()) 0 else loaded_package.report.status();
    var stopped: ArrayList(report.Where) = .empty;
    var linked = false;
    var any_skipped = false;
    var earlier_runs = false;
    var shelf_arena: Arena = .init(scratchBacking());
    defer shelf_arena.deinit();
    const multi_target = bins.items.len + entries.len > 1;
    var shelf: instances.Shelf = .{
        .a = shelf_arena.allocator(),
        .io = io,
        .home = home,
        .own = loaded_package.judged,
        .share = multi_target,
    };
    defer shelf.deinit();
    var pack_shelf: native.PackShelf = .{ .backing = scratchBacking(), .a = shelf_arena.allocator() };
    defer pack_shelf.deinit();
    // Build started child binaries before test harnesses so footprint reuse sees fresh child executables.
    for (0..bins.items.len) |step| {
        const bin_index = (step + asked) % bins.items.len;
        const unit_index = bins.items[bin_index];
        if (build_options.each and !clean[unit_index]) continue;
        var target_arena: Arena = .init(scratchBacking());
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const unit = loaded_package.package.plan.units[unit_index];
        const own = unit.target;
        const root_crate = loaded_package.package.plan.built[unit_index].?;
        const name = if (unit.harness) try testsOf(target_a, own) else own.name;
        const policy: ?caps.Policy = if (audit_caps)
            .{
                .limits = build_options.limits,
                .default = build_options.caps_default,
                .plan = &loaded_package.package.plan,
                .root = unit_index,
            }
        else
            null;
        const out = if (build_options.result != null)
            ""
        else
            (if (bin_index < asked) build_options.output else null) orelse blk: {
                // As with Cargo, a test lies in a folder beside the programs: some look for theirs at `../NAME`.
                const place = if (unit.harness)
                    try fs.path.join(target_a, &.{ "deps", name })
                else
                    name;
                break :blk try placeFor(
                    target_a,
                    io,
                    loaded_package.dir,
                    try @import("../rust/package/units.zig").program(a, loaded_package.dir, place, target.triple()),
                );
            };
        var dest: TestOutput = .{
            .file = out,
            .name = name,
            .goal = build_options.goal,
            .select = if (built.unread) null else build_options.select,
        };
        var explanation = native.Explanation{ .filter = build_options.explain_only orelse "" };
        var settings = optimization;
        if (multi_target) settings.pack_shelf = &pack_shelf;
        if (build_options.explain != null) settings.explanation = &explanation;
        const collect = (build_options.tests or build_options.sample_run) and
            target == .aarch64_macos and
            build_options.goal != .size and
            !loaded_package.alone and
            bin_index < asked and
            build_options.output == null;
        if (collect) settings.map = &dest.sampler_map;
        settings.opportunistic = collect;
        const private_crate: ?u32 = if (unit.harness or own.kind != .lib) @backingInt(root_crate.options.id) else null;
        const can_skip = build_options.tests and
            build_options.skip_passed and
            bin_index < asked and
            !built.unread and
            status == 0 and
            target == Target.host and
            build_options.output == null and
            build_options.result == null and
            build_options.explain == null and
            build_options.freeze == null and
            build_options.profile == null and
            optimization.inventory == null and
            dest.select != null;
        const skip: ?SkipCheck = if (can_skip) .{
            .cases = root_crate.cases,
            .started = started.items,
            .unit = if (loaded_package.alone) null else &unit,
            .package = if (loaded_package.alone) "." else loaded_package.dir,
            .allow_inputs = !earlier_runs,
        } else null;
        var target_stopped: ArrayList(report.Where) = .empty;
        const checked_program = try checkedProgram(
            target_a,
            io,
            home,
            target,
            loaded_package.db,
            root_crate,
            workers,
            messages,
            &target_stopped,
            &shelf,
            policy,
            bin_index >= asked,
            settings,
            null,
            if (build_options.tests and bin_index < asked and build_options.output == null) &dest else null,
            skip,
            private_crate,
            if (loaded_package.alone) null else unit.package.dir,
        ) orelse {
            try appendStopped(a, &stopped, target_stopped.items);
            status = 2;
            continue;
        };
        try appendStopped(a, &stopped, target_stopped.items);
        linked = linked or checked_program.linked;
        times.lower += checked_program.lower_ns;
        times.native += checked_program.native_ns;
        if (timing()) debug.print("us native {d}\n", .{checked_program.native_ns / 1000});
        if (checked_program.kept != 0) {
            assert(checked_program.image == null);
            assert(build_options.tests);
            assert(bin_index < asked);
            any_skipped = true;
            try made.append(a, out);
            try kept.append(a, checked_program.kept);
            continue;
        }
        const start = now();
        if (checked_program.image) |compiled| {
            if (build_options.result) |result| {
                result.program = try Artifact.link(inventory, &compiled, &checked_program.product, name);
                continue;
            }
            var copy = compiled;
            const image = &copy;
            var failed: ?ssa.Machine.Field.Origin = null;
            switch (image.*) {
                .x86_64_linux, .x86_64_windows => |*x| x.failed_field = &failed,
                .aarch64_macos, .aarch64_linux, .wasm32 => {},
            }
            dest.owners = checked_program.product.module.functions.items.len;
            if (map) |profile| {
                // Use the bytes just installed. Another build may replace the file.
                const bytes = try image.install(target_a, io, out, checked_program.product.entry, name);
                defer target_a.free(bytes);
                const data = try profileMap(target_a, profile.template, image, bytes, dest.owners);
                writeSideFile(io, profile.file, data) catch |err| {
                    try notDone(target_a, messages, "write", profile.file, err);
                    return .{ .status = 2, .library = loaded_package.library };
                };
            } else dest.write(target_a, io, image, checked_program.product.entry) catch |err| {
                const origin = failed orelse return err;
                try messages.print("not built: `{s}`: {t} {s}: {s}\n", .{
                    name,
                    err,
                    origin.member,
                    origin.relocation,
                });
                status = 2;
                continue;
            };
        }
        if (build_options.explain) |file| writeSideFile(io, file, explanation.bytes) catch |err| {
            try notDone(target_a, messages, "write", file, err);
            return .{ .status = 2, .library = loaded_package.library };
        };
        if (build_options.tests) {
            try passed.note(
                target_a,
                io,
                out,
                checked_program.tests,
                if (bin_index < asked) root_crate.cases else null,
            );
        }
        times.write += now() - start;
        if (bin_index < asked) {
            earlier_runs = true;
            try made.append(a, out);
            try kept.append(a, 0);
        } else {
            try started.append(a, out);
        }
    }
    var modules: ArrayList(S) = .empty;
    for (entries) |d| {
        var target_arena: Arena = .init(scratchBacking());
        defer target_arena.deinit();
        const target_a = target_arena.allocator();
        const root = loaded_package.db.crates.unkept[d.crate];
        const name = try fmt.allocPrint(target_a, "{s}.{s}", .{ root.options.name, root.text(root.row(d).name) });
        var entry_pkg_dir: ?S = if (loaded_package.alone) null else loaded_package.dir;
        if (!loaded_package.alone) {
            for (loaded_package.package.plan.units, loaded_package.package.plan.built) |u, built_crate| {
                if (built_crate) |c| {
                    if (@backingInt(c.options.id) == d.crate) {
                        entry_pkg_dir = u.package.dir;
                        break;
                    }
                }
            }
        }
        var target_stopped: ArrayList(report.Where) = .empty;
        const checked_program = try checkedProgram(
            target_a,
            io,
            home,
            target,
            loaded_package.db,
            root,
            workers,
            messages,
            &target_stopped,
            &shelf,
            null,
            false,
            .{
                .goal = build_options.goal,
                .inventory = build_options.inventory,
                .pack_shelf = if (multi_target) &pack_shelf else null,
            },
            d,
            null,
            null,
            null,
            entry_pkg_dir,
        ) orelse {
            try appendStopped(a, &stopped, target_stopped.items);
            status = 2;
            continue;
        };
        try appendStopped(a, &stopped, target_stopped.items);
        linked = linked or checked_program.linked;
        times.lower += checked_program.lower_ns;
        times.native += checked_program.native_ns;
        const start = now();
        const out = build_options.output orelse
            try placeFor(
                target_a,
                io,
                loaded_package.dir,
                try fmt.allocPrint(a, "{s}/target/blaze/{s}.dylib", .{ loaded_package.dir, name }),
            );
        try checked_program.image.?.writeLibrary(
            target_a,
            io,
            out,
            checked_program.product.loads.?.functions,
            &mono.loaded.given,
            name,
        );
        times.write += now() - start;
        try modules.append(a, out);
    }
    try shelf.finish(scratchBacking(), .{ .pool = workers });
    // Nobody notes the archives and the system's libraries that a script asked for. An open condition is told at each
    // build, so this one is not remembered as done. A build that skipped native codegen for any test harness leaves the
    // old binary on disk, so do not mark it settled.
    assert(kept.items.len == made.items.len);
    if (loaded_package.report.status() == 0) {
        if (loaded_package.settling) |settlement| {
            const outputs_settled = status == 0 and !linked and !any_skipped and build_options.result == null;
            if (outputs_settled or loaded_package.program != null) {
                const wrote = if (outputs_settled)
                    settlement.record.keep(
                        a,
                        loaded_package.library.?.uses,
                        settlement.witness,
                        try loaded_package.package.made(a),
                        .{
                            .made = made.items,
                            .started = started.items,
                            .modules = modules.items,
                        },
                    )
                else
                    settlement.record.keepFrontend(
                        a,
                        loaded_package.library.?.uses,
                        settlement.witness,
                        try loaded_package.package.made(a),
                    );
                wrote catch |err| try messages.print(
                    "the next build makes all of this again, because its record is not written: {t}\n",
                    .{err},
                );
            }
        }
    }
    return .{
        .status = status,
        .stopped = stopped.items,
        .dir = loaded_package.dir,
        .alone = loaded_package.alone,
        .programs = made.items,
        .kept = kept.items,
        .started = started.items,
        .modules = modules.items,
        .plan = loaded_package.package.plan,
        .times = times,
        .library = loaded_package.library,
    };
}

const ProfileMap = struct {
    file: S,
    template: S = "",
};

pub fn profileMap(a: A, template: S, image: *const executable.Image, bytes: S, owners: usize) !S {
    return switch (image.*) {
        .aarch64_macos => machMap(a, template, image, bytes, owners),
        .x86_64_linux, .aarch64_linux => elfMap(a, template, image, bytes, owners),
        .x86_64_windows, .wasm32 => template,
    };
}

pub fn elfMap(a: A, template: S, image: *const executable.Image, bytes: S, owners: usize) !S {
    const layout = try @import("../codegen/elf64.zig").debugLayout(bytes);
    const offsets, const lens = switch (image.*) {
        .x86_64_linux => |*c| .{ c.fn_byte_offsets.items, c.fn_byte_lens.items },
        .aarch64_linux => |*c| .{ c.fn_byte_offsets.items, c.fn_byte_lens.items },
        else => return error.InvalidElf,
    };
    if (owners > offsets.len or lens.len != offsets.len) return error.InvalidMap;
    return samples.elfMapSpans(
        a,
        template,
        layout.digest,
        layout.text_addr,
        layout.text_offset,
        layout.text_size,
        offsets[0..owners],
        lens[0..owners],
    );
}

pub fn machMap(a: A, template: S, image: *const executable.Image, bytes: S, owners: usize) !S {
    const layout = try @import("../codegen/macho.zig").debugLayout(bytes);
    // Private specializations have no source row.
    const offsets = image.aarch64_macos.fn_byte_offsets.items;
    const lens = image.aarch64_macos.fn_byte_lens.items;
    if (lens.len == offsets.len) {
        return samples.machMapSpans(
            a,
            template,
            layout.uuid,
            layout.text_offset,
            layout.text_size,
            offsets[0..owners],
            lens[0..owners],
        );
    }
    const end = if (owners < offsets.len) offsets[owners] else layout.text_size;
    return samples.machMap(a, template, layout.uuid, layout.text_offset, end, offsets[0..owners]);
}

fn writeSideFile(io: Io, file: S, map: S) !void {
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = file, .data = map, .flags = .{ .exclusive = true } });
}

/// What a build read or looked for, one file on each line: its size, inode, and times of change in nanoseconds, or `-`
/// where nothing was, then its path. `packages/live` compares them with what is there.
fn writeInputs(a: A, io: Io, out: S, w: *const files.Witness) !void {
    var text: ArrayList(u8) = .empty;
    for (w.files.keys(), w.files.values()) |file, is| {
        if (is) |x| {
            try text.print(a, "{d} {d} {d} {d} {s}\n", .{
                x.size,                       x.inode, @as(i128, @bitCast(x.mtime)),
                @as(i128, @bitCast(x.ctime)), file,
            });
        } else try text.print(a, "- {s}\n", .{file});
    }
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = out, .data = text.items });
}

/// `file` in the folder of what is built, which is there afterwards.
fn placeFor(a: A, io: Io, dir: S, file: S) !S {
    try Io.Dir.cwd().createDirPath(io, fs.path.dirname(file).?);
    // The package's own scripts and macros do not depend on what is in there.
    Io.Dir.cwd().writeFile(io, .{
        .sub_path = try fs.path.join(a, &.{ dir, "target", "CACHEDIR.TAG" }),
        .data = "Signature: 8a477f597d28d172789f06886806bc55\n# blaze and cargo can make all of this again.\n",
        .flags = .{ .exclusive = true },
    }) catch |err| if (err != error.PathAlreadyExists) return err;
    return file;
}

/// Not one that a package in `dir` only uses.
fn ownLibrary(u: *const project.Unit, dir: S) bool {
    const at = u.package.dir;
    return u.target.kind == .lib and
        !u.harness and
        std.mem.startsWith(u8, at, dir) and
        (at.len == dir.len or at[dir.len] == '/');
}

/// The `#[blaze::module]` functions of the package's own libraries, or the one with this name.
fn moduleEntries(a: A, db: *session.Database, p: *const project.Package, dir: S, only: ?S) ![]const Def {
    var q = db.worker(db.a, 0);
    var out: ArrayList(Def) = .empty;
    for (p.roots) |i| {
        const u = p.plan.units[i];
        if (!ownLibrary(&u, dir)) continue;
        const root = p.plan.built[i] orelse continue;
        for (root.rows.items(.kind), 0..) |kind, n| {
            if (kind != .fn_ and kind != .assoc_fn) continue;
            const d = try Def.init(root.options.id, @intCast(n));
            if (!(try q.marks(d)).contains(.module)) continue;
            if (only) |name| if (!std.mem.eql(u8, name, root.text(root.row(d).name))) continue;
            try out.append(a, d);
        }
    }
    return out.items;
}

/// The targets of `dir` whose tests their own `main` runs. We build none of them.
pub fn ownHarnesses(a: A, units: []const @import("../rust/package/units.zig").Unit, dir: S) ![]const S {
    var out: ArrayList(S) = .empty;
    for (units) |u| {
        next: for (u.package.targets) |t| {
            // Only the package that is tested has targets of this kind.
            if (t.tests != .own or (t.kind != .@"test" and !std.mem.eql(u8, u.package.dir, dir))) continue;
            for (out.items) |name| if (std.mem.eql(u8, name, t.name)) continue :next;
            try out.append(a, t.name);
        }
    }
    return out.items;
}

/// By unit: whether it and all that it is built from are among the `clean` crates.
fn cleanUnits(a: A, plan: *const session.Plan, clean: []const bool) ![]const bool {
    const out = try a.alloc(bool, plan.units.len);
    var n: usize = 0;
    for (out, plan.units, plan.built) |*to, u, built| {
        to.* = built == null or clean[n];
        n += @intFromBool(built != null);
        for (u.dependencies) |dep| to.* = to.* and out[dep.unit];
    }
    return out;
}

/// The name of the program that runs the tests of `t`.
pub fn testsOf(a: A, t: @FieldType(project.Unit, "target")) !S {
    return fmt.allocPrint(a, "{s}{s}-tests", .{ t.name, switch (t.kind) {
        .bin => "-bin",
        .@"test" => "-test",
        .lib, .proc_macro, .build => "",
    } });
}

/// Its store keeps the machine code of functions from one build to the next.
pub fn userHome() !S {
    if (builtin.is_test) if (active) |p| if (p.test_home) |home| return home;
    return os_fast.home() orelse return error.MissingHome;
}

/// `tests`: those of a harness. `kept`: matched tests proved unchanged before native codegen, or 0 when built.
pub const Program = struct {
    tests: []const mono.footprint.Test = &.{},
    image: ?executable.Image,
    product: mono.Product,
    lower_ns: u64,
    native_ns: u64,
    linked: bool,
    kept: usize = 0,
};

const SkipCheck = struct {
    cases: []const names.Case,
    started: []const S,
    unit: ?*const project.Unit,
    package: S,
    allow_inputs: bool,
};

fn unchangedTests(
    a: A,
    io: Io,
    target: Target,
    goal: native.Goal,
    module: *const ssa.Module,
    libraries: []const S,
    tests: []const mono.footprint.Test,
    dest: ?*const TestOutput,
    skip: ?SkipCheck,
) !?usize {
    const reuse_check = skip orelse return null;
    const d = dest orelse return null;
    const filter = d.select orelse return null;
    if (builtin.os.tag == .macos and target == .aarch64_macos and
        !try TestOutput.available(a, module, libraries))
    {
        return null;
    }
    const env = try testEnvironmentFor(a, io, reuse_check.started, reuse_check.unit);
    return passed.unchanged(
        a,
        io,
        d.file,
        tests,
        reuse_check.cases,
        filter,
        &env,
        reuse_check.package,
        goal,
        reuse_check.allow_inputs,
        fs.path.dirname(d.file),
    );
}

/// Machine code of everything that `main` reaches, or null after naming each function that has none, also in `stopped`.
/// The commands and the ladder's run rung both end here.
pub fn program(
    a: A,
    io: Io,
    home: S,
    target: Target,
    db: *session.Database,
    root: *const names.Crate,
    workers: ?*pool.WorkPool,
    w: *Io.Writer,
    stopped: ?*ArrayList(report.Where),
    shelf: ?*instances.Shelf,
) !?Program {
    return checkedProgram(
        a,
        io,
        home,
        target,
        db,
        root,
        workers,
        w,
        stopped,
        shelf,
        null,
        false,
        .{ .goal = .build },
        null,
        null,
        null,
        null,
        null,
    );
}

/// By test of `root`, whether `select` takes it.
fn taken(a: A, root: *const names.Crate, select: ?passed.Filter) !?[]const bool {
    const filter = select orelse return null;
    const out = try a.alloc(bool, root.cases.len);
    for (out, root.cases) |*to, case| to.* = filter.takes(case.path);
    return out;
}

fn checkedProgram(
    a: A,
    io: Io,
    home: S,
    target: Target,
    db: *session.Database,
    root: *const names.Crate,
    workers: ?*pool.WorkPool,
    diagnostics: *Io.Writer,
    stopped: ?*ArrayList(report.Where),
    shelf: ?*instances.Shelf,
    policy: ?caps.Policy,
    child: bool,
    optimization: Optimization,
    entry: ?Def,
    dest: ?*TestOutput,
    skip: ?SkipCheck,
    private_crate: ?u32,
    package_dir: ?S,
) !?Program {
    const lacks = try names.without(a, &.{root});
    if (lacks.len != 0) {
        try diagnostics.print("not built: `{s}`: `{s}` links {s}, which is not on this machine\n", .{
            root.options.name,
            lacks[0].crate,
            lacks[0].library,
        });
        return null;
    }
    const start = now();
    var absent: ?archives.Missing = null;
    const linked = try archives.find(a, io, root, target.convention(), &absent);
    var product: mono.Product = .{
        .target = target.convention(),
        .library = !target.programs(),
        .archives = linked.archives,
        .function = optimization.function,
        .test_child = child,
        .explain = optimization.explanation,
        .audit_caps = policy != null,
        .loads = if (entry) |d| .{ .entry = d } else null,
    };
    if (absent) |x| {
        if (x.static) {
            try diagnostics.print(
                "not built: `{s}`: the build script of `{s}` asks for lib{s}.a, which is in none of the directories that it names\n",
                .{ root.options.name, x.crate, x.library },
            );
        } else try diagnostics.print(
            "not built: `{s}`: the build script of `{s}` asks for the library {s}, which cannot be linked yet\n",
            .{ root.options.name, x.crate, x.library },
        );
        return null;
    }
    var queries = db.worker(db.a, 0);
    if (target != .x86_64_windows) {
        for (linked.crates) |c| {
            try @import("../rust/mono/linked.zig").named(
                a,
                &queries,
                @backingInt(c.options.id),
                target.convention(),
                linked.libraries,
            );
        }
    }
    {
        var dylibs: ArrayList(S) = .empty;
        for (linked.libraries.keys()) |lib| try dylibs.append(a, lib);
        for (linked.needed.items) |need| {
            try dylibs.append(a, need.soname);
            try dylibs.append(a, need.name);
        }
        for (linked.raw_dylibs) |lib| try dylibs.append(a, lib);
        product.linked_dylibs = dylibs.items;
    }
    var external = linked.archives.len != 0 or linked.libraries.count() != 0 or linked.needed.items.len != 0;
    var open_place = if (shelf) |s|
        try s.open(a, scratchBacking(), db, root, &product, .{ .pool = workers }, private_crate)
    else
        null;
    errdefer if (open_place) |p| p.kept.close();
    const early = dest != null and
        open_place != null and
        !external and
        policy == null and
        optimization.inventory == null and
        root.harness != Def.none;
    if (early) {
        if (open_place.?.kept.proof) |proof| {
            const prepared = now();
            if (try dest.?.earlier(a, io, home, target, proof)) |tests| {
                const p = open_place.?;
                open_place = null;
                try instances.Shelf.close(p, a, false);
                if (timing()) {
                    debug.print("us prepare {d} mono 0 save and verify 0 test footprints 0 kept {s}\n", .{
                        (prepared - start) / 1000,
                        dest.?.name,
                    });
                }
                return .{
                    .tests = tests,
                    .image = null,
                    .product = product,
                    .lower_ns = prepared - start,
                    .native_ns = now() - prepared,
                    .linked = false,
                };
            }
        }
    }
    if (open_place) |p| product.kept = try p.kept.keeper();
    const prepared = now();
    const refused: ?anyerror = if (mono.fromDatabase(a, db, root, workers, &product, null)) |_| null else |err| err;
    const lowered_code = now();
    product.kept = null;
    if (early and refused == null) open_place.?.kept.watch(product.owners);
    const early_proof: ?reuse.Key = if (open_place) |p| blk: {
        open_place = null;
        instances.Shelf.close(p, a, refused == null) catch |err| {
            if (err == error.OutOfMemory) return err;
            try diagnostics.print(
                "the next build makes the functions of `{s}` again, because their file is not written: {t}\n",
                .{ root.options.name, err },
            );
        };
        break :blk if (early) p.kept.proof else null;
    } else null;
    if (refused) |err| {
        if (entry != null or optimization.function != null) {
            try diagnostics.print("not built: {s}\n", .{product.said.fault orelse @errorName(err)});
            if (product.at != Def.none and !product.at.isMade()) {
                if (try db.crates.unkept[product.at.crate].find(
                    db.crates.unkept[product.at.crate].row(product.at).place,
                    null,
                )) |at| {
                    if (stopped) |list| try list.append(a, .{ .file = at.file, .line = at.line() });
                    try diagnostics.print(" --> {s}:{d}\n", .{ at.file, at.line() });
                }
            }
            return null;
        }
        try missing(a, target, db, root, workers, diagnostics, product.said.fault orelse @errorName(err), stopped);
        return null;
    }
    if (policy) |limits| {
        if (linked.archives.len != 0 or linked.libraries.count() != 0 or linked.needed.items.len != 0) {
            try diagnostics.writeAll("--caps cannot check linked native libraries. No program was run.\n");
            return null;
        }
        if (!try limits.check(a, &product, diagnostics)) return null;
    }
    if (try archives.unresolved(a, io, &product.module, linked, target.convention())) |import| {
        try diagnostics.print("not built: `{s}`: `{s}` is in the library {s}, which cannot be linked yet\n", .{
            root.options.name,
            import.name,
            import.library.?,
        });
        return null;
    }
    external = external or linked.needed.items.len != 0;
    const footprint = now();
    const tests: []const mono.footprint.Test = if (!child and root.harness == ids.Def.none)
        &.{}
    else
        try mono.footprint.ofWithTeam(
            a,
            &queries,
            root,
            &product.module,
            product.owners,
            product.spans,
            product.threads,
            product.begins,
            try taken(a, root, if (dest) |d| d.select else null),
            .{ .pool = workers },
        );
    const lowered = now();
    if (timing()) {
        debug.print("us prepare {d} mono {d} save and verify {d} test footprints {d}\n", .{
            (prepared - start) / 1000,    (lowered_code - prepared) / 1000, (footprint - lowered_code) / 1000,
            (lowered - footprint) / 1000,
        });
    }
    if (try unchangedTests(
        a,
        io,
        target,
        optimization.goal,
        &product.module,
        linked.libraries.keys(),
        tests,
        dest,
        skip,
    )) |kept_count| {
        assert(kept_count != 0);
        if (timing()) debug.print("native skipped kept {d} in {s}\n", .{ kept_count, dest.?.name });
        return .{
            .tests = tests,
            .image = null,
            .product = product,
            .lower_ns = now() - start,
            .native_ns = 0,
            .linked = external,
            .kept = kept_count,
        };
    }
    const goal = optimization.goal;
    const measured: samples.Program = if (goal == .size)
        .{ .module = &product.module, .target = target.triple(), .symbols = &.{} }
    else
        try sampleProgram(a, &queries, &product, target);
    const symbols = measured.symbols;
    if (!external) {
        if (early_proof) |proof| {
            try dest.?.remember(a, io, home, target, proof, tests, &product.module);
        } else if (dest) |d| {
            if (optimization.inventory == null and
                try d.holds(a, io, home, &product.module, symbols, target, product.entry))
            {
                if (builtin.os.tag != .macos or target != .aarch64_macos or
                    try TestOutput.available(a, &product.module, &.{}))
                {
                    if (timing()) {
                        debug.print("native hits {0d}/{0d} kept {1s}\n", .{
                            product.module.functions.items.len,
                            d.name,
                        });
                    }
                    return .{
                        .tests = tests,
                        .image = null,
                        .product = product,
                        .lower_ns = lowered - start,
                        .native_ns = now() - lowered,
                        .linked = false,
                    };
                }
            }
        }
    }
    var hits: usize = 0;
    product.module.entries = if (product.library) entries: {
        const all = try a.alloc(@FieldType(mono.Product, "entry"), product.module.exports.len);
        for (all, product.module.exports) |*to, x| to.* = x.function;
        break :entries all;
    } else try a.dupe(@FieldType(mono.Product, "entry"), if (product.loads) |*x| &x.functions else &.{product.entry});
    if (optimization.map) |out| {
        out.* = measured.template(a) catch |err| if (optimization.opportunistic) "" else return err;
    }
    const input = if (optimization.counts) |counts|
        (if (optimization.project_samples) measured.reuse(a, counts) else measured.apply(a, counts)) catch |err| {
            if (err == error.OutOfMemory) return err;
            try diagnostics.print(
                "Cannot use profile ({t}). Rebuild with --opt speed --profile-map NEW_FILE and fill in fresh sample counts.\n",
                .{err},
            );
            return null;
        }
    else
        product.module;
    if (optimization.explanation) |build_explanation| {
        build_explanation.symbols = try @import("../rust/mono/symbols.zig").expanded(
            a,
            if (goal == .size)
                try @import("../rust/mono/symbols.zig").of(
                    a,
                    &queries,
                    product.owners,
                    product.module.functions.items.len,
                )
            else
                symbols,
            product.module.functions.items.len + native.extra_symbols,
        );
        build_explanation.entry = product.entry;
        build_explanation.libraries = linked.libraries.keys();
        const spans = try a.alloc(
            native.Explanation.Span,
            build_explanation.spans.len + product.spans.len + product.threads.len,
        );
        @memcpy(spans[0..build_explanation.spans.len], build_explanation.spans);
        var index = build_explanation.spans.len;
        for ([_][]const mono.footprint.Span{ product.spans, product.threads }) |list| {
            for (list) |s| {
                spans[index] = .{
                    .at = s.at,
                    .len = s.len,
                    .global = s.global,
                    .alignment = s.alignment,
                    .kind = @fromBackingInt(@backingInt(s.kind)),
                    .thread_writable = s.thread_writable,
                    .def = if (s.def.isMade()) "" else queries.text(queries.name(s.def)),
                };
                index += 1;
            }
        }
        build_explanation.spans = spans;
    }
    // Per-target pack names isolate sidecars and standalone files, while package targets share opt-1 and native-1
    // rows under one portable package slot so sibling bins and tests reuse compiled library functions.
    const pack_name = try packName(
        a,
        root.options.package_name,
        root.options.printed_file,
        if (dest) |d| d.name else root.options.name,
    );
    const shared_pack_name = try sharedPackName(a, root.options.package_name, package_dir, root.options.printed);
    if (optimization.freeze) |file| {
        try @import("../codegen/frozen.zig").write(
            io,
            a,
            file,
            &.{
                .target = target,
                .module = input,
                .entry = product.entry,
                .symbols = symbols,
                .libraries = linked.libraries.keys(),
                .name = pack_name,
            },
        );
    }
    const pack_options: native.Options = .{
        .goal = goal,
        .name = pack_name,
        .shared_name = shared_pack_name,
        .shelf = optimization.pack_shelf,
    };
    var image = if (optimization.explanation) |build_explanation|
        try native.buildExplained(
            a,
            io,
            null,
            target,
            &input,
            &hits,
            pack_options,
            build_explanation,
        )
    else
        native.measured(
            a,
            io,
            home,
            target,
            &input,
            &hits,
            pack_options,
            optimization.inventory,
        ) catch |err| {
            if (err != error.UnresolvedWasmExternal) return err;
            // The host has no names to give, so all code has to be in the module.
            try diagnostics.print(
                "not built: `{s}` needs these functions, and {s} has no library that they could be from:\n",
                .{
                    root.options.name,
                    target.triple(),
                },
            );
            for (input.extern_syms.items) |text| {
                const import = try ssa.Import.parse(text);
                if (@import("../codegen/wasm.zig").Routine.of(import) == null) {
                    try diagnostics.print("  {s}\n", .{import.name});
                }
            }
            return null;
        };
    if (timing()) debug.print("native hits {d}/{d}\n", .{ hits, product.module.functions.items.len });
    switch (image) {
        inline else => |*machine| machine.names = try @import("../rust/mono/symbols.zig").expanded(
            a,
            symbols,
            machine.fn_byte_offsets.items.len,
        ),
    }
    switch (image) {
        inline .aarch64_linux, .x86_64_linux => |*machine| {
            machine.libraries = linked.libraries.keys();
            machine.needed = linked.needed.items;
        },
        .aarch64_macos => |*machine| machine.libraries = linked.libraries.keys(),
        .x86_64_windows, .wasm32 => {},
    }
    if (image == .aarch64_macos) {
        const machine = &image.aarch64_macos;
        if (builtin.os.tag == .macos) {
            if (try archives.absent(a, machine.extern_syms.items, machine.libraries)) |x| {
                if (x.name) |name| {
                    try diagnostics.print("not built: `{s}`: `{s}` is in no library that it links\n", .{
                        root.options.name,
                        name,
                    });
                } else try diagnostics.print("not built: `{s}`: this system has no {s}\n", .{
                    root.options.name,
                    x.library,
                });
                return null;
            }
        }
    }
    return .{
        .tests = tests,
        .image = image,
        .product = product,
        .lower_ns = lowered - start,
        .native_ns = now() - lowered,
        .linked = external,
    };
}

/// One line for each cause, the one that stops most functions first.
fn missing(
    a: A,
    target: Target,
    db: *session.Database,
    root: *const names.Crate,
    workers: ?*pool.WorkPool,
    w: *Io.Writer,
    first: S,
    stopped: ?*ArrayList(report.Where),
) !void {
    var product: mono.Product = .{ .target = target.convention(), .library = !target.programs() };
    var coverage: mono.Coverage = .{ .root = root.options.id, .ways = true };
    mono.fromDatabase(a, db, root, workers, &product, .{
        .backing = general,
        .coverage = &coverage,
        .from = .entry,
    }) catch |err| {
        return w.print("not built: `{s}`: {s}\n", .{ root.options.name, product.said.fault orelse @errorName(err) });
    };
    if (coverage.failures.items.len == 0) return w.print("not built: `{s}`: {s}\n", .{ root.options.name, first });
    const Cause = struct {
        reason: S,
        locations: std.AutoArrayHashMapUnmanaged(mono.Coverage.Location, []const Way) = .empty,
        n: usize = 0,
    };
    var causes: std.StringArrayHashMapUnmanaged(Cause) = .empty;
    for (coverage.failures.items) |f| {
        const reason = try coverage.text(a, f);
        const slot = try causes.getOrPut(a, reason);
        if (!slot.found_existing) slot.value_ptr.* = .{ .reason = reason };
        slot.value_ptr.n += 1;
        const ways = try slot.value_ptr.locations.getOrPutValue(a, .{ .def = f.def, .site = f.flow_site }, &.{});
        if (f.way.instance.len != 0) ways.value_ptr.* = try std.mem.concat(a, Way, &.{ ways.value_ptr.*, &.{f.way} });
    }
    std.mem.sortUnstable(Cause, causes.values(), {}, struct {
        fn before(_: void, x: Cause, y: Cause) bool {
            return if (x.n != y.n) x.n > y.n else std.mem.lessThan(u8, x.reason, y.reason);
        }
    }.before);
    try w.print(
        "not built: `{s}` cannot be built yet. Of the functions found so far, {d} compile and these {d} do not; what those call is not known\n",
        .{ root.options.name, coverage.done.items.len, coverage.failures.items.len },
    );
    var q = db.worker(db.a, 0);
    const library = try session.pinned(a);
    for (causes.values()) |c| {
        try w.print("{d} {s}\n", .{ c.n, c.reason });
        for (c.locations.keys(), c.locations.values()) |location, ways| {
            const d = location.def;
            try w.writeAll("    ");
            if (d.isMade()) try w.writeAll("in a function that the compiler makes") else try path(w, &q, d);
            if (try location.find(db.crates.unkept)) |at| {
                if (stopped) |list| try list.append(a, .{ .file = at.file, .line = at.line() });
                try w.print("  {s}:{d}", .{ relative(at.file, library), at.line() });
            }
            try w.writeByte('\n');
            for (ways[0..@min(ways.len, shown)], 0..) |way, i| {
                try w.print("        as {s}\n", .{way.instance});
                if (i == 0) {
                    for (way.callers, 0..) |caller, n| {
                        if (n == nearest) {
                            try w.print("            and {d} more up to {s}\n", .{
                                way.callers.len - n,
                                way.callers[way.callers.len - 1].name,
                            });
                            break;
                        }
                        try w.print("            {s} {s}", .{ if (n == 0) "called by" else "       by", caller.name });
                        if (try (mono.Coverage.Location{
                            .def = caller.def,
                            .site = null,
                        }).find(db.crates.unkept)) |at| {
                            try w.print("  {s}:{d}", .{ relative(at.file, library), at.line() });
                        }
                        try w.writeByte('\n');
                    }
                }
            }
            if (ways.len > shown) try w.print("        and as {d} more\n", .{ways.len - shown});
        }
    }
}

const Way = @FieldType(mono.Coverage.Failure, "way");
/// How many instances of one function a message names, and how many of the calls to the first.
const shown = 3;
const nearest = 12;

/// A file of the library without the place where the library is.
fn relative(file: S, library: S) S {
    return if (std.mem.startsWith(u8, file, library)) file[library.len - "library".len ..] else file;
}

fn path(w: *Io.Writer, q: *session.Database.Worker, d: ids.Def) !void {
    const home = q.db.crates.unkept[d.crate];
    const row = home.row(d);
    if (d.index == 0) return w.writeAll(home.options.name);
    try path(w, q, row.parent);
    if (row.kind == .impl) return w.print("::<impl {d}>", .{d.index});
    try w.print("::{s}", .{home.text(row.name)});
}

test "rust.check build options name one directory, one or more programs and one output" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o = (try BuildOptions.parse(a, &.{ "app", "--bin", "x", "-o", "y" })).?;
    try t.expectEqualStrings("app", o.dir);
    try t.expectEqualSlices(S, &.{"x"}, o.bins);
    try t.expectEqualStrings("y", o.output.?);
    const multi = (try BuildOptions.parse(a, &.{ "app", "--bin", "a", "--bin", "b", "--bin", "a" })).?;
    try t.expectEqualSlices(S, &.{ "a", "b" }, multi.bins);
    const test_multi = (try TestOptions.parse(a, &.{ "app", "--bin", "t1", "--bin", "t2" })).?;
    try t.expectEqualSlices(S, &.{ "t1", "t2" }, test_multi.build.bins);
    try t.expectEqual(
        .aarch64_linux,
        (try BuildOptions.parse(a, &.{ "--target", "aarch64-unknown-linux-gnu" })).?.target.?,
    );
    try t.expectEqualStrings("step", (try BuildOptions.parse(a, &.{ "app", "--module", "step" })).?.module.?);
    for ([_][]const S{
        &.{ "--bin", "x", "--module", "y" }, &.{ "a", "b" },                    &.{"--bin"},
        &.{ "--bin", "" },                   &.{ "--bin", "--opt", "speed" },   &.{ "--bin", "a", "--bin" },
        &.{"--release"},                     &.{ "--target", "wasm32-wasip1" }, &.{ "-o", "x", "-o", "y" },
    }) |bad| {
        try t.expect(try BuildOptions.parse(a, bad) == null);
    }
    for ([_][]const S{
        &.{"--bin"},
        &.{ "--bin", "a", "--bin" },
        &.{ "--bin", "--rerun", "--bin", "a" },
    }) |bad| {
        try t.expect(try TestOptions.parse(a, bad) == null);
    }
}

test "native samples belong to a single speed build and key the whole executable" {
    const t = testing;
    var mem = heap.ArenaAllocator.init(t.allocator);
    defer mem.deinit();
    const a = mem.allocator();
    const args = &.{ "--opt", "speed", "--profile", "counts" };
    try t.expectEqualStrings("counts", (try BuildOptions.parse(a, args)).?.profile.?.counts);
    try t.expectEqualStrings(
        "map",
        (try BuildOptions.parse(a, &.{ "--profile-map", "map", "--opt", "speed" })).?.profile.?.map,
    );
    try t.expect((try BuildOptions.parse(a, &.{ "--without", "facts,loads" })).?.without.contains(.loads));
    try t.expectEqual(null, try BuildOptions.parse(a, &.{ "--without", "nothing" }));
    try t.expectEqual(null, try BuildOptions.parse(a, &.{ "--explain-only", "f" }));
    try t.expectEqual(null, try BuildOptions.parse(a, &.{ "--explain", "x", "--explain", "y" }));
    try t.expectEqualStrings(
        "f",
        (try BuildOptions.parse(a, &.{ "--explain", "x", "--explain-only", "f" })).?.explain_only.?,
    );
    try t.expectEqual(null, try TestOptions.parse(a, args));
    try t.expectEqual(null, try RunOptions.parse(a, args));
    try t.expectEqual(null, try BuildOptions.parse(a, &.{ "--opt", "size", "--profile", "f" }));
    try t.expectEqual(null, try BuildOptions.parse(a, &.{ "--opt", "speed", "--profile", "f", "--profile-map", "g" }));
    var opt: Optimization = .{ .goal = .speed, .counts = "first" };
    const key = try opt.identity(a, "program");
    opt.counts = "second";
    try t.expect(!std.mem.eql(u8, key, try opt.identity(a, "program")));
}

test "native optimization goals select distinct executable records across build, run and test" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const default = (try BuildOptions.parse(a, &.{})).?;
    try t.expectEqual(native.Goal.build, default.goal);
    const key = try default.identity(a, .aarch64_linux);
    var keys: std.EnumArray(native.Goal, S) = undefined;
    for (std.enums.values(native.Goal)) |goal| {
        const args = &.{ "--opt", @tagName(goal) };
        const build_opts = (try BuildOptions.parse(a, args)).?;
        try t.expectEqual(goal, build_opts.goal);
        try t.expectEqual(goal, (try RunOptions.parse(a, args)).?.build.goal);
        try t.expectEqual(goal, (try TestOptions.parse(a, args)).?.build.goal);
        const id = try build_opts.identity(a, .aarch64_linux);
        try t.expectEqual(goal == .build, std.mem.eql(u8, key, id));
        keys.set(goal, id);
    }
    try t.expect(!std.mem.eql(u8, keys.get(.size), keys.get(.speed)));
    for ([_][]const S{
        &.{"--opt"},                              &.{ "--opt", "fast" },
        &.{ "--opt", "build", "--opt", "speed" }, &.{ "--opt", "--rerun", "size" },
        &.{ "--opt", "--grant", "net", "speed" },
    }) |bad| {
        try t.expectEqual(null, try BuildOptions.parse(a, bad));
        try t.expectEqual(null, try RunOptions.parse(a, bad));
        try t.expectEqual(null, try TestOptions.parse(a, bad));
    }
}

test "rust.check reports unenforced lint levels once for the roots only" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    const manifest = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='dep'}\n";
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n[lints.rust]\nunsafe_code='forbid'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = "#![deny(unused_variables)] pub fn f() {}" });
    const Case = struct { S, S, usize };
    for ([_]Case{
        .{ "", "#![forbid(unsafe_code)] fn main() { dep::f(); }", 1 },
        .{ "", "#![deny(unused_variables)] fn main() { let x = 7; }", 1 },
        .{ "", "#[deny(unused_must_use)] fn main() {}", 1 },
        .{ "", "fn main() { #[deny(unused_variables)] let v = 1; }", 1 },
        .{ "", "#![cfg_attr(all(), forbid(unsafe_code))] fn main() {}", 1 },
        .{ "", "#[cfg(any())] #[deny(unused)] fn hidden() {} fn main() {}", 0 },
        .{ "[lints.rust]\nunsafe_code='forbid'", "fn main() {}", 1 },
        .{ "[lints.rust]\nunused_variables={level='deny'}", "fn main() {}", 1 },
        .{ "[lints.rust]\nunused_variables={level='deny'}", "#![deny(unused_must_use)] fn main() {}", 1 },
        .{ "[lints.clippy]\nall='deny'", "#![deny(clippy::all)] fn main() {}", 0 },
        .{ "[lints.rust]\noverflowing_literals='deny'", "#![forbid(overflowing_literals)] fn main() {}", 0 },
        .{ "", "// #![deny(unused)]\nfn main() { let _ = \"#[forbid(unsafe_code)]\"; }", 0 },
        .{ "[lints.rust]\nunused_variables='warn'", "#![allow(unused)] fn main() { dep::f(); }", 0 },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "Cargo.toml",
            .data = try std.mem.concat(a, u8, &.{ manifest, case[0] }),
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = case[1] });
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}\n{s}", .{ case[1], out.written() });
        try t.expectEqual(0, try check(t.io, root, .kept, &out.writer));
        try t.expectEqual(case[2], std.mem.count(u8, out.written(), "warning: blaze check does not enforce"));
    }
}

test "rust.check workspace checks all targets and dependencies, separating faults from gaps" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[workspace]\nmembers=['app']\nexclude=['dep']\n",
    });
    inline for (.{ "app", "dep" }) |name| {
        try tmp.dir.createDirPath(t.io, name ++ "/src");
        const deps = if (comptime std.mem.eql(u8, name, "app")) "[dependencies]\ndep={path='../dep'}\n" else "";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = name ++ "/Cargo.toml",
            .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ deps,
        });
    }
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { dep::f(); }" });
    const Case = struct { src: []const u8, code: u8, text: []const u8 };
    for ([_]Case{
        .{ .src = "pub fn f() {}", .code = 0, .text = "" },
        .{
            .src = "pub fn f() -> bool { 1u8 }",
            .code = 1,
            .text = "error[E0308]: this has type `u8`, but `bool` is expected here\n --> dep/src/lib.rs:1:22\n",
        },
        .{ .src = "pub fn f() { let x: u8; let y = x; }", .code = 1, .text = "error[E0381]: " },
        .{ .src = "pub enum E { A = 1isize, B = -2 } pub fn f() {}", .code = 0, .text = "" },
        .{ .src = "pub enum E { A = 1i64 } pub fn f() {}", .code = 1, .text = "error[E0308]: " },
        .{
            .src = "pub struct K<const N: u8>; pub fn f(_: K<256>) {}",
            .code = 1,
            .text = "error: this number does not fit in `u8`",
        },
        .{
            .src = "pub type A = [u8; 0x1_0000_0000_0000_0005]; pub fn f() {}",
            .code = 1,
            .text = "error: this number does not fit in `usize`",
        },
        .{
            .src = "struct R; impl R { const X: u8 = 256; } pub const A: u8 = R::X; pub fn f() {}",
            .code = 1,
            .text = "error: this number does not fit in `u8`, while evaluating `X`",
        },
        .{
            .src = "pub struct K<const N: usize>; pub fn f(_: K<-1>) {}",
            .code = 1,
            .text = "due to 1 error",
        },
        // Its item and its body say the same of it.
        .{
            .src = "pub struct K<const N: u8>; pub struct S { pub x: K<256> } pub fn f() {}",
            .code = 1,
            .text = "due to 1 error",
        },
        // So do the constants around it.
        .{
            .src = "pub struct K<const N: u8>; pub fn g(_: K<{ let _k: K<256>; 1 }>) {} pub fn f() {}",
            .code = 1,
            .text = "due to 1 error",
        },
        .{
            .src = "pub const fn bad() -> u8 { 256 } pub struct K<const N: u8>; pub fn f(_: K<{ bad() }>) {}",
            .code = 1,
            .text = "this number does not fit in `u8`, while evaluating `bad`",
        },
        .{
            .src = "pub const fn bad() -> u8 { 256 } pub static W: u8 = bad(); pub fn f() {}",
            .code = 1,
            .text = "error: this number does not fit in `u8`, while evaluating `bad`",
        },
        .{
            .src = "struct R; impl R { const X: u8 = 256; } pub struct K<const N: u8>; pub fn f(_: K<{ R::X }>) {}",
            .code = 1,
            .text = "error: this number does not fit in `u8`, while evaluating `X`",
        },
        .{
            .src = "struct R; impl R { const X: u8 = 256; } #[repr(u8)] pub enum E { A = R::X } pub fn f() {}",
            .code = 1,
            .text = "error: this number does not fit in `u8`, while evaluating `X`",
        },
        .{ .src = "pub fn f() {}", .code = 2, .text = "needs the output of its build script" },
    }) |case| {
        if (case.code == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = case.src });
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(case.code, try check(t.io, root, .kept, &out.writer));
        if (case.code != 0) {
            try t.expect(std.mem.indexOf(u8, out.written(), "lib.rs") != null);
            try t.expect(std.mem.indexOf(u8, out.written(), case.text) != null);
        }
    }
}

test "rust.check 4931 missing script output explains only its own crate's environment failures" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='dep'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
    });
    const env = "#[rustc_builtin_macro] macro_rules! env {()=>{}}\n";
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/lib.rs",
        .data = env ++ "const A: &str = env!(\"APP\", \"app needs a value\");",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = env ++
        \\#[rustc_builtin_macro] macro_rules! concat {()=>{}}
        \\const X: &str = env!("B_LINES");
        \\const Y: &str = concat!(env!("STAMP"), "!");
    });
    for ([_]bool{ false, true }) |script_failed| {
        if (script_failed) try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}" });
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        var rows: Rows = .{ .a = a };
        try t.expectEqual(2, try checkRows(t.io, root, .kept, &out.writer, &rows, false));
        try t.expectEqual(@as(usize, if (script_failed) 2 else 3), rows.items.items.len);
        for (rows.items.items) |row| try t.expectEqualStrings("incomplete", row.code);
        try t.expect(std.mem.find(u8, out.written(), "app needs a value") != null);
        try t.expectEqual(
            script_failed,
            std.mem.find(u8, out.written(), "needs the output of its build script") != null,
        );
        for ([_]S{ "B_LINES", "STAMP" }) |name| {
            try t.expectEqual(!script_failed, std.mem.find(u8, out.written(), name) != null);
        }
    }
}

test "rust.world a workspace gives one whole record per crate of its members, in their order" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[workspace]\nmembers=['z', 'two', 'b']\nexclude=['dep']\n",
    });
    inline for (.{ "z", "two", "b", "dep" }) |name| {
        try tmp.dir.createDirPath(t.io, name ++ "/src/bin");
        const deps = if (comptime std.mem.eql(u8, name, "dep")) "" else "[dependencies]\ndep={path='../dep'}\n";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = name ++ "/Cargo.toml",
            .data = "[package]\nname='" ++ name ++ "'\nversion='1.0.0'\nedition='2021'\n" ++ deps,
        });
    }
    for ([_]S{ "z/src/lib.rs", "b/src/lib.rs", "dep/src/lib.rs" }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "pub fn f() {}" });
    }
    for ([_]S{ "two/src/bin/p.rs", "two/src/bin/q.rs" }) |file| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "fn main() { dep::f() }" });
    }
    var out: Io.Writer.Allocating = .init(a);
    var said: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}{s}", .{ out.written(), said.written() });
    try t.expectEqual(0, try world(t.io, .{ .dir = root }, &out.writer, &said.writer));
    var names_: ArrayList(u8) = .empty;
    var it = std.mem.tokenizeScalar(u8, out.written(), '\n');
    while (it.next()) |line| {
        const x = (try json.parseFromSliceLeaky(json.Value, a, line, .{})).object;
        if (x.get("end") != null) try names_.appendSlice(a, ".");
        const package = x.get("package") orelse continue;
        const program_ = if (x.get("program")) |p| p.string else "";
        const files_ = x.get("files").?.array.items;
        try names_.print(a, " {s} {s} {s}", .{ package.string, program_, files_[0].object.get("path").?.string });
    }
    try t.expectEqualStrings(" z  src/lib.rs. two p src/bin/p.rs. two q src/bin/q.rs. b  src/lib.rs.", names_.items);

    // Include the dependency. Two programs use the same definition.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['two', 'dep']\n" });
    var ranked: Io.Writer.Allocating = .init(a);
    try t.expectEqual(0, try world(t.io, .{ .dir = root }, &ranked.writer, &said.writer));
    var lines = std.mem.tokenizeScalar(u8, ranked.written(), '\n');
    while (lines.next()) |line| {
        const x = (try json.parseFromSliceLeaky(json.Value, a, line, .{})).object;
        const id = x.get("id") orelse continue;
        if (!std.mem.eql(u8, id.string, "crate::f")) continue;
        const first = x.get("claims").?.array.items[0].object;
        try t.expectEqual(2, first.get("dependents").?.integer);
        try t.expectEqual(1, first.get("rank").?.integer);
        break;
    } else try t.expect(false);
}

test "rust.check an impl that nobody can place hides no fault of a crate that does not use it" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['one','two']\n" });
    inline for (.{ .{ "one", "pub struct A; impl Missing for A {}" }, .{ "two", "pub fn f() -> bool { 1u8 }" } }) |x| {
        try tmp.dir.createDirPath(t.io, x[0] ++ "/src");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = x[0] ++ "/Cargo.toml",
            .data = "[package]\nname='" ++ x[0] ++ "'\nversion='1.0.0'\nedition='2021'\n",
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = x[0] ++ "/src/lib.rs", .data = x[1] });
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(1, try check(t.io, root, .kept, &out.writer));
    for ([_][]const u8{ "cannot find `Missing` here", "error[E0308]", "2 errors" }) |text| {
        try t.expect(std.mem.indexOf(u8, out.written(), text) != null);
    }
    try t.expect(std.mem.indexOf(u8, out.written(), "not checked") == null);
}

test "rust.check a crate is checked again when it, a file it includes or a dependency changed" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../dep'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/part.rs", .data = "()" });
    // The last case changes only the included file.
    const include = "#[rustc_builtin_macro] macro_rules! include { () => {} } pub fn f() { include!(\"part.rs\") }";
    const lease = try pool.acquirePool(t.io, 2);
    defer lease.release();
    const one = "pub fn f() {}";
    const wrong = "pub fn f() -> bool { 1u8 }";
    // Of `dep` and `app`: which are known, and the status.
    for ([_]struct { S, S, u8, [2]bool, u8 }{
        .{ one, "fn main() { dep::f() }", 0, .{ false, false }, 0 },
        .{ one, "fn main() { dep::f() }", 0, .{ true, true }, 0 },
        .{ "// said\npub  fn f() {}", "fn main() { dep::f() }", 0, .{ true, true }, 0 },
        .{ one, "fn main() { dep::f(); }", 0, .{ true, false }, 0 },
        .{ one, "fn main() { dep::f(); }", 1, .{ false, false }, 0 },
        .{ one, "fn main() -> u8 { dep::f() }", 0, .{ true, false }, 1 },
        .{ one, "fn main() -> u8 { dep::f() }", 0, .{ true, false }, 1 },
        .{ wrong, "fn main() { dep::f(); }", 0, .{ false, false }, 1 },
        .{ wrong, "fn main() { dep::f(); }", 0, .{ false, true }, 1 },
        .{ include, "fn main() { dep::f(); }", 0, .{ false, false }, 0 },
        .{ include, "fn main() { dep::f(); }", 0, .{ true, true }, 0 },
        .{ include ++ " ", "fn main() { dep::f(); }", 0, .{ false, false }, 0 },
    }, 0..) |case, i| {
        errdefer debug.print("case {d}\n", .{i});
        if (std.mem.endsWith(u8, case[0], " ")) {
            try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/part.rs", .data = "{ }" });
        }
        try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data = case[0] });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = case[1] });
        var cache = try project.registry(a, t.io, null);
        var p = try project.Package.open(a, null, &cache, null, .{
            .dir = try fs.path.join(a, &.{ root, "app" }),
            .backing = testing.allocator,
            .goal = .targets,
            .pool = lease.pool,
        });
        defer p.release();
        var db = try p.front.queries(@intCast(lease.pool.threadCount()));
        // The third field stands for another compiler or library.
        const at: verdicts.At = .{ .home = root, .base = @splat(case[2]) };
        const team: Team = .{ .pool = lease.pool };
        const stored = try verdicts.Verdicts.open(t.io, root);
        defer stored.close();
        const keys = try verdicts.keys(a, &p.plan, at, team);
        try t.expectEqual(2, keys.len);
        for (keys, case[3]) |key, known| try t.expectEqual(known, try stored.has(verdicts.checkedKey(key)));
        try t.expectEqual(
            case[4],
            (try verdicts.judge(
                a,
                t.allocator,
                t.io,
                &db,
                try p.crates(a),
                &p.plan,
                at,
                null,
                team,
                .flow,
                null,
                null,
            )).status(),
        );
    }
}

test "rust.check rust-version changes library method availability even with a warm body cache" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data =
        \\#![feature(staged_api)]
        \\#[stable(feature="old", since="1")] pub struct Shelf;
        \\#[stable(feature="new", since=r"1.81.1")] impl Shelf {
        \\    pub fn recent(&self) -> bool { true }
        \\    #[stable(feature="old", since="1.0")] pub fn early(&self) -> bool { false }
        \\}
        \\pub fn internal(s:&Shelf) -> bool { s.recent() }
        \\#[macro_export] macro_rules! supplied { ($s:expr) => { $s.recent() } }
        \\#[macro_export] macro_rules! passed { ($e:expr) => { $e } }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data =
        \\use dep::Shelf;
        \\pub fn caller(s:&Shelf) -> bool { dep::passed!(s.recent()) }
        \\pub fn supplied(s:&Shelf) -> bool { dep::supplied!(s) }
        \\pub fn early(s:&Shelf) -> bool { s.early() }
        \\mod other { use dep::Shelf;
        \\    trait Fallback { fn recent(&self) -> bool; }
        \\    impl Fallback for Shelf { fn recent(&self) -> bool { false } }
        \\    pub fn available(s:&Shelf) -> bool { s.recent() } }
    });
    const lease = try pool.acquirePool(t.io, 2);
    defer lease.release();
    const manifest =
        "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\nrust-version='1.80'\n[dependencies]\ndep={path='dep'}\n";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = manifest });
    const old = [3]u16{ 1, 81, 0 };
    const equal = [3]u16{ 1, 81, 1 };
    // Only the requested release varies. The manifest sets no API ceiling.
    for ([_]struct { ?[3]u16, bool, bool }{
        .{ old, false, true },
        .{ equal, false, false },
        .{ equal, true, false },
        .{ old, false, true },
        .{ null, false, false },
        .{ equal, true, false },
    }, 0..) |case, i| {
        errdefer debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io, null);
        var p = try project.Package.open(a, null, &cache, null, .{
            .dir = root,
            .backing = t.allocator,
            .goal = .targets,
            .pool = lease.pool,
            .rust_version = case[0],
        });
        defer p.release();
        var db = try p.front.queries(@intCast(lease.pool.threadCount()));
        const at: verdicts.At = .{ .home = root, .base = @splat(0) };
        const team: Team = .{ .pool = lease.pool };
        const stored = try verdicts.Verdicts.open(t.io, root);
        defer stored.close();
        const keys = try verdicts.keys(a, &p.plan, at, team);
        try t.expectEqual(null, p.plan.built[0].?.options.rust_version);
        try t.expectEqual(i != 0, try stored.has(verdicts.checkedKey(keys[0])));
        try t.expectEqual(case[1], try stored.has(verdicts.checkedKey(keys[keys.len - 1])));
        const result = try verdicts.judge(
            a,
            t.allocator,
            t.io,
            &db,
            try p.crates(a),
            &p.plan,
            at,
            null,
            team,
            .flow,
            null,
            null,
        );
        var out = Io.Writer.Allocating.init(a);
        try report.diagnose(a, &out.writer, root, "app", result, null, &db);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(@as(u8, @intFromBool(case[2])), result.status());
        if (case[2]) {
            try t.expectEqual(1, result.faults.len);
            for ([_]S{ "recent", "1.81.1", "rust-version", "1.81.0" }) |word| {
                try t.expect(std.mem.find(u8, out.written(), word) != null);
            }
        }
    }
}

test "rust.check rust-version follows the written library path and each public reexport" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='dep'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data =
        \\#![feature(staged_api)]
        \\#[stable(feature="s", since="1.64")] pub struct Shelf;
        \\#[stable(feature="s", since="1.0")] pub use Shelf as Early;
        \\#[stable(feature="s", since="1.0")] pub fn old() -> bool { true }
        \\#[stable(feature="s", since="1.64")] pub use old as later;
        \\#[stable(feature="s", since="1.64")] pub fn recent() -> bool { true }
        \\#[stable(feature="s", since="1.64")] pub mod newer {
        \\    #[stable(feature="s", since="1.0")] pub fn old() -> bool { true }
        \\}
        \\impl Shelf {
        \\    #[stable(feature="s", since="1.64")] pub fn make() -> bool { true }
        \\    #[stable(feature="s", since="1.64")] pub const SIGN: bool = true;
        \\}
        \\#[macro_export] macro_rules! supplied { () => { $crate::recent() } }
        \\#[macro_export] macro_rules! passed { ($e:expr) => { $e } }
    });
    for ([_]struct { S, ?S }{
        .{ "use dep::Early as E; pub fn good(_: &E) -> bool { dep::supplied!() }", null },
        .{ "pub fn bad(_: &dep::Shelf) {}", "Shelf" },
        .{ "use dep::{recent as renamed}; pub fn f() -> bool { renamed() }", "recent" },
        .{ "pub fn f() -> bool { dep::passed!(dep::recent()) }", "recent" },
        .{ "pub fn f() -> bool { dep::later() }", "later" },
        .{ "pub fn f() -> bool { dep::newer::old() }", "newer" },
        .{ "pub fn f() -> bool { dep::Early::make() }", "make" },
        .{ "pub fn f() -> bool { dep::Early::SIGN }", "SIGN" },
        .{
            "trait T { fn make() -> bool; } impl T for dep::Early { fn make() -> bool { false } } pub fn f() -> bool { dep::Early::make() }",
            null,
        },
        .{ "use dep::*; pub fn f() -> bool { later() }", "later" },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = case[0] });
        for ([_]?u16{ null, 64, 60 }) |minor| {
            var out = Io.Writer.Allocating.init(a);
            errdefer debug.print("{s} {any}\n{s}", .{ case[0], minor, out.written() });
            const command: Command = .{ .check = .{
                .dir = root,
                .from = .fresh,
                .rust_version = if (minor) |n| .{ 1, n, 0 } else null,
            } };
            const result = try command.execute(t.io, &out.writer, .{ .a = a });
            const wrong = case[1] != null and minor == 60;
            try t.expectEqual(@as(u8, @intFromBool(wrong)), result.status);
            if (wrong) {
                try t.expectEqual(1, result.rows.items.items.len);
                for ([_]S{ case[1].?, "1.64.0", "--rust-version 1.60.0" }) |word| {
                    try t.expect(std.mem.find(u8, out.written(), word) != null);
                }
            }
        }
    }
}

test "rust.check a single file is a program" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    // No rule makes the other files of the directory part of it.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "not a manifest" });
    for ([_]struct { S, S, u8, S }{
        .{ "one-file.rs", "mod part; fn main() { part::f(); }", 0, "" },
        .{
            "target.rs",
            "#[cfg(not(any(panic = \"abort\", panic = \"unwind\")))] const NONE: u8 = \"\"; fn main() {}",
            0,
            "",
        },
        .{ "wrong.rs", "fn main() { let x: bool = 1u8; }", 1, " --> wrong.rs:1:27\n" },
        .{ "a.b.rs", "fn main() {}", 2, "FileNameIsNoCrateName" },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "part.rs", .data = "pub fn f() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = case[0], .data = case[1] });
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(case[2], try check(t.io, try fs.path.join(a, &.{ dir, case[0] }), .kept, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), case[3]) != null);
    }
}

test "rust.check the words of run: grants beside those of a build" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const o = (try RunOptions.parse(
        a,
        &.{
            "--grant", "net",     "gh:a/b",    "--grant", "fs=ro:x", "--bin", "c", "--grant",
            "fs=rw:y", "--grant", "env=TOKEN",
        },
    )).?;
    try t.expectEqualStrings("TOKEN", o.env[0]);
    try t.expect(o.net and !o.audio and o.read.len == 1 and o.write.len == 1);
    try t.expect((try RunOptions.parse(a, &.{ "--grant", "audio" })).?.audio);
    try t.expectEqual(null, try RunOptions.parse(a, &.{ "--use-grants", "--grant", "audio" }));
    try t.expectEqualStrings("gh:a/b", o.build.dir);
    try t.expectEqualStrings("x", o.read[0]);
    try t.expectEqualStrings("y", o.write[0]);
    for ([_][]const S{ &.{"--grant"}, &.{ "--grant", "all" }, &.{"--quiet"} }) |bad| {
        try t.expectEqual(null, try RunOptions.parse(a, bad));
    }
}

test "rust.check run selects one workspace member, with grants and an optional bin" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "-p", "--package" }) |flag| {
        const o = (try RunOptions.parse(a, &.{ "--bin", "example", flag, "app-one", "--grant", "net" })).?;
        try t.expectEqualStrings("app-one", o.member.?);
        try t.expectEqualSlices(S, &.{"example"}, o.build.bins);
        try t.expectEqualStrings(".", o.build.dir);
        try t.expect(o.net);
    }
    for ([_][]const S{
        &.{"-p"},                                &.{ "-p", "" },
        &.{ "--package", "--bin" },              &.{ "-p", "app", "-p", "app" },
        &.{ "-p", "app", "--package", "other" }, &.{ "-p", "app", "." },
        &.{ "dir", "-p", "app" },                &.{ "-p", "app@1" },
        &.{ "-p", "app*" },                      &.{ "-p", "../app" },
        &.{ "-p", "app", "--quiet" },            &.{ "app", "--bin", "a", "--bin", "b" },
        &.{ "app", "--bin", "a", "--bin", "a" }, &.{ "--bin", "-p", "app" },
    }) |bad| try t.expectEqual(null, try RunOptions.parse(a, bad));
}

test "rust.check run finds non-default members by package name and refuses ambiguous names" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const workspace = @import("../rust/package/workspace.zig");
    const manifest = "[package]\nname='{s}'\nversion='1.0.0'\n";
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='root'\nversion='1.0.0'\n[workspace]\nmembers=['one','two']\ndefault-members=['one']\n",
    });
    for ([_]S{ "one", "two" }, [_]S{ "alpha", "beta" }) |dir, name| {
        try tmp.dir.createDirPath(t.io, try fs.path.join(a, &.{ dir, "src" }));
        try tmp.dir.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ dir, "src/main.rs" }), .data = "" });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ dir, "Cargo.toml" }),
            .data = try fmt.allocPrint(a, manifest, .{name}),
        });
    }
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const one = try tmp.dir.realPathFileAlloc(t.io, "one", a);
    const two = try tmp.dir.realPathFileAlloc(t.io, "two", a);
    var out: Io.Writer.Allocating = .init(a);
    try t.expectEqualStrings("alpha", (try workspace.read(a, t.io, root)).roots[0].name);
    try t.expectEqualStrings(two, (try memberDir(a, t.io, one, "beta", &out.writer)).?);
    try t.expectEqualStrings(root, (try memberDir(a, t.io, root, "root", &out.writer)).?);
    try t.expectEqualStrings("root", (try workspace.readSelected(a, t.io, root, .single)).roots[0].name);
    try t.expect(try memberDir(a, t.io, root, "two", &out.writer) == null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "two/Cargo.toml", .data = try fmt.allocPrint(a, manifest, .{"alpha"}) });
    try t.expect(try memberDir(a, t.io, root, "alpha", &out.writer) == null);
}

test "rust.check a test starts its package's programs, and they are as confined as it is" {
    confined.supported() catch return error.SkipZigTest;
    // Its program knows POSIX only. rust/host/windows_acts.zig tries the same there.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src/bin");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    // It stands for a test. The status is the number of the first line that went wrong. `status` cannot unwind, or `main`
    // would need a panic runtime.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\unsafe extern "C" {
        \\    fn fork() -> i32;
        \\    fn execv(p: *const u8, args: *const *const u8) -> i32;
        \\    fn waitpid(pid: i32, status: *mut i32, flags: i32) -> i32;
        \\    fn getppid() -> i32;
        \\    fn kill(pid: i32, signal: i32) -> i32;
        \\    fn pause() -> i32;
        \\    fn getenv(name: *const u8) -> *const u8;
        \\    fn open(p: *const u8, flags: i32) -> i32;
        \\    fn _exit(status: i32) -> !;
        \\}
        \\#[repr(C)] struct Args { program: *const u8, other: *const u8, outside: *const u8, end: *const u8 }
        \\unsafe extern "C" fn status(program: *const u8, args: *const Args) -> i32 {
        \\    unsafe {
        \\        let child = fork();
        \\        if child < 0 { return -1; }
        \\        if child == 0 { execv(program, args as *const *const u8); _exit(99); }
        \\        let mut status = 0;
        \\        if waitpid(child, &mut status, 0) != child { return -2; }
        \\        status
        \\    }
        \\}
        \\#[unsafe(no_mangle)] extern "C" fn main(n: i32, args: *const Args) -> i32 {
        \\    unsafe {
        \\        if n != 3 { return 100; }
        \\        let helper = getenv(b"CARGO_BIN_EXE_helper\0" as *const u8);
        \\        if helper as usize == 0 { return 1; }
        \\        if status(helper, args) != 0x700 { return 2; }
        \\        if status((*args).other, args) != 0x6300 { return 3; }
        \\        if kill(getppid(), 0) == 0 { return 4; }
        \\        if open(b"Cargo.toml\0" as *const u8, 0) < 0 { return 5; }
        \\        let child = fork();
        \\        if child == 0 { pause(); _exit(0); }
        \\        if kill(child, 9) != 0 { return 6; }
        \\        let mut end = 0;
        \\        if waitpid(child, &mut end, 0) != child || end != 9 { return 8; }
        \\        42
        \\    }
        \\}
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/bin/helper.rs", .data =
        \\#![no_main]
        \\unsafe extern "C" {
        \\    fn creat(p: *const u8, mode: u32) -> i32;
        \\    fn socket(a: i32, b: i32, c: i32) -> i32;
        \\    fn bind(fd: i32, to: *const u32, len: u32) -> i32;
        \\    fn calloc(n: usize, size: usize) -> *mut u32;
        \\}
        \\#[cfg(target_os = "macos")] const FAMILY: u32 = 0x210;
        \\#[cfg(target_os = "linux")] const FAMILY: u32 = 2;
        \\#[repr(C)] struct Args { program: *const u8, other: *const u8, outside: *const u8 }
        \\#[unsafe(no_mangle)] extern "C" fn main(_: i32, args: *const Args) -> i32 {
        \\    unsafe {
        \\        if creat((*args).outside, 420) >= 0 { return 1; }
        \\        let any = calloc(1, 16);
        \\        *any = FAMILY;
        \\        if bind(socket(2, 1, 0), any, 16) == 0 { return 2; }
        \\        7
        \\    }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const outside = try fs.path.join(a, &.{ fs.path.dirname(root).?, "outside" });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try build(t.io, .{ .dir = root }, &out.writer));
    const units = @import("../rust/package/units.zig");
    const app = try units.program(a, root, "app", checked.triple());
    const helper = try units.program(a, root, "helper", checked.triple());
    // Before Linux 6.12 it cannot end what it started.
    const all: u8 = if (builtin.os.tag == .linux and !@import("../rust/host/linux_rules.zig").scopes()) 6 else 42;
    const other: S = if (builtin.os.tag == .macos) "/usr/bin/true" else "/bin/true";
    try t.expectEqual(
        all,
        try confined.run(a, t.io, .{ .package = root, .test_of = &.{helper} }, app, &.{ other, outside }),
    );
    // A program that is no test starts nothing.
    try t.expectEqual(1, try confined.run(a, t.io, .{ .package = root }, app, &.{ other, outside }));
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "outside", .{}));
}

test "rust.check run makes a program responsible for itself with the grant of audio, and only then" {
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\unsafe extern "C" { fn getpid() -> i32; fn responsibility_get_pid_responsible_for_pid(pid: i32) -> i32; }
        \\#[unsafe(no_mangle)] extern "C" fn main() -> i32 {
        \\    unsafe {
        \\        let one = responsibility_get_pid_responsible_for_pid(getpid());
        \\        if one <= 0 { 1 } else if one == getpid() { 42 } else { 41 }
        \\    }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    // An own package, and one of others.
    for ([_]bool{ false, true }) |restricted| {
        for ([_]bool{ false, true }) |audio| {
            const o: RunOptions = .{ .build = .{ .dir = root }, .restricted = restricted, .audio = audio };
            try t.expectEqual(@as(u8, if (audio) 42 else 41), try run(t.io, o, &.{}, &out.writer));
        }
    }
}

test "rust.check run builds a program and confines it" {
    confined.supported() catch return error.SkipZigTest;
    // Its program knows POSIX only. rust/host/windows_acts.zig tries the same there.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "secret", .data = "s" });
    // Without a library nothing says what a panic does, so this calls no Rust function and has no check that can fail.
    // The status is the number of the first line that went wrong. The first two must work, and the rest must not.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\unsafe extern "C" {
        \\    fn creat(p: *const u8, mode: u32) -> i32;
        \\    fn open(p: *const u8, flags: i32) -> i32;
        \\    fn write(fd: i32, p: *const u8, n: usize) -> isize;
        \\    fn chmod(p: *const u8, mode: u32) -> i32;
        \\    fn unlink(p: *const u8) -> i32;
        \\    fn socket(a: i32, b: i32, c: i32) -> i32;
        \\    fn bind(fd: i32, to: *const u32, len: u32) -> i32;
        \\    fn calloc(n: usize, size: usize) -> *mut u32;
        \\    fn fork() -> i32;
        \\    fn getppid() -> i32;
        \\    fn kill(pid: i32, signal: i32) -> i32;
        \\}
        \\#[cfg(target_os = "macos")] const FAMILY: u32 = 0x210;
        \\#[cfg(target_os = "linux")] const FAMILY: u32 = 2;
        \\#[repr(C)] struct Args { program: *const u8, a: *const u8, b: *const u8, c: *const u8, d: *const u8 }
        \\#[unsafe(no_mangle)] extern "C" fn main(n: i32, args: *const Args) -> i32 {
        \\    unsafe {
        \\        if n != 5 && n != 6 { return 100; }
        \\        let file = creat((*args).a, 420);
        \\        if file < 0 { return 1; }
        \\        if write(file, (*args).a, 3) != 3 { return 2; }
        \\        if kill(getppid(), 0) == 0 { return 4; }
        \\        if creat((*args).b, 420) >= 0 { return 5; }
        \\        if open((*args).c, 0) >= 0 { return 6; }
        \\        if chmod((*args).c, 0) == 0 { return 7; }
        \\        if unlink((*args).c) == 0 { return 8; }
        \\        let any = calloc(1, 16);
        \\        *any = FAMILY;
        \\        if (bind(socket(2, 1, 0), any, 16) == 0) != (n == 6) { return 9; }
        \\        if open((*args).d, 0) >= 0 { return 10; }
        \\        if fork() >= 0 { return 11; }
        \\        if n == 6 && socket(1, 1, 0) >= 0 && FAMILY == 2 { return 12; }
        \\        42
        \\    }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const parent = fs.path.dirname(root).?;
    const inside = try fs.path.join(a, &.{ root, "inside" });
    const outside = try fs.path.join(a, &.{ parent, "outside" });
    const secret = try fs.path.join(a, &.{ parent, "secret" });
    const beside = try fs.path.join(a, &.{ root, "src", "beside" });
    const file = try fs.path.join(a, &.{ root, "src", "main.rs" });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    // A word more, and it expects the network, which one's own package has.
    try t.expectEqual(
        42,
        try run(t.io, .{ .build = .{ .dir = root } }, &.{ inside, outside, secret, "/etc/passwd", "net" }, &out.writer),
    );
    const app = try fs.path.join(a, &.{ root, "target", "blaze", "app" });
    const words: []const S = &.{ inside, outside, secret, "/etc/passwd" };
    try t.expectEqual(42, try confined.run(a, t.io, .{ .package = root }, app, words));
    // Others' packages stay as they were fetched, and what is given by hand is given.
    try t.expectEqual(1, try confined.run(a, t.io, .{ .package = root, .keep = true }, app, words));
    try t.expectEqual(5, try confined.run(a, t.io, .{ .package = root, .write = &.{parent} }, app, words));
    try tmp.dir.deleteFile(t.io, "outside");
    try t.expectEqual(6, try confined.run(a, t.io, .{ .package = root, .read = &.{secret} }, app, words));
    // Its first check writes the first name, which a file alone may not.
    try t.expectEqual(
        1,
        try run(t.io, .{ .build = .{ .dir = file } }, &.{ beside, outside, secret, "/etc/passwd" }, &out.writer),
    );
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "outside", .{}));
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "app/src/beside", .{}));
    try t.expectEqual(3, (try tmp.dir.statFile(t.io, "app/inside", .{})).size);
    try t.expectEqual(1, (try tmp.dir.readFileAlloc(t.io, "secret", a, .limited(8))).len);
}

test "rust.check a confined program changes what an open file is only where it may write" {
    confined.supported() catch return error.SkipZigTest;
    // Its program knows POSIX only.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    const as_it_was: Io.File.Permissions = .fromMode(0o644);
    for ([_]S{ "read", "input", "output" }) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "s", .flags = .{ .permissions = as_it_was } });
    }
    // The status is the number of the first line that went wrong. The first five must work, and the rest must not. What
    // is open for reading was granted, and the other two are open because the caller made them its input and output.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\unsafe extern "C" {
        \\    fn creat(p: *const u8, mode: u32) -> i32;
        \\    fn open(p: *const u8, flags: i32) -> i32;
        \\    fn fchmod(fd: i32, mode: u32) -> i32;
        \\    fn fchown(fd: i32, user: u32, group: u32) -> i32;
        \\    fn futimens(fd: i32, times: *const u8) -> i32;
        \\    fn geteuid() -> u32;
        \\    fn getegid() -> u32;
        \\}
        \\#[repr(C)] struct Args { program: *const u8, own: *const u8, read: *const u8, directory: *const u8, set: *const u8 }
        \\#[unsafe(no_mangle)] extern "C" fn main(_: i32, args: *const Args) -> i32 {
        \\    unsafe {
        \\        let file = creat((*args).own, 420);
        \\        if fchmod(file, 448) != 0 { return 1; }
        \\        let own = open((*args).own, 0);
        \\        if fchmod(own, 384) != 0 { return 2; }
        \\        if futimens(own, 0 as *const u8) != 0 { return 3; }
        \\        if fchown(own, geteuid(), getegid()) != 0 { return 4; }
        \\        let read = open((*args).read, 0);
        \\        if read < 0 { return 5; }
        \\        if fchmod(read, 511) == 0 { return 6; }
        \\        if futimens(read, 0 as *const u8) == 0 { return 7; }
        \\        if fchown(read, geteuid(), getegid()) == 0 { return 8; }
        \\        if fchmod(0, 511) == 0 { return 9; }
        \\        if fchmod(1, 511) == 0 { return 10; }
        \\        if fchmod(open((*args).directory, 0), 511) == 0 { return 11; }
        \\        let set = creat((*args).set, 448);
        \\        if set < 0 { return 12; }
        \\        fchmod(set, 2496);
        \\        42
        \\    }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const read = try tmp.dir.realPathFileAlloc(t.io, "read", a);
    const inside = try fs.path.join(a, &.{ root, "inside" });
    const set = try fs.path.join(a, &.{ root, "set" });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try build(t.io, .{ .dir = root }, &out.writer));
    const app = try fs.path.join(a, &.{ root, "target", "blaze", "app" });
    const input = try tmp.dir.openFile(t.io, "input", .{});
    defer input.close(t.io);
    const output = try tmp.dir.openFile(t.io, "output", .{ .mode = .read_write });
    defer output.close(t.io);
    // As `run` and as `test` start it.
    for ([_]?[]const S{ null, &.{} }) |programs| {
        try t.expectEqual(
            42,
            try confined.run(
                a,
                t.io,
                .{ .package = root, .test_of = programs, .read = &.{read}, .input_file = input, .output = output },
                app,
                &.{ inside, read, "/usr/lib", set },
            ),
        );
        for ([_]S{ "read", "input", "output" }) |name| {
            try t.expectEqual(
                as_it_was.toMode() & 0o777,
                (try tmp.dir.statFile(t.io, name, .{})).permissions.toMode() & 0o777,
            );
        }
        try t.expectEqual(0o600, (try tmp.dir.statFile(t.io, "app/inside", .{})).permissions.toMode() & 0o7777);
        // Linux refuses the right to run as another user, and macOS leaves it out.
        try t.expectEqual(0, (try tmp.dir.statFile(t.io, "app/set", .{})).permissions.toMode() & 0o6000);
        for ([_]S{ "app/inside", "app/set" }) |name| try tmp.dir.deleteFile(t.io, name);
    }
}

test "rust.check a confined program changes a file by its path only where it may write" {
    confined.supported() catch return error.SkipZigTest;
    // Its program knows POSIX only.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[profile.dev]\noverflow-checks=false\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "outside", .data = "s", .flags = .{ .permissions = .fromMode(0o644) } });
    // The status is the number of the step that went wrong.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\#[cfg(target_os = "macos")] const NOFOLLOW: i32 = 0x20;
        \\#[cfg(not(target_os = "macos"))] const NOFOLLOW: i32 = 0x100;
        \\#[cfg(target_os = "macos")] const HERE: i32 = -2;
        \\#[cfg(not(target_os = "macos"))] const HERE: i32 = -100;
        \\unsafe extern "C" {
        \\    fn creat(p: *const u8, mode: u32) -> i32;
        \\    fn write(fd: i32, bytes: *const u8, len: usize) -> isize;
        \\    fn close(fd: i32) -> i32;
        \\    fn chmod(p: *const u8, mode: u32) -> i32;
        \\    fn fchmodat(dir: i32, p: *const u8, mode: u32, flags: i32) -> i32;
        \\    fn chown(p: *const u8, user: u32, group: u32) -> i32;
        \\    fn utimensat(dir: i32, p: *const u8, times: *const u8, flags: i32) -> i32;
        \\    fn symlink(to: *const u8, p: *const u8) -> i32;
        \\    fn link(from: *const u8, p: *const u8) -> i32;
        \\    fn unlink(p: *const u8) -> i32;
        \\    fn rename(from: *const u8, to: *const u8) -> i32;
        \\    fn execve(p: *const u8, args: *const *const u8, env: *const *const u8) -> i32;
        \\    fn geteuid() -> u32;
        \\    fn getegid() -> u32;
        \\    fn pthread_create(id: *mut usize, how: *const u8, f: extern "C" fn(*const Args) -> *const u8, x: *const Args) -> i32;
        \\}
        \\#[repr(C)] struct Args { program: *const u8, own: *const u8, outside: *const u8, link: *const u8, other: *const u8, set: *const u8 }
        \\// Its mode lies in memory, where no filter sees it. So it must make no file at all.
        \\#[cfg(target_os = "macos")] unsafe extern "C" fn openat2(p: *const u8) -> i64 { -1 }
        \\#[cfg(not(target_os = "macos"))] unsafe extern "C" { fn syscall(n: i64, dir: i64, p: *const u8, how: *const u64, size: usize) -> i64; }
        \\#[cfg(not(target_os = "macos"))] unsafe extern "C" fn openat2(p: *const u8) -> i64 {
        \\    let how = [65u64, 2541, 0];
        \\    unsafe { syscall(437, -100, p, &how as *const [u64; 3] as *const u64, 24) }
        \\}
        \\// The name is now an own file and now a link to the other one.
        \\extern "C" fn swap(args: *const Args) -> *const u8 {
        \\    unsafe {
        \\        let a = &*args;
        \\        loop {
        \\            close(creat(a.other, 420));
        \\            rename(a.other, a.link);
        \\            symlink(a.outside, a.other);
        \\            rename(a.other, a.link);
        \\        }
        \\    }
        \\}
        \\#[unsafe(no_mangle)] extern "C" fn main(_: i32, args: *const Args) -> i32 {
        \\    unsafe {
        \\        let a = &*args;
        \\        let null = 0 as *const u8;
        \\        let script = b"#!/bin/sh\nexit 7\n\0";
        \\        let file = creat(a.own, 384);
        \\        if write(file, script as *const u8, 17) != 17 { return 1; }
        \\        close(file);
        \\        if chmod(a.own, 493) != 0 { return 2; }
        \\        if fchmodat(HERE, a.own, 448, NOFOLLOW) != 0 { return 3; }
        \\        if chown(a.own, geteuid(), getegid()) != 0 { return 4; }
        \\        if utimensat(HERE, a.own, null, 0) != 0 { return 5; }
        \\        // A file that can be started is no permission to start it.
        \\        let none = [null];
        \\        let list = &none as *const [*const u8; 1] as *const *const u8;
        \\        if execve(a.own, list, list) != -1 { return 6; }
        \\        if chmod(a.outside, 511) == 0 { return 7; }
        \\        if chown(a.outside, geteuid(), getegid()) == 0 { return 8; }
        \\        if utimensat(HERE, a.outside, null, 0) == 0 { return 9; }
        \\        if symlink(a.outside, a.link) != 0 { return 10; }
        \\        if chmod(a.link, 511) == 0 { return 11; }
        \\        unlink(a.link);
        \\        if link(a.outside, a.link) == 0 && chmod(a.link, 511) == 0 { return 12; }
        \\        unlink(a.link);
        \\        if openat2(a.set) != -1 { return 13; }
        \\        close(creat(a.set, 2541));
        \\        close(creat(a.set, 448));
        \\        chmod(a.set, 2541);
        \\        let mut id = 0usize;
        \\        if pthread_create(&mut id, null, swap, args) != 0 { return 14; }
        \\        let mut changed = 0;
        \\        let mut i = 0;
        \\        // On a busy machine the other thread can start late.
        \\        while i < 3000 || changed == 0 && i < 3000000 { if chmod(a.link, 511) == 0 { changed += 1; } i += 1; }
        \\        if changed == 0 { return 15; }
        \\        42
        \\    }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const outside = try tmp.dir.realPathFileAlloc(t.io, "outside", a);
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try build(t.io, .{ .dir = root }, &out.writer));
    const app = try fs.path.join(a, &.{ root, "target", "blaze", "app" });
    var inside: [4]S = undefined;
    for (&inside, [_]S{ "own", "link", "other", "set" }) |*to, name| to.* = try fs.path.join(a, &.{ root, name });
    const before = try tmp.dir.statFile(t.io, "outside", .{});
    // As `run` and as `test` start it.
    for ([_]?[]const S{ null, &.{} }) |programs| {
        try t.expectEqual(
            42,
            try confined.run(
                a,
                t.io,
                .{ .package = root, .test_of = programs, .read = &.{outside} },
                app,
                &.{ inside[0], outside, inside[1], inside[2], inside[3] },
            ),
        );
        const after = try tmp.dir.statFile(t.io, "outside", .{});
        try t.expectEqual(before.permissions.toMode(), after.permissions.toMode());
        try t.expectEqual(before.mtime, after.mtime);
        try t.expectEqual(0o700, (try tmp.dir.statFile(t.io, "app/own", .{})).permissions.toMode() & 0o7777);
        // Linux refuses the right to run as another user, and macOS leaves it out.
        try t.expectEqual(0, (try tmp.dir.statFile(t.io, "app/set", .{})).permissions.toMode() & 0o6000);
        for (inside) |made| Io.Dir.cwd().deleteFile(t.io, made) catch |err| if (err != error.FileNotFound) return err;
    }
}

test "rust.check build writes a program for every target from any machine" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\nmade={path='../made'}\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\#![no_main]
        \\#![feature(lang_items)]
        \\#[allow(unused_imports)] use made::Give;
        \\#[lang = "panic_cannot_unwind"] fn stuck() -> ! { loop {} }
        \\#[lang = "eh_personality"] fn personality() {}
        \\unsafe extern "C" { fn abs(x: i32) -> i32; }
        \\// Without a library nothing says what a panic does, so this calls no Rust function.
        \\#[cfg(target_os = "macos")] const SYSTEM: i32 = 1;
        \\#[cfg(target_os = "linux")] const SYSTEM: i32 = 2;
        \\#[cfg(target_os = "windows")] const SYSTEM: i32 = 3;
        \\#[cfg(target_arch = "x86_64")] const MACHINE: i32 = 10;
        \\#[cfg(target_arch = "aarch64")] const MACHINE: i32 = 20;
        \\const CODE: i32 = -SYSTEM - MACHINE;
        \\#[used] #[cfg_attr(target_os = "macos", unsafe(link_section = "__DATA,__mod_init_func"))]
        \\#[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array.00099"))]
        \\#[cfg_attr(target_os = "windows", unsafe(link_section = ".CRT$XCU"))]
        \\static START: extern "C" fn() = { extern "C" fn start() {} start };
        \\#[unsafe(no_mangle)] extern "C" fn main() -> i32 { unsafe { abs(CODE) } }
    });
    // A macro crate and what it uses are for this system, and are checked too.
    try tmp.dir.createDirPath(t.io, "made/src");
    try tmp.dir.createDirPath(t.io, "used/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "made/Cargo.toml",
        .data = "[package]\nname='made'\nversion='1.0.0'\nedition='2024'\n[lib]\nproc-macro=true\n[dependencies]\nused={path='../used'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "made/src/lib.rs",
        .data = "#[proc_macro_derive(Give)] pub fn give(i: u8) -> u8 { used::HERE; i }",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "used/Cargo.toml",
        .data = "[package]\nname='used'\nversion='1.0.0'\nedition='2024'\n",
    });
    const here_only = try fmt.allocPrint(
        a,
        "#[cfg(all(target_os = \"{s}\", target_arch = \"{s}\"))] pub const HERE: u8 = 1;",
        .{
            if (std.mem.endsWith(u8, checked.triple(), "darwin"))
                "macos"
            else if (std.mem.endsWith(u8, checked.triple(), "msvc"))
                "windows"
            else
                "linux",
            checked.triple()[0..std.mem.findScalar(u8, checked.triple(), '-').?],
        },
    );
    try tmp.dir.writeFile(t.io, .{ .sub_path = "used/src/lib.rs", .data = here_only });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    for (Target.systems, [_]S{
        "\xcf\xfa\xed\xfe",
        "\x7fELF",
        "\x7fELF",
        "MZ\x00\x00",
    }, [_]u8{ 21, 22, 12, 13 }) |target, magic, code| {
        const name = try std.mem.concat(a, u8, &.{ @tagName(target), target.ending() });
        const file = try fs.path.join(a, &.{ root, name });
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{t}: {s}", .{ target, out.written() });
        try t.expectEqual(0, try build(t.io, .{ .dir = root, .output = file, .target = target }, &out.writer));
        const bytes = try tmp.dir.readFileAlloc(t.io, try fs.path.join(a, &.{ "app", name }), a, .unlimited);
        try t.expectEqualStrings(magic, bytes[0..4]);
        if (target != Target.host) {
            try t.expectError(
                error.GapConfinedRunner,
                run(t.io, .{ .build = .{ .dir = root, .target = target } }, &.{}, &out.writer),
            );
            continue;
        }
        const got = try process.run(a, t.io, .{ .argv = &.{file} });
        try @import("../fast/exits.zig").expect(a, file, &.{}, got.term, code);
    }
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "used/src/lib.rs",
        .data = try std.mem.concat(a, u8, &.{ here_only, " const WRONG: u8 = true;" }),
    });
    for (Target.systems) |target| {
        var out = Io.Writer.Allocating.init(a);
        try t.expectEqual(1, try build(t.io, .{ .dir = root, .target = target }, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), "used/src/lib.rs:1:") != null);
    }
}

/// The names in one section of a WebAssembly module, each with its kind.
fn wasmExports(a: A, bytes: S) !std.StringArrayHashMapUnmanaged(u8) {
    var found: std.StringArrayHashMapUnmanaged(u8) = .empty;
    var r: Io.Reader = .fixed(bytes);
    if (!std.mem.eql(u8, try r.take(8), "\x00asm\x01\x00\x00\x00")) return error.InvalidWasm;
    while (r.bufferedLen() != 0) {
        const id = try r.takeByte();
        var section: Io.Reader = .fixed(try r.take(try r.takeLeb128(u32)));
        if (id == 2) return error.WasmImport;
        if (id != 7) continue;
        for (0..try section.takeLeb128(u32)) |_| {
            const name = try section.take(try section.takeLeb128(u32));
            try found.put(a, name, try section.takeByte());
            _ = try section.takeLeb128(u32);
        }
    }
    return found;
}

test "wasm a package and what it depends on are one module of its exported functions" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "app/spring/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2024'\n[dependencies]\nspring={path='spring'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/spring/Cargo.toml",
        .data = "[package]\nname='spring'\nversion='1.0.0'\nedition='2024'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/spring/src/lib.rs", .data =
        \\pub fn pull(x: f32, rest: f32) -> f32 { (x - rest) * 0.5 }
        \\// The app does not export what only its dependency marks.
        \\#[unsafe(no_mangle)] pub extern "C" fn unused() -> u32 { 7 }
    });
    const app =
        \\#![feature(link_llvm_intrinsics, lang_items)]
        \\#![allow(internal_features)]
        \\#[lang = "panic_bounds_check"] fn bounds(_: usize, _: usize) -> ! { loop {} }
        \\#[lang = "panic_const_add_overflow"] fn overflow() -> ! { loop {} }
        \\unsafe extern "llvm-intrinsic" {
        \\    #[link_name = "llvm.wasm.memory.grow.i32"] fn grow(memory: u32, pages: usize) -> usize;
        \\    #[link_name = "llvm.wasm.memory.size.i32"] fn pages(memory: u32) -> usize;
        \\}
        \\#[blaze::limit(io, alloc)]
        \\#[unsafe(no_mangle)] pub extern "C" fn size() -> usize { unsafe { pages(0) } }
        \\#[blaze::limit(io)]
        \\#[unsafe(no_mangle)] pub extern "C" fn reserve(pages: usize) -> usize { unsafe { grow(0, pages) } }
        \\#[unsafe(no_mangle)] pub extern "C" fn relax(at: *mut [f32; 64], rest: f32) -> f32 {
        \\    let xs = unsafe { &mut *at };
        \\    let mut i = 0;
        \\    let mut sum = 0.0;
        \\    while i < 64 {
        \\        xs[i] = spring::pull(xs[i], rest);
        \\        sum = sum + xs[i];
        \\        i += 1;
        \\    }
        \\    sum
        \\}
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = app });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const file = try fs.path.join(a, &.{ root, "app.wasm" });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try build(t.io, .{ .dir = root, .output = file, .target = .wasm32 }, &out.writer));
    const exported = try wasmExports(a, try tmp.dir.readFileAlloc(t.io, "app/app.wasm", a, .unlimited));
    try t.expectEqual(4, exported.count());
    try t.expectEqual(0, exported.get("size").?);
    try t.expectEqual(0, exported.get("reserve").?);
    try t.expectEqual(0, exported.get("relax").?);
    try t.expectEqual(2, exported.get("memory").?);
    // Memory belongs to the instance. Reading its size needs state, and growing it needs allocation too.
    for ([_]S{ "alloc", "state" }) |forbidden| {
        const stricter = try std.mem.replaceOwned(
            u8,
            a,
            app,
            "#[blaze::limit(io)]",
            try fmt.allocPrint(a, "#[blaze::limit({s})]", .{forbidden}),
        );
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = stricter });
        try t.expect(0 != try build(t.io, .{ .dir = root, .output = file, .target = .wasm32 }, &out.writer));
        try t.expect(std.mem.indexOf(
            u8,
            out.written(),
            try fmt.allocPrint(a, "Forbidden effect {s} in reserve", .{forbidden}),
        ) != null);
    }
    // A host without a linker has no other name to call.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = "pub fn f() -> u32 { 1 }" });
    try t.expect(0 != try build(t.io, .{ .dir = root, .output = file, .target = .wasm32 }, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "MissingExport") != null);
}

test "rust.check a program that uses std runs" {
    const t = testing;
    const host = Target.host orelse return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // Elsewhere the ladder's run rung builds programs like this one, and this takes long without optimisation.
    const named = os_fast.envVar("BLAZE_STD");
    if (named == null and builtin.os.tag != .linux) return error.SkipZigTest;
    const place = named orelse try session.pinned(a);
    const source = Io.Dir.cwd().realPathFileAlloc(t.io, place, a) catch |err| {
        debug.print(
            "no source of the standard library in {s}: name one in BLAZE_STD, as .github/workflows/ci.yml does\n",
            .{place},
        );
        return err;
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "hello.rs", .data =
        \\use std::{cell::RefCell, collections::HashMap, sync::mpsc, thread};
        \\struct Last(mpsc::Sender<String>);
        \\impl Drop for Last { fn drop(&mut self) { let _ = self.0.send("dropped with its thread".to_string()); } }
        \\struct Loud(&'static str);
        \\impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
        \\fn deep(n: usize, at: &[usize]) -> usize { let _l = Loud("deep"); if n == 0 { at[at.len()] } else { deep(n - 1, at) + 1 } }
        \\thread_local! { static LAST: RefCell<Option<Last>> = const { RefCell::new(None) }; }
        \\fn main() {
        \\    println!("hello {}", std::env::args().skip(1).collect::<Vec<_>>().join("+"));
        \\    let squares: HashMap<u64, u64> = (0..100).map(|i| (i, i * i)).collect();
        \\    println!("{} {:.2}", squares.values().sum::<u64>(), 2f64.sqrt());
        \\    shortest_decimals();
        \\    let (send, receive) = mpsc::channel();
        \\    let named = thread::Builder::new().name("worker".into()).spawn(move || {
        \\        LAST.with(|l| *l.borrow_mut() = Some(Last(send)));
        \\        thread::current().name().map(str::len)
        \\    });
        \\    println!("{:?} {}", named.unwrap().join().unwrap(), receive.recv().unwrap());
        \\    println!("{:?}", std::fs::read("/no/such/file").map_err(|e| e.kind()));
        \\    #[cfg(panic = "unwind")] panics();
        \\    #[cfg(target_arch = "aarch64")]
        \\    {
        \\        use core::arch::aarch64::{vld1q_u8, vpaddlq_u8, vst1q_u16};
        \\        let bytes = [255u8, 255, 0, 0, 128, 128, 1, 2, 255, 2, 63, 64, 127, 128, 200, 100];
        \\        let mut sums = [0u16; 8];
        \\        // Both arrays span exactly one NEON vector.
        \\        unsafe { vst1q_u16(sums.as_mut_ptr(), vpaddlq_u8(vld1q_u8(bytes.as_ptr()))) };
        \\        for i in 0..8 {
        \\            assert_eq!(sums[i], bytes[2 * i] as u16 + bytes[2 * i + 1] as u16);
        \\        }
        \\        println!("vpaddlq_u8 {}", sums[0]);
        \\    }
        \\    utf8_boundaries();
        \\    std::process::exit(37);
        \\}
        \\#[cfg(panic = "unwind")] fn panics() {
        \\    std::panic::set_hook(Box::new(|p| println!("panic at line {}", p.location().unwrap().line())));
        \\    println!("{}", std::panic::catch_unwind(|| deep(2, &[7])).is_err());
        \\    let e = thread::spawn(|| { let _l = Loud("thread"); panic!("told {}", std::env::args().count()) }).join().unwrap_err();
        \\    println!("{:?}", e.downcast_ref::<String>());
        \\    let again = std::panic::catch_unwind(|| { let _l = Loud("outer"); let e = std::panic::catch_unwind(|| panic!("in")).unwrap_err(); std::panic::resume_unwind(e) });
        \\    println!("{:?}", again.unwrap_err().downcast_ref::<&str>());
        \\}
        \\fn utf8_boundaries() {
        \\    let mut bytes = "𐍈".repeat(1024).into_bytes();
        \\    assert!(std::str::from_utf8(&bytes).is_ok());
        \\    // The first malformed character wins even if a later group is also bad.
        \\    bytes[4095] = b'x';
        \\    for index in [15, 63, 511, 512, 575, 576, 1023, 2559, 2560, 4094] {
        \\        let save = bytes[index];
        \\        bytes[index] = 0xff;
        \\        let error = std::str::from_utf8(&bytes).unwrap_err();
        \\        assert_eq!(error.valid_up_to(), index & !3);
        \\        assert_eq!(error.error_len(), Some((index % 4).max(1)));
        \\        bytes[index] = save;
        \\    }
        \\    assert_eq!(std::str::from_utf8(&bytes[..4095]).unwrap_err().error_len(), None);
        \\    bytes.fill(b'a');
        \\    for len in 1..=3 {
        \\        bytes[64 - len..64].copy_from_slice(&"𐍈".as_bytes()[..len]);
        \\        let error = std::str::from_utf8(&bytes).unwrap_err();
        \\        assert_eq!(error.valid_up_to(), 64 - len);
        \\        assert_eq!(error.error_len(), Some(len));
        \\        bytes[..64].fill(b'a');
        \\    }
        \\}
        \\fn shortest_decimals() {
        \\    // Only the middle value can stop at the first scaled integral digit.
        \\    let x = 0.0001f64;
        \\    assert_eq!(x.next_down().to_string(), "0.00009999999999999999");
        \\    assert_eq!(x.to_string(), "0.0001");
        \\    assert_eq!(x.next_up().to_string(), "0.00010000000000000002");
        \\    // At this midpoint Grisu defers to Dragon. Only one neighbor rounds to 1e23.
        \\    assert_eq!(format!("{:e}", 1e23f64), "1e23");
        \\    assert_eq!(format!("{:e}", 1e23f64.next_up()), "1.0000000000000001e23");
        \\    assert_eq!(format!("{:e}", f32::from_bits(1)), "1e-45");
        \\}
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const lease = try pool.acquirePool(t.io, try threads());
    defer lease.release();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    var lib = try Library.open(a, general, t.io, source, .to(host.triple()), null, lease.pool);
    _ = try lib.index(a, general, @intCast(lease.pool.threadCount()));
    const file = try fs.path.join(a, &.{ dir, "hello" });
    const made = try make(
        a,
        t.io,
        dir,
        &lib,
        .{ .dir = try fs.path.join(a, &.{ dir, "hello.rs" }), .output = file, .target = host },
        lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, made.status);
    @import("../rust/flow/drops/audit.zig").allow(.states);
    const got = try process.run(a, t.io, .{ .argv = &.{ file, "one", "two" } });
    try t.expectEqualStrings("", got.stderr);
    const neon = if (builtin.cpu.arch == .aarch64) "vpaddlq_u8 510\n" else "";
    try t.expectEqualStrings("hello one+two\n328350 1.41\nSome(6) dropped with its thread\nErr(NotFound)\n" ++
        // A Windows target has no unwinding yet.
        (if (builtin.os.tag == .windows) "" else "panic at line 6\ndrop deep\ndrop deep\ndrop deep\ntrue\n" ++
            "panic at line 39\ndrop thread\nSome(\"told 3\")\n" ++
            "panic at line 41\ndrop outer\nSome(\"in\")\n") ++ neon, got.stdout);
    try @import("../fast/exits.zig").expect(a, file, &.{ "one", "two" }, got.term, 37);
    // Scripts ask about this machine, by its name or without one. What they ask is like the question of anyhow.
    var live: @import("scripts.zig").Live = undefined;
    live.probes = true;
    live.library = &lib;
    live.others = .empty;
    const prober: @import("prober.zig").Prober = .{
        .io = t.io,
        .source = source,
        .context = &live,
        .library = @import("scripts.zig").Live.probed,
    };
    const args = [_]S{
        "--edition=2021", "--crate-name=asked", "--crate-type=lib", "--emit=dep-info,metadata",
        "--out-dir",      "/out/probe",         "/source/asked.rs", "--target",
        graph.machine,
    };
    const works =
        "#![feature(error_generic_member_access)]\nuse std::{backtrace::Backtrace, error::Request};\npub fn give<'a>(r: &mut Request<'a>, b: &'a Backtrace) { r.provide_ref(b); }\n";
    for ([_]S{
        works,
        works ++ "pub fn no() -> u8 { Backtrace::missing() }\n",
    }, [_]meta.Tag(@import("../rust/host/mod.zig").probes.Answer){
        .stdout,
        .rejected,
    }) |text, expected| {
        for ([_][]const S{ &args, args[0 .. args.len - 2] }) |asked| {
            const answer = try prober.compiler().answer(@constCast(&prober), a, .{
                .host = graph.machine,
                .target = graph.machine,
                .args = asked,
                .files = &.{.{ .name = "/source/asked.rs", .text = text }},
            });
            if (answer == .gap) debug.print("a probe has no answer: {s}\n", .{answer.gap});
            try t.expectEqual(expected, meta.activeTag(answer));
        }
    }
}

test "rust.check test inventory from a real harness matches a run and a rerun" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out: Io.Writer.Allocating = .init(a);
    const made = try trial.build("#[test] fn one() {} #[test] #[ignore] fn later() { panic!() }", &out.writer);
    for ([_]bool{ true, false, false }, [_]bool{ false, false, true }) |list, rerun| {
        var events: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{events.written()});
        try t.expectEqual(
            0,
            try runMade(
                a,
                t.io,
                made,
                .{ .quiet = true, .events = &events.writer, .list = list, .rerun = rerun },
                &.{},
                &out.writer,
            ),
        );
        try t.expectEqual(2, std.mem.count(u8, events.written(), "\"listed\""));
        try t.expectEqual(@as(usize, if (list) 0 else 2), std.mem.count(u8, events.written(), "\"result\""));
        try t.expect(std.mem.find(u8, events.written(), "\"complete\":true") != null);
    }
}

test "project.world a crate that does no input or output can be tested" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var trial: Trial = undefined;
    try trial.open(arena.allocator());
    defer trial.close();
    var out = Io.Writer.Allocating.init(arena.allocator());
    errdefer debug.print("{s}", .{out.written()});
    const head = "#![feature(register_tool, custom_inner_attributes)] #![register_tool(blaze)] #![blaze::sans_io] ";
    const made = try trial.build(
        head ++
            "pub fn twice(n: u32) -> u32 { n.wrapping_mul(2) } #[test] fn doubles() { assert!(twice(2) == 4); println!(\"doubled\"); }",
        &out.writer,
    );
    try t.expectEqual(1, made.programs.len);
    try t.expectEqual(0, try runMade(arena.allocator(), t.io, made, .{ .quiet = true }, &.{}, &out.writer));
}

test "project.world loops in a function that must not panic" {
    // A loop kind, the function with it, its call, what that gives, and else where the panic comes from. The real
    // library decides this: `for` over a slice goes through functions of it, and an assertion there that holds always
    // must not count.
    const Loop = struct { S, S, S, union(enum) { gives: S, panics: S } };
    const loops = [_]Loop{
        .{ "slice", "(l: &[u32]) -> u32 { let mut n = 0; for x in l { n ^= x; } n }", "(&[1, 6])", .{ .gives = "7" } },
        .{
            "empty",
            "(l: &[()]) -> u32 { let mut n = 0; for _ in l { n ^= 3; } n }",
            "(&[(), (), ()])",
            .{ .gives = "3" },
        },
        .{
            "given",
            "<T: Copy + PartialEq>(l: &[T], t: T) -> bool { for &x in l { if x == t { return true; } } false }",
            "(&[1, 2], 2)",
            .{ .gives = "true" },
        },
        .{
            "array",
            "(l: [u32; 3]) -> u32 { let mut n = 0; for x in l { n ^= x; } n }",
            "([1, 2, 4])",
            .{ .gives = "7" },
        },
        .{
            "vec",
            "(l: &Vec<u32>) -> u32 { let mut n = 0; for x in l { n ^= x; } n }",
            "(&vec![1, 6])",
            .{ .gives = "7" },
        },
        .{
            "iter",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter() { n ^= x; } n }",
            "(&[1, 6])",
            .{ .gives = "7" },
        },
        .{
            "iter_mut",
            "(l: &mut [u32]) -> u32 { for x in l.iter_mut() { *x ^= 1; } let mut n = 0; for x in l { n ^= *x; } n }",
            "(&mut [1, 6, 8])",
            .{ .gives = "14" },
        },
        .{
            "rev",
            "(l: &[u32]) -> u32 { let mut n = 0u32; for x in l.iter().rev() { n = n.wrapping_mul(3) ^ x; } n }",
            "(&[1, 2])",
            .{ .gives = "7" },
        },
        .{
            "copied",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter().copied() { n ^= x; } n }",
            "(&[1, 6])",
            .{ .gives = "7" },
        },
        .{
            "map",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter().map(|x| x ^ 8) { n ^= x; } n }",
            "(&[1, 2, 4])",
            .{ .gives = "15" },
        },
        .{
            "filter",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter().filter(|x| **x > 1) { n ^= x; } n }",
            "(&[1, 6])",
            .{ .gives = "6" },
        },
        .{
            "take",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter().take(1) { n ^= x; } n }",
            "(&[1, 6])",
            .{ .gives = "1" },
        },
        .{
            "skip",
            "(l: &[u32]) -> u32 { let mut n = 0; for x in l.iter().skip(1) { n ^= x; } n }",
            "(&[1, 6])",
            .{ .gives = "6" },
        },
        .{
            "chain",
            "(l: &[u32], r: &[u32]) -> u32 { let mut n = 0; for x in l.iter().chain(r) { n ^= x; } n }",
            "(&[1, 2], &[4])",
            .{ .gives = "7" },
        },
        .{
            "zip",
            "(l: &[u32], r: &[u32]) -> u32 { let mut n = 0; for (x, y) in l.iter().zip(r) { n ^= x & y; } n }",
            "(&[1, 6], &[3, 4])",
            .{ .gives = "5" },
        },
        .{
            "chars",
            "(l: &str) -> u32 { let mut n = 0; for x in l.chars() { n ^= x as u32; } n }",
            "(\"abc\")",
            .{ .gives = "96" },
        },
        .{
            "char_indices",
            "(l: &str) -> usize { let mut n = 0; for (i, x) in l.char_indices() { n ^= i ^ x as usize; } n }",
            "(\"abc\")",
            .{ .gives = "99" },
        },
        .{
            "bytes",
            "(l: &str) -> u32 { let mut n = 0; for x in l.bytes() { n ^= x as u32; } n }",
            "(\"abc\")",
            .{ .gives = "96" },
        },
        .{
            "split",
            "(l: &str) -> usize { let mut n = 0; for x in l.split(|c| c == ',') { n ^= x.len(); } n }",
            "(\"a,bc\")",
            .{ .gives = "3" },
        },
        .{ "range", "(l: u32) -> u32 { let mut n = 0; for x in 0..l { n ^= x; } n }", "(3)", .{ .gives = "3" } },
        .{ "range_to", "(l: u32) -> u32 { let mut n = 0; for x in 0..=l { n ^= x; } n }", "(4)", .{ .gives = "4" } },
        .{
            "range_rev",
            "(l: u32) -> u32 { let mut n = 0; for x in (0..l).rev() { n ^= x; } n }",
            "(3)",
            .{ .gives = "3" },
        },
        // Without a `for`, by the same length.
        .{ "any", "(l: &[u32]) -> bool { l.iter().any(|x| *x == 2) }", "(&[1, 2])", .{ .gives = "true" } },
        .{
            "position",
            "(l: &[u32]) -> Option<usize> { l.iter().position(|x| *x == 2) }",
            "(&[1, 2])",
            .{ .gives = "Some(1)" },
        },
        .{ "len", "(l: &[u32]) -> usize { l.iter().len() }", "(&[1, 2])", .{ .gives = "2" } },
        .{ "max", "(l: &[u32]) -> Option<&u32> { l.iter().max() }", "(&[1, 2])", .{ .gives = "Some(&2)" } },
        // The count can go over, a size of 0 panics, and the search for a character expects its bytes to fit.
        .{
            "enumerate",
            "(l: &[u32]) -> usize { let mut n = 0; for (i, x) in l.iter().enumerate() { n ^= i ^ *x as usize; } n }",
            "(&[1, 2])",
            .{ .panics = "add" },
        },
        .{
            "chunks",
            "(l: &[u32]) -> usize { let mut n = 0; for x in l.chunks(2) { n ^= x.len(); } n }",
            "(&[1, 2])",
            .{ .panics = "chunks" },
        },
        .{
            "chunks_exact",
            "(l: &[u32]) -> usize { let mut n = 0; for x in l.chunks_exact(2) { n ^= x.len(); } n }",
            "(&[1, 2])",
            .{ .panics = "chunks_exact" },
        },
        .{
            "windows",
            "(l: &[u32]) -> usize { let mut n = 0; for x in l.windows(2) { n ^= x.len(); } n }",
            "(&[1, 2])",
            .{ .panics = "windows" },
        },
        .{
            "step_by",
            "(l: u32) -> u32 { let mut n = 0; for x in (0..l).step_by(2) { n ^= x; } n }",
            "(4)",
            .{ .panics = "step_by" },
        },
        .{
            "split_char",
            "(l: &str) -> usize { let mut n = 0; for x in l.split(',') { n ^= x.len(); } n }",
            "(\"a,bc\")",
            .{ .panics = "split" },
        },
    };
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const head = "#![feature(register_tool)] #![register_tool(blaze)]\n";
    var good: ArrayList(u8) = .empty;
    try good.appendSlice(a, head);
    for (loops) |loop| {
        const function = try fmt.allocPrint(a, "#[blaze::limit(panic, alloc, block)] fn {s}{s}\n", .{
            loop[0],
            loop[1],
        });
        switch (loop[3]) {
            .gives => |value| try good.print(a, "{s}#[test] fn t_{s}() {{ assert_eq!({s}{s}, {s}); }}\n", .{
                function,
                loop[0],
                loop[0],
                loop[2],
                value,
            }),
            // One refusal hides the next, so each has a build.
            .panics => |from| {
                var said = Io.Writer.Allocating.init(a);
                errdefer debug.print("{s}: {s}\n", .{ loop[0], said.written() });
                try trial.tmp.dir.writeFile(t.io, .{
                    .sub_path = "app/src/lib.rs",
                    .data = try fmt.allocPrint(a, "{s}{s}#[test] fn t() {{ {s}{s}; }}\n", .{
                        head,
                        function,
                        loop[0],
                        loop[2],
                    }),
                });
                const made = try make(
                    a,
                    t.io,
                    trial.dir,
                    &trial.lib,
                    .{ .dir = trial.dir, .tests = true, .target = trial.host },
                    trial.lease.pool,
                    &said.writer,
                );
                try t.expect(made.status != 0);
                try t.expect(std.mem.find(
                    u8,
                    said.written(),
                    try fmt.allocPrint(a, "Forbidden effect panic in {s} -> {s}", .{ loop[0], from }),
                ) != null);
            },
        }
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}\n", .{out.written()});
    const made = try trial.build(good.items, &out.writer);
    try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
}

test "project.world a function that takes a lock or first uses a value of its thread does no io" {
    if (comptime Target.host == null) return error.SkipZigTest;
    // Share the harness on each target. A lock can end the harness, and a
    // thread-local destructor registers with the system. Neither is user IO.
    const source =
        \\#![feature(register_tool)] #![register_tool(blaze)]
        \\use std::sync::Mutex;
        \\#[blaze::limit(io)] fn next(count: &Mutex<u32>) -> u32 { let mut held = count.lock().unwrap(); *held += 1; *held }
        \\#[test] fn lock_counts() { let count = Mutex::new(1); assert_eq!((next(&count), next(&count)), (2, 3)); }
        \\
        \\use std::cell::RefCell;
        \\thread_local! { static SEEN: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) }; }
        \\#[blaze::limit(io)] fn note(x: u32) -> usize { SEEN.with_borrow_mut(|seen| { seen.push(x); seen.len() }) }
        \\#[test] fn thread_counts() { assert_eq!((note(1), note(2)), (1, 2)); }
        \\
    ;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}\n", .{out.written()});
    const made = try trial.build(source, &out.writer);
    var events: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{events.written()});
    try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true, .events = &events.writer }, &.{}, &out.writer));
    try t.expectEqual(2, std.mem.count(u8, events.written(), "\"outcome\":\"ok\""));
    try t.expect(std.mem.find(u8, events.written(), "\"complete\":true") != null);

    // The Linux standard library reaches the system in different ways.
    if (trial.host == .x86_64_linux) return;
    var linux: Trial = undefined;
    try linux.openFor(a, .x86_64_linux);
    defer linux.close();
    _ = try linux.build(source, &out.writer);
}

/// A package whose tests are built and run here, with the library open for all its builds.
const Trial = struct {
    a: A,
    host: Target,
    tmp: testing.TmpDir,
    dir: S,
    lease: pool.SharedPoolLease,
    lib: Library,

    fn open(t: *Trial, a: A) !void {
        return t.openFor(a, Target.host orelse return error.SkipZigTest);
    }

    /// Programs for another system than this one are built and cannot run.
    fn openFor(t: *Trial, a: A, host: Target) !void {
        const io = testing.io;
        // Every test runs there each time, and nothing goes on after a panic.
        if (builtin.os.tag == .windows) return error.SkipZigTest;
        confined.supported() catch return error.SkipZigTest;
        const named = os_fast.envVar("BLAZE_STD");
        if (named == null and builtin.os.tag != .linux) return error.SkipZigTest;
        const source = named orelse try session.pinned(a);
        t.* = .{
            .a = a,
            .host = host,
            .tmp = testing.tmpDir(.{}),
            .dir = undefined,
            .lease = undefined,
            .lib = undefined,
        };
        errdefer t.tmp.cleanup();
        try t.tmp.dir.createDirPath(io, "app/src");
        try t.tmp.dir.writeFile(io, .{
            .sub_path = "app/Cargo.toml",
            .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2024'\n",
        });
        t.dir = try t.tmp.dir.realPathFileAlloc(io, "app", a);
        t.lease = try acquire(io);
        errdefer t.lease.release();
        t.lib = try Library.open(a, general, io, source, .to(host.triple()), null, t.lease.pool);
        _ = try t.lib.index(a, general, @intCast(t.lease.pool.threadCount()));
    }

    fn close(t: *Trial) void {
        // Large functions of the library are not walked to the end.
        @import("../rust/flow/drops/audit.zig").allow(.states);
        t.lease.release();
        t.tmp.cleanup();
    }

    fn build(t: *Trial, text: S, w: *Io.Writer) !Made {
        try t.tmp.dir.writeFile(testing.io, .{ .sub_path = "app/src/lib.rs", .data = text });
        const made = try make(
            t.a,
            testing.io,
            t.dir,
            &t.lib,
            .{ .dir = t.dir, .tests = true, .target = t.host },
            t.lease.pool,
            w,
        );
        try testing.expectEqual(0, made.status);
        return made;
    }

    fn selection(t: *Trial, made: Made) !passed.Plan {
        const env = try testEnvironment(t.a, testing.io, made, try unitOf(t.a, made, made.programs[0], true));
        return (try passed.plan(t.a, testing.io, made.programs[0], &.{}, &env, false, made.dir, .build)) orelse
            error.SkipZigTest;
    }

    fn outcomes(t: *Trial, made: Made, prefix: S, count: usize) !S {
        const p = try t.selection(made);
        var orders: ArrayList(S) = .empty;
        for (p.record.passed) |pass| {
            for (pass.inputs) |q| {
                if (std.mem.startsWith(u8, q.given, prefix)) try orders.append(t.a, q.given);
            }
        }
        try testing.expectEqual(count, orders.items.len);
        std.mem.sort(S, orders.items, {}, struct {
            fn less(_: void, x: S, y: S) bool {
                return std.mem.lessThan(u8, x, y);
            }
        }.less);
        return std.mem.join(t.a, " ", orders.items);
    }

    fn printing(t: *Trial, made: Made) !void {
        const io = testing.io;
        const file = made.programs[0];
        const captured = try t.outcomes(made, "race-", 3);
        // The CLI disables learning with harness flags. Read these runs' file
        // questions too, to compare each world's order independently of output.
        for (0..18) |i| {
            const folder = try passed.room(t.a, io, file);
            defer Io.Dir.cwd().deleteTree(io, folder) catch unreachable;
            const p = (try passed.plan(
                t.a,
                io,
                file,
                &.{print_prefix},
                &try testEnvironment(t.a, io, made, try unitOf(t.a, made, file, true)),
                true,
                made.dir,
                .build,
            )).?;
            try passed.tell(t.a, io, file, p, folder, &.{});
            const args: []const S = switch (i) {
                0 => &.{ print_prefix, "--test-threads=1" },
                1 => &.{ print_prefix, "--test-threads=1", "--nocapture" },
                else => &.{ print_prefix, "--test-threads=3", "--nocapture" },
            };
            try testing.expectEqual(
                0,
                try confined.run(
                    t.a,
                    io,
                    .{ .package = made.dir, .test_of = made.started, .told = folder, .quiet = true },
                    file,
                    args,
                ),
            );
            try passed.learn(t.a, io, file, &p, folder);
            try testing.expectEqualStrings(captured, try t.outcomes(made, "race-", 3));
        }
    }

    fn deadlock(t: *Trial, made: Made) !void {
        const io = testing.io;
        const file = made.programs[0];
        const folder = try passed.room(t.a, io, file);
        defer Io.Dir.cwd().deleteTree(io, folder) catch unreachable;
        try passed.tell(t.a, io, file, null, folder, &.{});
        const args: []const S = &.{ "--ignored", "deadlock" };
        if (builtin.os.tag == .macos) {
            var env = try confined.environment(t.a);
            try env.put(passed.variable, folder);
            const got = try confined.capture(t.a, io, made.dir, file, args, true, &env);
            errdefer debug.print("{s}{s}", .{ got.stdout, got.stderr });
            try testing.expect(got.end == .term and got.end.term == .exited);
            try testing.expectEqual(101, got.end.term.exited);
            for ([_]S{ "deadlock", "sleeper", "join", "park" }) |word| {
                try testing.expect(std.mem.find(u8, got.stderr, word) != null);
            }
        } else {
            try testing.expectEqual(
                101,
                try confined.run(
                    t.a,
                    io,
                    .{ .package = made.dir, .test_of = made.started, .told = folder, .quiet = true },
                    file,
                    args,
                ),
            );
        }
    }

    /// The tests that would run are `names`, in any order.
    fn runs(t: *Trial, made: Made, wants: []const S) !void {
        const p = try t.selection(made);
        var ran: ArrayList(S) = .empty;
        for (p.record.tests, p.leave) |x, leave| if (!leave) try ran.append(t.a, x.path);
        var wanted: ArrayList(S) = .empty;
        for (wants) |list| {
            var each = std.mem.tokenizeScalar(u8, list, ' ');
            while (each.next()) |name| try wanted.append(t.a, name);
        }
        const by = struct {
            fn less(_: void, x: S, y: S) bool {
                return std.mem.lessThan(u8, x, y);
            }
        }.less;
        std.mem.sort(S, ran.items, {}, by);
        std.mem.sort(S, wanted.items, {}, by);
        errdefer for (p.record.tests) |x| if (x.outside) |why| debug.print("{s}: {s}\n", .{ x.path, why });
        try testing.expectEqualStrings(try std.mem.join(t.a, " ", wanted.items), try std.mem.join(t.a, " ", ran.items));
    }
};

test "rust.contracts a program with an open condition starts, and stops where the condition is false" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    // The sample does not meet the only input that breaks it.
    const text =
        \\#![feature(register_tool)] #![register_tool(blaze)]
        \\#[blaze::ensures(|out| *out != 5)] pub fn f(x: u64) -> u64 { if x ^ 0x5555_0000 == 0x1234_5678 { return 5; } x | 1 << 63 }
        \\#[test] fn holds() { assert_eq!(f(1), 1 | 1 << 63); }
        \\#[test] fn fails() { f(FAILS); }
    ;
    for ([_]struct { S, u8 }{ .{ "2", 0 }, .{ "0x4761_5678", 101 } }) |case| {
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}", .{out.written()});
        const made = try trial.build(try std.mem.replaceOwned(u8, a, text, "FAILS", case[0]), &out.writer);
        try t.expect(std.mem.indexOf(u8, out.written(), "so the program checks it at every exit") != null);
        try t.expectEqual(case[1], try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
    }
    // A condition with a counterexample starts nothing.
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "#![feature(register_tool)] #![register_tool(blaze)] #[blaze::ensures(|out| *out > 0)] pub fn f(x: u64) -> u64 { x } #[test] fn holds() { f(1); }",
    });
    const made = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(1, made.status);
    try t.expect(std.mem.indexOf(u8, out.written(), "postcondition fails for f(0)") != null);
}

test "rust.check tests run again only when something they can reach changed, and no failure hides" {
    // Known when this is compiled, so that nothing below is compiled for such a system.
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const fields = if (builtin.os.tag == .macos) "x_inode x_modified" else "x_modified";
    const always = "deadlock ignored x_command x_detached x_fd x_from x_pthread x_write_one x_write_two" ++
        (if (builtin.os.tag == .macos) "" else " x_inode");
    const dir = trial.tmp.dir;
    try dir.writeFile(t.io, .{ .sub_path = "app/stamp", .data = "same" });
    try dir.createDirPath(t.io, "app/entries");
    try dir.writeFile(t.io, .{ .sub_path = "app/entries/z", .data = "" });
    try dir.writeFile(t.io, .{ .sub_path = "app/input", .data = "one" });
    // One build for all edits that do not touch the same tests. `runs` and `fails` are besides those that always run.
    const Step = struct { edits: []const [2]S, runs: S, fails: S = "" };
    for ([_]Step{
        .{
            .edits = &.{},
            .runs = "g_one g_two t_add t_caller t_canonical t_dir t_file t_missing t_temp t_clock t_const t_count t_dyn t_env_set t_env_view t_fnptr t_format t_generic t_map t_names t_once t_panics t_result t_table t_tls t_word " ++
                "t_barrier t_channel t_condvar t_counter t_deadlines t_join t_order t_timeout t_notify_timeout t_park_token t_spin t_downgrade t_print_one t_print_two t_print_three",
        },
        .{ .edits = &.{
            .{ "a + b", "a - b" },
            .{ "\"word\" }", "\"ward\" }" },
            .{ "[1, 2, 3, 4]", "[1, 2, 3, 5]" },
            .{ "\"cd\"", "\"ce\"" },
            .{ "self.0 * self.0", "self.0 + self.0" },
            .{ ".max()", ".min()" },
            .{ "K: i32 = 7", "K: i32 = 8" },
            .{ "x > 2", "x > 3" },
            .{ "Cell::new(5)", "Cell::new(6)" },
            .{ "u32 { 1 }", "u32 { 2 }" },
        }, .runs = "g_one g_two t_add t_const t_dyn t_fnptr t_generic t_names t_panics t_table t_tls t_word", .fails = "t_add t_const t_dyn t_fnptr t_generic t_names t_panics t_table t_tls t_word" },
        .{
            .edits = &.{ .{ "a + b", "b + a" }, .{ "too big: {x}", "too large: {x}" } },
            .runs = "t_add t_fnptr t_panics",
            .fails = "t_panics",
        },
        .{ .edits = &.{}, .runs = "" },
        // Every line below it moves, which only the test that asks for its line can tell.
        .{ .edits = &.{.{ "pub const K", "// a comment\npub const K" }}, .runs = "t_caller" },
        .{
            .edits = &.{
                .{ "pub const K", "pub fn nobody() {}\n\npub const K" },
                .{ "expected = \"too", "expected = \"oo" },
            },
            .runs = "t_caller t_panics",
        },
    }, 0..) |step, number| {
        var text: S = @embedFile("passed.rs");
        for (step.edits) |e| {
            const at = std.mem.find(u8, text, e[0]) orelse return error.NoSuchText;
            text = try std.mem.concat(a, u8, &.{ text[0..at], e[1], text[at + e[0].len ..] });
        }
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("step {d}: {s}", .{ number, out.written() });
        const made = try trial.build(text, &out.writer);
        try trial.runs(made, &.{ always, step.runs, if (number == 0) fields else "" });
        const status: u8 = if (step.fails.len == 0) 0 else 101;
        try t.expectEqual(status, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
        // One that failed runs until it passes, and one that passed does not.
        try trial.runs(made, &.{ always, step.fails });
        const first = try dir.readFileAlloc(t.io, "app/one", a, .limited(4096));
        const winner = try trial.outcomes(made, "winner-", 1);
        // All of them say the same.
        try t.expectEqual(status, try runMade(a, t.io, made, .{ .rerun = true, .quiet = true }, &.{}, &out.writer));
        try trial.runs(made, &.{ always, step.fails });
        try t.expectEqualStrings(winner, try trial.outcomes(made, "winner-", 1));
        if (number != 0) continue;
        {
            const stamp = try dir.openFile(t.io, "app/stamp", .{ .mode = .read_write });
            defer stamp.close(t.io);
            try stamp.setTimestamps(t.io, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = 1_000_000_000 } } });
            try trial.runs(made, &.{ always, "x_modified" });
            try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
            try trial.runs(made, &.{always});
        }
        try trial.printing(made);
        try trial.deadlock(made);
        try t.expectEqualStrings(first, try dir.readFileAlloc(t.io, "app/one", a, .limited(4096)));
        const second = try dir.readFileAlloc(t.io, "app/two", a, .limited(4096));
        try t.expect(!std.mem.eql(u8, first, second));
        for ([_]S{ first, second }) |temp| try t.expectError(error.FileNotFound, Io.Dir.cwd().access(t.io, temp, .{}));
        for ([_][3]S{
            .{ "app/input", "one", "" },
            .{ "app/input", "two", "t_file t_join" },
            .{ "app/missing", "", "t_missing" },
            .{ "app/entries/a", "", "t_dir" },
        }) |edit| {
            try dir.writeFile(t.io, .{ .sub_path = edit[0], .data = edit[1] });
            try trial.runs(made, &.{ always, edit[2] });
            try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
            try trial.runs(made, &.{always});
        }
        // The world of a test is the same when one thread runs several, and with a filter: `t_map` knows its numbers.
        for ([_][]const S{ &.{"t_map"}, &.{ "--test-threads=1", "t_map", "t_env" } }) |args| {
            try t.expectEqual(0, try runMade(a, t.io, made, .{ .rerun = true, .quiet = true }, args, &out.writer));
        }
        // One that fails at times: nothing changed, it passed, and now it does not. Those that the log lacks did not
        // end.
        const file = made.programs[0];
        try trial.tmp.dir.createDirPath(t.io, "told");
        try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "told/log", .data = "ok t_word\nfailed t_add\n" });
        const again = (try passed.plan(
            a,
            t.io,
            file,
            &.{ "t_add", "t_word", "t_dyn" },
            &try testEnvironment(a, t.io, made, try unitOf(a, made, file, true)),
            true,
            made.dir,
            .build,
        )).?;
        try passed.learn(a, t.io, file, &again, try trial.tmp.dir.realPathFileAlloc(t.io, "told", a));
        // Even "ok" is incomplete without its record of inputs.
        try trial.runs(made, &.{ always, "t_add t_dyn t_word" });
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
    }
}

test "rust.check tests run again when a private file exposes native identity but share real modification times" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const dir = trial.tmp.dir;
    try dir.createDirPath(t.io, "app/tests");
    try dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name='mprobe'
        \\version='1.0.0'
        \\edition='2024'
        \\[[bin]]
        \\name='mprobe'
        \\path='src/main.rs'
        \\test=false
    });
    try dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = @embedFile("mtime_main.rs") });
    try dir.writeFile(t.io, .{ .sub_path = "app/tests/mtime.rs", .data = @embedFile("mtime_tests.rs") });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const made = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, made.status);
    try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true, .why = true }, &.{}, &out.writer));
    try trial.runs(made, &.{"private_identity"});
    const first = try trial.outcomes(made, "mtime-ns-", 1);
    for (0..30) |_| {
        try t.expectEqual(
            0,
            try runMade(a, t.io, made, .{ .rerun = true, .quiet = true }, &.{"logical_mtime"}, &out.writer),
        );
        try t.expectEqualStrings(first, try trial.outcomes(made, "mtime-ns-", 1));
    }
}

test "rust.check tests run again when a package program or its input changes" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const dir = trial.tmp.dir;
    try dir.createDirPath(t.io, "app/tests");
    try dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name='app'
        \\version='1.0.0'
        \\edition='2024'
        \\[[bin]]
        \\name='app'
        \\path='src/main.rs'
        \\test=false
    });
    try dir.writeFile(t.io, .{ .sub_path = "app/input", .data = "one" });
    const binary_text =
        \\use std::{env, fs, thread, sync::Mutex, time::{SystemTime, UNIX_EPOCH}};
        \\#[cfg(target_os = "macos")]
        \\fn contents() -> String {
        \\    use std::os::fd::AsRawFd;
        \\    unsafe extern "C" {
        \\        fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
        \\        fn munmap(addr: *mut u8, len: usize) -> i32;
        \\        fn sysconf(query: i32) -> i64;
        \\    }
        \\    let f = fs::File::open("input").unwrap();
        \\    // Both fixture versions have three bytes. Copy before unmapping.
        \\    unsafe {
        \\        assert!(sysconf(29) > 0);
        \\        let p = mmap(std::ptr::null_mut(), 3, 1, 2, f.as_raw_fd(), 0);
        \\        assert_ne!(p as isize, -1);
        \\        let bytes = std::slice::from_raw_parts(p, 3).to_vec();
        \\        assert_eq!(munmap(p, 3), 0);
        \\        String::from_utf8(bytes).unwrap()
        \\    }
        \\}
        \\#[cfg(not(target_os = "macos"))]
        \\fn contents() -> String { fs::read_to_string("input").unwrap() }
        \\fn main() {
        \\    use std::{io::{self, IsTerminal}, os::fd::{AsFd, FromRawFd, IntoRawFd}};
        \\    assert!(!io::stderr().is_terminal());
        \\    let input = fs::File::from(io::stdin().as_fd().try_clone_to_owned().unwrap());
        \\    assert!(!input.metadata().unwrap().is_file());
        \\    let output = unsafe { fs::File::from_raw_fd(1) };
        \\    assert!(!output.metadata().unwrap().is_file());
        \\    let _ = output.into_raw_fd();
        \\    let vars: Vec<_> = env::vars().collect();
        \\    assert_eq!(vars.len(), 1);
        \\    let temp = std::path::PathBuf::from(env::var("ROOM").unwrap());
        \\    let data = fs::read(temp.join("from-test")).unwrap();
        \\    fs::write(temp.join("from-child"), data).unwrap();
        \\    let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        \\    assert_eq!(now.as_secs(), 1_767_225_607);
        \\    let map: std::collections::HashMap<i32, i32> = (0..16).map(|i| (i, i)).collect();
        \\    let order = Mutex::new(String::new());
        \\    thread::scope(|s| {
        \\        for c in ['a', 'b'] {
        \\            let order = &order;
        \\            s.spawn(move || for _ in 0..6 {
        \\                order.lock().unwrap().push(c);
        \\                thread::yield_now();
        \\            });
        \\        }
        \\    });
        \\    print!("{}-{}-{:?}-{}-{}-{}", version(), vars[0].0, map.keys().collect::<Vec<_>>(),
        \\        now.as_nanos(), order.into_inner().unwrap(), contents());
        \\}
    ;
    const tests =
        \\use std::{fs, process::Command};
        \\#[test] fn child() {
        \\    std::thread::sleep(std::time::Duration::from_secs(7));
        \\    let room = std::env::temp_dir();
        \\    fs::write(room.join("from-test"), "hello").unwrap();
        \\    let out = Command::new(env!("CARGO_BIN_EXE_app")).env_clear().env("ROOM", &room).output().unwrap();
        \\    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        \\    assert_eq!(fs::read_to_string(room.join("from-child")).unwrap(), "hello");
        \\    let text = String::from_utf8(out.stdout).unwrap();
        \\    assert!(!fs::exists(format!("answer-{text}")).unwrap());
        \\}
        \\#[test] fn shell() { let _ = Command::new("/bin/sh").arg("-c").arg("exit 0").status(); }
        \\#[test] fn local() { assert!(value() > 0); }
    ;
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    for (0..3) |step| {
        try dir.writeFile(t.io, .{
            .sub_path = "app/src/main.rs",
            .data = try std.mem.concat(
                a,
                u8,
                &.{ binary_text, if (step == 0) "fn version()->u8{1}" else "fn version()->u8{2}" },
            ),
        });
        try dir.writeFile(t.io, .{
            .sub_path = "app/tests/start.rs",
            .data = try std.mem.concat(a, u8, &.{ tests, if (step < 2) "fn value()->u8{1}" else "fn value()->u8{2}" }),
        });
        const made = try make(
            a,
            t.io,
            trial.dir,
            &trial.lib,
            .{ .dir = trial.dir, .tests = true, .target = trial.host },
            trial.lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, made.status);
        try t.expectEqual(1, made.programs.len);
        try trial.runs(made, &.{switch (step) {
            0 => "child local shell",
            1 => "child shell",
            else => "local shell",
        }});
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true, .why = true }, &.{}, &out.writer));
        try trial.runs(made, &.{"shell"});
        if (step != 0) continue;
        try t.expect(std.mem.find(u8, out.written(), "/bin/sh") != null);
        const answer = try trial.outcomes(made, "answer-", 1);
        try t.expect(std.mem.endsWith(u8, answer, "-one"));
        for (1..20) |_| {
            try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true, .rerun = true }, &.{}, &out.writer));
            try t.expectEqualStrings(answer, try trial.outcomes(made, "answer-", 1));
        }
        try dir.writeFile(t.io, .{ .sub_path = "app/other", .data = "two" });
        try trial.runs(made, &.{"shell"});
        try dir.writeFile(t.io, .{ .sub_path = "app/input", .data = "two" });
        try trial.runs(made, &.{"child shell"});
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
        try t.expect(std.mem.endsWith(u8, try trial.outcomes(made, "answer-", 1), "-two"));
        try trial.runs(made, &.{"shell"});
    }
    // A discarded descriptor and a number observed by user code differ.
    try dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\use std::os::fd::AsRawFd;
        \\fn main() {
        \\    let f = std::fs::File::open("input").unwrap();
        \\    println!("{} {:?}", f.as_raw_fd(), f.metadata().unwrap().accessed());
        \\}
    });
    const unknown = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, unknown.status);
    var reasons = Io.Writer.Allocating.init(a);
    try passed.explainProgram(a, t.io, unknown.started[0], &reasons.writer);
    for ([_]S{ "raw file descriptor", "file time" }) |why| {
        try t.expect(std.mem.find(u8, reasons.written(), why) != null);
    }

    // Each side writes more than a pipe holds before reading anything.
    try dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data =
        \\use std::io::{self, Read, Write};
        \\fn main() {
        \\    io::stdout().write_all(&vec![1; 500000]).unwrap();
        \\    io::stderr().write_all(&vec![2; 500000]).unwrap();
        \\    let mut buf = Vec::new();
        \\    io::stdin().read_to_end(&mut buf).unwrap();
        \\    io::stdout().write_all(&buf).unwrap();
        \\}
    });
    try dir.writeFile(t.io, .{ .sub_path = "app/tests/start.rs", .data =
        \\use std::{io::Write, process::{Child, Command, Stdio}, sync::Mutex, thread, time::Duration};
        \\fn start() -> Child {
        \\    Command::new(env!("CARGO_BIN_EXE_app")).stdin(Stdio::piped())
        \\        .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
        \\}
        \\fn feed(byte: u8, delay: Duration) {
        \\    let mut child = start();
        \\    let mut input = child.stdin.take().unwrap();
        \\    let writer = thread::spawn(move || {
        \\        if !delay.is_zero() { thread::sleep(delay); }
        \\        input.write_all(&vec![byte; 1 << 20]).unwrap();
        \\    });
        \\    let out = child.wait_with_output().unwrap();
        \\    writer.join().unwrap();
        \\    assert!(out.status.success());
        \\    assert_eq!(out.stdout.len(), 500000 + (1 << 20));
        \\    assert_eq!(out.stderr.len(), 500000);
        \\    assert!(out.stdout[500000..].iter().all(|b| *b == byte));
        \\}
        \\#[test] fn full() { feed(3, Duration::ZERO); }
        \\#[test] fn two_feeders() {
        \\    let first = thread::spawn(|| feed(3, Duration::ZERO));
        \\    feed(4, Duration::ZERO);
        \\    first.join().unwrap();
        \\}
        \\#[test] fn sleeping_writer() { feed(5, Duration::from_millis(1)); }
        \\#[test] fn race_two_children() {
        \\    let (tx, rx) = std::sync::mpsc::channel();
        \\    for i in 0..3 {
        \\        let tx = tx.clone();
        \\        thread::spawn(move || {
        \\            assert!(start().wait_with_output().unwrap().status.success());
        \\            tx.send(i).unwrap();
        \\        });
        \\    }
        \\    drop(tx);
        \\    let order = rx.iter().collect::<Vec<_>>();
        \\    assert_eq!(order, [0, 1, 2]);
        \\    assert!(!std::fs::exists(format!("delivery-{order:?}")).unwrap());
        \\}
        \\#[test] fn race_child_and_thread() {
        \\    let count = Mutex::new(0);
        \\    thread::scope(|s| {
        \\        s.spawn(|| for _ in 0..2000 {
        \\            *count.lock().unwrap() += 1;
        \\            thread::yield_now();
        \\        });
        \\        assert!(start().wait_with_output().unwrap().status.success());
        \\        assert_eq!(*count.lock().unwrap(), 2000);
        \\    });
        \\}
        \\#[test] fn killed() {
        \\    let mut child = start();
        \\    child.kill().unwrap();
        \\    assert!(!child.wait().unwrap().success());
        \\}
    });
    const pipes = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, pipes.status);
    for ((try trial.selection(pipes)).record.tests) |row| try t.expect(row.fixed);
    try t.expectEqual(0, try runMade(a, t.io, pipes, .{ .quiet = true }, &.{}, &out.writer));
    try trial.runs(pipes, &.{"killed sleeping_writer"});
    try t.expect(std.mem.find(u8, out.written(), "sleeping_writer will run every time") != null);
    const order = try trial.outcomes(pipes, "delivery-", 1);
    for (0..5) |_| {
        try t.expectEqual(0, try runMade(a, t.io, pipes, .{ .quiet = true, .rerun = true }, &.{}, &out.writer));
        try t.expectEqualStrings(order, try trial.outcomes(pipes, "delivery-", 1));
    }
}

test "rust.check tests run again according to trusted footprints in their own crate" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const made = try trial.build(
        \\#[blaze::footprint(clock, trusted = "may sample a timer")] fn ticks() {}
        \\#[blaze::footprint(environment, trusted = "may read a setting")] fn config() {}
        \\#[blaze::footprint(files, trusted = "may open a path")] fn load() {}
        \\#[blaze::footprint(random, trusted = "may draw entropy")] fn draw() {}
        \\#[blaze::footprint(thread, trusted = "may read the native id")] fn worker() {}
        \\#[blaze::footprint(process, trusted = "may launch a child")] fn launch() {}
        \\#[blaze::footprint(file_time, trusted = "timestamp")] fn timestamp() {}
        \\#[blaze::footprint(inode, trusted = "file identity")] fn number() {}
        \\#[blaze::footprint(descriptor, trusted = "raw handle")] fn handle() {}
        \\#[blaze::footprint(other_metadata, trusted = "device identifier")] fn device() {}
        \\#[test] fn mtime() { timestamp(); }
        \\#[test] fn inode() { number(); }
        \\#[test] fn descriptor() { handle(); }
        \\#[test] fn metadata() { device(); }
        \\#[test] fn time() { ticks(); }
        \\#[test] fn env() { config(); }
        \\#[test] fn disk() { load(); }
        \\#[test] fn entropy() { draw(); }
        \\#[test] fn identity() { worker(); }
        \\#[test] fn child() { launch(); }
        \\unsafe extern "C" { fn sysconf(x: i32) -> i64; }
        \\fn query() { unsafe { sysconf(4); } }
        \\#[test] fn undeclared() { query(); }
        \\#[blaze::footprint(instruction, trusted = "no machine helpers here")]
        \\fn wrapper() { query(); }
        \\#[test] fn system_call() { wrapper(); }
        \\use std::sync::atomic::{AtomicU32, Ordering};
        \\#[blaze::footprint(settled, trusted = "initialized before any test")]
        \\static READY: AtomicU32 = AtomicU32::new(1);
        \\#[blaze::footprint(sentinel, trusted = "distinguished address")]
        \\static EMPTY: AtomicU32 = AtomicU32::new(0);
        \\#[blaze::footprint(compares, trusted = "checks identity only")]
        \\fn same(p: &AtomicU32) -> bool { std::ptr::eq(p, &EMPTY) }
        \\#[test] fn separate() { assert!(!same(&READY)); }
        \\#[test] fn shared() { query(); EMPTY.store(READY.load(Ordering::Relaxed), Ordering::Relaxed); }
        \\#[test] fn linked() { let _ = EMPTY.load(Ordering::Relaxed); }
        \\#[blaze::footprint(hidden, trusted = "the result is discarded")]
        \\fn discard(_: ()) { query(); }
        \\#[test] fn silent() { discard(()); }
        \\#[test] fn argument() { discard(query()); }
        \\#[blaze::footprint(world_clock, trusted = "virtual clock")] fn tick() { ticks(); }
        \\#[blaze::footprint(world_environment, trusted = "local copy")] fn setting() { config(); }
        \\#[blaze::footprint(world_files, trusted = "recorded answers")] fn replay() { load(); }
        \\#[blaze::footprint(world_random, trusted = "seeded by test")] fn seeded() { draw(); }
        \\#[blaze::footprint(scheduled, trusted = "virtual workers")]
        \\mod tasks {
        \\    pub struct Task;
        \\    impl Task { pub fn run() { super::worker(); } }
        \\    #[blaze::footprint(ordinary, trusted = "outside the scheduler")]
        \\    pub fn escape() { super::query(); }
        \\}
        \\#[test] fn override_default() { tasks::escape(); }
        \\#[test] fn both() { tick(); ticks(); }
        \\#[test] fn repeatable() { tick(); setting(); replay(); seeded(); tasks::Task::run(); }
        \\#[blaze::footprint(sets, trusted = "may change a setting")] fn change() {}
        \\#[blaze::footprint(traces, trusted = "depends on backtrace settings")] fn trace() {}
        \\#[test] fn writer() { launch(); change(); }
        \\#[test] fn reader() { trace(); }
    , &out.writer);
    try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
    try trial.runs(
        made,
        &.{"time env disk entropy identity child undeclared argument writer reader override_default both mtime inode descriptor metadata system_call shared linked"},
    );
    const clock =
        \\#[blaze::footprint(world_clock, trusted = "virtual clock")] fn tick() -> i32 { helper() }
        \\#[test] fn repeatable() { assert_eq!(tick(), 1); }
        \\#[blaze::footprint(location, trusted = "reads the caller position")]
        \\#[track_caller] fn position() -> &'static std::panic::Location<'static> { std::panic::Location::caller() }
        \\#[test] fn moved() { let _ = position(); }
    ;
    const first = try trial.build("fn helper() -> i32 { 1 }\n" ++ clock, &out.writer);
    try t.expectEqual(0, try runMade(a, t.io, first, .{ .quiet = true }, &.{}, &out.writer));
    try trial.runs(first, &.{});
    const changed = try trial.build("fn helper() -> i32 { 2 }\n\n" ++ clock, &out.writer);
    try trial.runs(changed, &.{"repeatable moved"});
    const hooks = try trial.build(
        \\#[blaze::footprint(hooks, trusted = "may replace the panic handler")] fn install() {}
        \\#[test] fn setter() { install(); }
        \\#[test] fn other() {}
    , &out.writer);
    try t.expectEqual(0, try runMade(a, t.io, hooks, .{ .quiet = true }, &.{}, &out.writer));
    try trial.runs(hooks, &.{"setter other"});
    // What is to run is read, and the others say that nobody read them. A second question can read all of them.
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\#[blaze::footprint(hooks, trusted = "may replace the panic handler")] fn install() { let _ = 1; }
        \\#[test] fn setter() { install(); }
        \\#[test] fn other() { install as fn(); }
        \\#[test] fn third() {}
    });
    for ([_][]const S{ &.{"third"}, &.{ "--exact", "other" }, &.{} }, [_]?usize{ 2, null, 0 }) |words, unread| {
        const select = try passed.Filter.of(a, words);
        const some = try make(
            a,
            t.io,
            trial.dir,
            &trial.lib,
            .{ .dir = trial.dir, .tests = true, .select = select, .target = trial.host },
            trial.lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, some.status);
        const p = (try passed.plan(
            a,
            t.io,
            some.programs[0],
            words,
            &try testEnvironment(a, t.io, some, try unitOf(a, some, some.programs[0], true)),
            false,
            some.dir,
            .build,
        )).?;
        var n: usize = 0;
        for (p.record.tests) |x| n += @intFromBool(x.unread);
        if (unread) |wanted| try t.expectEqual(wanted, n);
        try t.expect(try passed.ready(a, t.io, some.programs, select));
        try t.expectEqual(n == 0, try passed.ready(a, t.io, some.programs, null));
        if (unread == 2) {
            for (p.record.tests) |x| try t.expectEqual(std.mem.eql(u8, x.path, "third"), x.fixed and x.outside == null);
        }
        try t.expectEqual(0, try runMade(a, t.io, some, .{ .quiet = true }, words, &out.writer));
    }
}

test "rust.check tests run again after a bare atomic spin loses the fixed world" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const made = try trial.build(
        \\use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
        \\#[test] fn spin() {
        \\    let n = AtomicU32::new(0);
        \\    let meet = || {
        \\        n.fetch_add(1, SeqCst);
        \\        while n.load(SeqCst) < 2 {}
        \\    };
        \\    std::thread::scope(|s| { s.spawn(meet); meet(); });
        \\}
    , &out.writer);
    const env = try testEnvironment(a, t.io, made, try unitOf(a, made, made.programs[0], true));
    for ([_]bool{ true, false }) |fixed| {
        const p = (try passed.plan(a, t.io, made.programs[0], &.{}, &env, false, made.dir, .build)) orelse
            return error.SkipZigTest;
        try t.expectEqual(fixed, p.record.tests[0].fixed);
        try t.expectEqual(fixed, p.record.tests[0].outside == null);
        try t.expectEqual(1, p.rest);
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
    }
    try trial.runs(made, &.{"spin"});
}

test "rust.check footprint short-circuit skips native codegen and linking without hiding stale edits" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});

    const initial = try trial.build(
        \\fn untouched() -> i32 { 1 }
        \\fn edited() -> i32 { 1 }
        \\#[test] fn keep_me() { assert_eq!(untouched(), 1); }
        \\#[test] fn affected() { assert_eq!(edited(), 1); }
    , &out.writer);
    _ = try trial.selection(initial);
    try t.expectEqual(0, try runMade(a, t.io, initial, .{ .quiet = true }, &.{}, &out.writer));
    const before_stat = try Io.Dir.cwd().statFile(t.io, initial.programs[0], .{});

    // Change only `edited()` so `affected` fails (101) under the new code while the stale binary would still pass (0).
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\fn untouched() -> i32 { 1 }
        \\fn edited() -> i32 { 2 }
        \\#[test] fn keep_me() { assert_eq!(untouched(), 1); }
        \\#[test] fn affected() { assert_eq!(edited(), 1); }
    });
    const skipped = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{
            .dir = trial.dir,
            .tests = true,
            .select = try passed.Filter.of(a, &.{"keep_me"}),
            .skip_passed = true,
            .target = trial.host,
        },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, skipped.status);
    try t.expectEqual(1, skipped.kept.len);
    try t.expectEqual(1, skipped.kept[0]);
    try t.expectEqual(0, skipped.times.native);
    try t.expectEqual(0, skipped.times.write);
    const after_skip_stat = try Io.Dir.cwd().statFile(t.io, skipped.programs[0], .{});
    try t.expectEqual(before_stat.inode, after_skip_stat.inode);
    try t.expectEqual(before_stat.mtime.nanoseconds, after_skip_stat.mtime.nanoseconds);

    var skip_out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{skip_out.written()});
    try t.expectEqual(
        0,
        try runMade(a, t.io, skipped, .{ .quiet = true, .why = true }, &.{"keep_me"}, &skip_out.writer),
    );
    try t.expect(std.mem.find(u8, skip_out.written(), "1 test not run in app-tests: passed before") != null);
    try t.expect(std.mem.find(u8, skip_out.written(), "running ") == null);

    // Without editing again, selecting `affected` must build the new binary and fail (101) on `edited() == 2`.
    const rebuilt = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{
            .dir = trial.dir,
            .tests = true,
            .select = try passed.Filter.of(a, &.{"affected"}),
            .skip_passed = true,
            .target = trial.host,
        },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, rebuilt.status);
    try t.expectEqual(0, rebuilt.kept[0]);
    try t.expect(rebuilt.times.native != 0);
    var run_out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{run_out.written()});
    try t.expectEqual(101, try runMade(a, t.io, rebuilt, .{ .quiet = true }, &.{"affected"}, &run_out.writer));
    try t.expect(std.mem.find(u8, run_out.written(), "running ") != null);

    // A filter matching zero tests must not short-circuit or falsely claim tests were kept.
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\fn untouched() -> i32 { 1 }
        \\fn edited() -> i32 { 3 }
        \\#[test] fn keep_me() { assert_eq!(untouched(), 1); }
        \\#[test] fn affected() { assert_eq!(edited(), 3); }
    });
    const unmatched = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{
            .dir = trial.dir,
            .tests = true,
            .select = try passed.Filter.of(a, &.{"nonexistent"}),
            .skip_passed = true,
            .target = trial.host,
        },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, unmatched.status);
    try t.expectEqual(0, unmatched.kept[0]);
    try t.expectEqual(0, try runMade(a, t.io, unmatched, .{ .quiet = true }, &.{"nonexistent"}, &out.writer));
}

test "rust.check footprint parallel team matches single thread bit-for-bit" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const source =
        \\use std::sync::atomic::{AtomicU32, Ordering};
        \\#[blaze::footprint(clock, trusted = "samples a timer")] fn ticks() {}
        \\#[blaze::footprint(world_clock, trusted = "virtual clock")] fn virtual_tick() -> u32 { fanout_a() }
        \\#[blaze::footprint(location, trusted = "reads caller location")]
        \\#[track_caller] fn where_at() -> &'static std::panic::Location<'static> { std::panic::Location::caller() }
        \\#[blaze::footprint(hidden, trusted = "discarded")] fn discard(_: ()) { ticks(); }
        \\#[blaze::footprint(settled, trusted = "initialized before tests")] static READY: AtomicU32 = AtomicU32::new(1);
        \\#[blaze::footprint(sentinel, trusted = "distinguished address")] static EMPTY: AtomicU32 = AtomicU32::new(0);
        \\#[blaze::footprint(compares, trusted = "checks identity only")] fn is_empty(p: &AtomicU32) -> bool { std::ptr::eq(p, &EMPTY) }
        \\#[blaze::footprint(sets, trusted = "modifies env")] fn change_env() {}
        \\#[blaze::footprint(traces, trusted = "reads backtrace")] fn trace_here() {}
        \\static SHARED: AtomicU32 = AtomicU32::new(0);
        \\#[inline(never)] fn leaf(x: u32) -> u32 { x.wrapping_mul(31).wrapping_add(17) }
        \\macro_rules! make_leaves {
        \\    ($($name:ident => $n:expr),* $(,)?) => {
        \\        $(#[inline(never)] fn $name(x: u32) -> u32 { leaf(x ^ $n) })*
        \\        #[inline(never)] fn fanout_a() -> u32 { 0 $(+ $name($n))* }
        \\    };
        \\}
        \\make_leaves!(
        \\    f00 => 0, f01 => 1, f02 => 2, f03 => 3, f04 => 4, f05 => 5, f06 => 6, f07 => 7,
        \\    f08 => 8, f09 => 9, f10 => 10, f11 => 11, f12 => 12, f13 => 13, f14 => 14, f15 => 15,
        \\    f16 => 16, f17 => 17, f18 => 18, f19 => 19, f20 => 20, f21 => 21, f22 => 22, f23 => 23,
        \\    f24 => 24, f25 => 25, f26 => 26, f27 => 27, f28 => 28, f29 => 29, f30 => 30, f31 => 31
        \\);
        \\#[test] fn pure_wide() { assert!(fanout_a() > 0); discard(()); assert!(!is_empty(&READY)); }
        \\#[test] fn world_wide() { assert!(virtual_tick() > 0); }
        \\#[test] fn loc_a() { let _ = where_at(); assert!(fanout_a() > 0); }
        \\#[test] fn loc_b() { let _ = where_at(); }
        \\#[test] fn group_one() { SHARED.fetch_add(1, Ordering::Relaxed); assert!(fanout_a() > 0); }
        \\#[test] fn group_two() { let _ = SHARED.load(Ordering::Relaxed); }
        \\#[test] fn impure_clock() { ticks(); }
        \\#[test] fn env_writer() { ticks(); change_env(); }
        \\#[test] fn env_reader() { trace_here(); }
        \\#[test] #[ignore] fn skipped_test() { assert!(fanout_a() > 0); }
    ;
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = source });
    const loaded = try load(a, t.io, &trial.lib, trial.dir, trial.host, trial.lease.pool, &out.writer, .{
        .tests = true,
        .from = .fresh,
        .depth = .graph,
    });
    defer if (loaded.program) |p| p.close();
    const root_crate = loaded.package.plan.built[loaded.package.roots[0]].?;
    var product: mono.Product = .{ .target = trial.host.convention() };
    try mono.fromDatabase(a, loaded.db, root_crate, trial.lease.pool, &product, null);
    var queries = loaded.db.worker(loaded.db.a, 0);
    const multi = try pool.WorkPool.init(t.allocator, t.io, 4);
    defer multi.deinit();

    const partial = try a.alloc(bool, root_crate.tests.len);
    for (partial, 0..) |*selected, i| selected.* = (i % 2) == 0;
    const one_only = try a.alloc(bool, root_crate.tests.len);
    @memset(one_only, false);
    if (one_only.len != 0) one_only[0] = true;
    for ([_]?[]const bool{ null, partial, one_only }) |runs| {
        const single_tests = try mono.footprint.ofWithTeam(
            a,
            &queries,
            root_crate,
            &product.module,
            product.owners,
            product.spans,
            product.threads,
            product.begins,
            runs,
            .{},
        );
        const parallel_tests = try mono.footprint.ofWithTeam(
            a,
            &queries,
            root_crate,
            &product.module,
            product.owners,
            product.spans,
            product.threads,
            product.begins,
            runs,
            .{ .pool = multi },
        );
        try t.expectEqual(single_tests.len, parallel_tests.len);
        for (single_tests, parallel_tests) |s, p| {
            try t.expectEqualStrings(s.path, p.path);
            try t.expectEqual(s.key, p.key);
            try t.expectEqual(s.fixed, p.fixed);
            try t.expectEqual(s.group, p.group);
            try t.expectEqual(s.streams, p.streams);
            try t.expectEqual(s.unread, p.unread);
            if (s.outside) |so| {
                try t.expectEqualStrings(so, p.outside orelse return error.TestUnexpectedResult);
            } else {
                try t.expect(p.outside == null);
            }
        }
    }
}

test "rust.check runTests short-circuit honors rerun and child executable invalidation" {
    if (comptime Target.host == null or builtin.os.tag == .windows) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    if ((std.Thread.getCpuCount() catch 1) == 1) return error.SkipZigTest;
    for ([_][:0]const u8{ "RUST_BACKTRACE", "RUST_LIB_BACKTRACE", "RUST_TEST_THREADS" }) |name| {
        if (os_fast.envVar(name) != null) return error.SkipZigTest;
    }
    const named = os_fast.envVar("BLAZE_STD");
    if (named == null and builtin.os.tag != .linux) return error.SkipZigTest;
    defer @import("../rust/flow/drops/audit.zig").allow(.states);
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "app/tests");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name='app'
        \\version='1.0.0'
        \\edition='2024'
        \\[[bin]]
        \\name='app'
        \\path='src/main.rs'
        \\test=false
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { print!(\"v1\"); }\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/tests/it.rs", .data =
        \\use std::process::Command;
        \\#[test] fn uses_child() {
        \\    let out = Command::new(env!("CARGO_BIN_EXE_app")).output().unwrap();
        \\    assert_eq!(String::from_utf8(out.stdout).unwrap(), "v1");
        \\}
        \\#[test] fn pure_local() { assert_eq!(1 + 1, 2); }
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var driver: Persistent = try .init(t.io);
    defer driver.deinit();
    try driver.loadTestLibrary(dir);
    driver.enter();
    defer driver.exit();

    var first_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{first_out.written()});
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .quiet = true },
        &.{},
        &first_out.writer,
    ));

    // Edit both child binary and `uses_child`; `pure_local` still short-circuits.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { print!(\"v2\"); }\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/tests/it.rs", .data =
        \\use std::process::Command;
        \\#[test] fn uses_child() {
        \\    let out = Command::new(env!("CARGO_BIN_EXE_app")).output().unwrap();
        \\    assert_eq!(String::from_utf8(out.stdout).unwrap(), "v2");
        \\}
        \\#[test] fn pure_local() { assert_eq!(1 + 1, 2); }
    });
    var skip_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{skip_out.written()});
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .quiet = true, .why = true },
        &.{"pure_local"},
        &skip_out.writer,
    ));
    try t.expect(std.mem.find(u8, skip_out.written(), "1 test not run in it-test-tests: passed before") != null);
    try t.expect(std.mem.find(u8, skip_out.written(), "running ") == null);

    // Without editing again, `--rerun` must rebuild and execute `pure_local`.
    var rerun_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{rerun_out.written()});
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .rerun = true, .quiet = true },
        &.{"pure_local"},
        &rerun_out.writer,
    ));
    try t.expect(std.mem.find(u8, rerun_out.written(), "running ") != null);

    // Update `uses_child` pass cache at v2, then change only the child binary to v3: `uses_child` must rerun and fail.
    var v2_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{v2_out.written()});
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .quiet = true },
        &.{"uses_child"},
        &v2_out.writer,
    ));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() { print!(\"v3\"); }\n" });
    var v3_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{v3_out.written()});
    try t.expectEqual(101, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .quiet = true },
        &.{"uses_child"},
        &v3_out.writer,
    ));
    try t.expect(std.mem.find(u8, v3_out.written(), "running ") != null);
}

test "rust.reuse reuseSettled hands zero-edit compared to ProgramImage when selected tests are unread" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "pub fn f() -> i32 { 1 }" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app-tests", .data = "test-bin" });
    const bin = try fs.path.join(a, &.{ root, "app-tests" });

    var cache = try project.registry(a, t.io, null);
    const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
    const ready: project.Ready = try .of(a, &cache, null, o);
    var witness: files.Witness = .{ .a = a, .io = t.io };
    var opened = try ready.open(a, null, t.io, o, &witness);
    defer opened.release();
    var saved: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "tests-build");
    const made_crates = try opened.made(a);
    try saved.noteSources(a, made_crates);
    try saved.keep(a, .{}, &witness, made_crates, .{ .made = &.{bin} });

    // Record `first` as read and `second` as unread on `bin`.
    const cases = [_]names.Case{
        .{ .path = "first", .how = "false false __None __No", .ignored = false },
        .{ .path = "second", .how = "false false __None __No", .ignored = false },
    };
    const tests_meta = [_]@import("../rust/mono/footprint.zig").Test{
        .{ .path = "first", .key = @splat(1), .outside = null, .unread = false },
        .{ .path = "second", .key = @splat(2), .outside = null, .unread = true },
    };
    try passed.note(a, t.io, bin, &tests_meta, &cases);

    var out: Io.Writer.Allocating = .init(a);
    // Selecting the unread test must mark `built.unread` and return zero-edit `Compared` (not `null` or `Unchanged`).
    {
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "tests-build");
        const held = try record.holds(a, root, ready.reader(t.io), .{});
        try t.expect(held == .yes);
        var built: Built = .{ .what = "tests-build" };
        const compared = (try reuseSettled(a, t.io, &record, held, .{
            .from = .{ .built = &built },
            .depth = .graph,
            .tests = true,
            .select = .{ .words = &.{"second"}, .exact = false },
        }, ready.plan, root, null, &out.writer)).?;
        try t.expect(built.unread);
        try t.expectEqual(0, compared.edited.count());
        try t.expectEqual(record.known.count(), compared.files.count());
    }
    // Selecting only the already-read test must short-circuit with `error.Unchanged` and leave `built.unread == false`.
    {
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "tests-build");
        const held = try record.holds(a, root, ready.reader(t.io), .{});
        try t.expect(held == .yes);
        var built: Built = .{ .what = "tests-build" };
        try t.expectError(error.Unchanged, reuseSettled(a, t.io, &record, held, .{
            .from = .{ .built = &built },
            .depth = .graph,
            .tests = true,
            .select = .{ .words = &.{"first"}, .exact = false },
        }, ready.plan, root, null, &out.writer));
        try t.expect(!built.unread);
        try t.expectEqual(1, built.programs.made.len);
    }
}

test "rust.reuse reuseSettled hands frontend-only build records to ProgramImage without skipping outputs" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "pub fn f() -> i32 { 1 }" });
    const lib_rs = try fs.path.join(a, &.{ root, "src", "lib.rs" });

    var cache = try project.registry(a, t.io, null);
    const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
    const ready: project.Ready = try .of(a, &cache, null, o);
    var witness: files.Witness = .{ .a = a, .io = t.io };
    var opened = try ready.open(a, null, t.io, o, &witness);
    defer opened.release();
    var saved: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "linked-build");
    const made_crates = try opened.made(a);
    try saved.noteSources(a, made_crates);
    try saved.keepFrontend(a, .{}, &witness, made_crates);

    var out: Io.Writer.Allocating = .init(a);
    // Unchanged sources must NOT short-circuit with `error.Unchanged`, and must hand zero-edit `Compared` to `ProgramImage`.
    {
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "linked-build");
        const held = try record.holds(a, root, ready.reader(t.io), .{});
        try t.expect(held == .yes);
        try t.expect(!record.outputs_settled);
        var built: Built = .{ .what = "linked-build" };
        const compared = (try reuseSettled(a, t.io, &record, held, .{
            .from = .{ .built = &built },
            .depth = .graph,
        }, ready.plan, root, null, &out.writer)).?;
        try t.expectEqual(0, compared.edited.count());
        try t.expectEqual(record.known.count(), compared.files.count());
    }
    // Leading newline edit changes line numbers, so `holds` marks `src/lib.rs` edited for `ProgramImage` splicing.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = "\npub fn f() -> i32 { 1 }" });
    {
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "linked-build");
        const held = try record.holds(a, root, ready.reader(t.io), .{});
        var built: Built = .{ .what = "linked-build" };
        const compared = (try reuseSettled(a, t.io, &record, held, .{
            .from = .{ .built = &built },
            .depth = .graph,
        }, ready.plan, root, null, &out.writer)).?;
        try t.expectEqual(1, compared.edited.count());
        try t.expect(compared.edited.contains(lib_rs));
    }
}

test "rust.check a test program has empty folders of its own, and a refused write is explained" {
    var arena: Arena = .init(general);
    defer arena.deinit();
    const a = arena.allocator();
    const t = testing;
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const dir = trial.tmp.dir;
    for ([_]S{ "app/tests", "shared/made", "shared/not", ".git" }) |folder| try dir.createDirPath(t.io, folder);
    try dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['app']\nresolver='2'\n" });
    try dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name='app'
        \\version='1.0.0'
        \\edition='2024'
        \\[package.metadata.blaze]
        \\test-writes=['shared/made']
        \\[[bin]]
        \\name='app'
        \\path='src/main.rs'
        \\test=false
    });
    try dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() { for name in [\"HOME\", \"XDG_CACHE_HOME\"] { std::fs::read(std::path::Path::new(&std::env::var_os(name).unwrap()).join(\"a/b/left\")).unwrap(); } }\n",
    });
    // The first is in a world of its own. The program that the second one starts sees the folders too.
    try dir.writeFile(t.io, .{ .sub_path = "app/tests/folders.rs", .data =
        \\use std::{env, fs, path::Path, process::Command};
        \\const NAMES: [&str; 6] = ["TMPDIR", "HOME", "XDG_CACHE_HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_STATE_HOME"];
        \\fn used(dir: &Path) {
        \\    assert_eq!(fs::read_dir(dir).unwrap().count(), 0, "{}", dir.display());
        \\    fs::create_dir_all(dir.join("a/b")).unwrap();
        \\    fs::write(dir.join("a/b/left"), "x").unwrap();
        \\}
        \\fn all() {
        \\    for name in NAMES { used(Path::new(&env::var_os(name).expect(name))); }
        \\}
        \\#[test] fn folders_fixed() { all(); }
        \\#[test] fn folders_free() {
        \\    all();
        \\    assert!(Command::new(env!("CARGO_BIN_EXE_app")).status().unwrap().success());
        \\}
        \\#[test] fn folders_package() {
        \\    let dir = env::var("CARGO_MANIFEST_DIR").unwrap();
        \\    assert_eq!((dir.as_str(), env::var("CARGO_PKG_VERSION").as_deref()), (env!("CARGO_MANIFEST_DIR"), Ok("1.0.0")));
        \\    assert_eq!(fs::canonicalize(dir).unwrap(), env::current_dir().unwrap());
        \\}
        \\#[test] fn folders_target() { used(Path::new(env!("CARGO_TARGET_TMPDIR"))); }
        \\#[test] fn folders_declared() { fs::write("../shared/made/x", "x").unwrap(); fs::write("made", "x").unwrap(); }
        \\#[test] fn refused_shared() { fs::write("../shared/not/x", "x").unwrap(); }
        \\#[test] fn refused_dir() { fs::create_dir("../shared/not/dir").unwrap(); }
        \\#[test] fn refused_hidden() { fs::write("../.git/config", "x").unwrap(); }
        \\#[test] fn refused_outside() { fs::write("../../outside", "x").unwrap(); }
        \\#[test] fn refused_thread() { std::thread::spawn(|| fs::remove_dir("../shared/not").unwrap()).join().unwrap(); }
    });
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const made = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, made.status);
    try t.expectEqual(1, made.programs.len);
    // The second run finds nothing of the first one.
    for (0..2) |_| {
        try t.expectEqual(
            0,
            try runMade(a, t.io, made, .{ .capture = &out.writer, .rerun = true }, &.{"folders_"}, &out.writer),
        );
        try t.expectError(error.FileNotFound, dir.access(t.io, "app/target/blaze/tmp/folders", .{}));
        for ([_]S{ "shared/made/x", "app/made" }) |file| try dir.deleteFile(t.io, file);
    }
    const root = fs.path.dirname(trial.dir).?;
    const allow =
        "note: if the tests of this package have to write there, say `test-writes = [\"shared/not\"]` below `[package.metadata.blaze]` in its Cargo.toml";
    inline for (.{
        .{ "refused_shared", "error: the test `refused_shared` may not write {s}/shared/not/x\n", allow },
        .{ "refused_dir", "error: the test `refused_dir` may not write {s}/shared/not/dir\n", allow },
        .{
            "refused_hidden",
            "error: the test `refused_hidden` may not write {s}/.git/config\n",
            "note: it is hidden, and nothing in a manifest can allow it",
        },
        .{
            "refused_outside",
            "error: the test `refused_outside` may not write ",
            "note: this lies outside the workspace, and nothing in a manifest can allow it",
        },
        .{
            "refused_thread",
            "error: a thread of the test may not write {s}/shared/not\n",
            "`test-writes = [\"shared\"]`",
        },
    }) |case| {
        for ([_]S{ "--test-threads=1", "--test-threads=2" }) |lanes| {
            out.clearRetainingCapacity();
            try t.expectEqual(
                101,
                try runMade(a, t.io, made, .{ .capture = &out.writer }, &.{ case[0], lanes }, &out.writer),
            );
            const first = if (comptime std.mem.find(u8, case[1], "{s}") != null)
                try fmt.allocPrint(a, case[1], .{root})
            else
                case[1];
            for ([_]S{
                first,
                case[2],
                "note: it may write in its own temporary, home, cache, data, config and state folders, which its variables name, and in its package\n",
            }) |words| {
                try t.expect(std.mem.find(u8, out.written(), words) != null);
            }
        }
    }
    for ([_]S{ "shared/not/x", ".git/config", "../outside" }) |file| {
        try t.expectError(error.FileNotFound, dir.access(t.io, file, .{}));
    }
}

test "rust.check tests only read the source of a blaze-2027 package, and write where package.bl says" {
    var arena: Arena = .init(general);
    defer arena.deinit();
    const a = arena.allocator();
    const t = testing;
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    const dir = trial.tmp.dir;
    for ([_]S{ "p/packages/app/src", "p/packages/app/tests", "p/out" }) |folder| try dir.createDirPath(t.io, folder);
    for ([_][2]S{
        .{ "p/project.bl", "license: \"MIT\"" },
        .{ "p/packages/app/package.bl", "test_writes: [\"out\"]" },
        .{ "p/packages/app/src/lib.bl", "pub fn one() -> i32 { 1 }\n" },
        .{
            "p/packages/app/tests/writes.bl",
            \\#[test] fn declared() { std::fs::write("../../out/x", "x").unwrap(); }
            \\#[test] fn target() { std::fs::write(concat!(env!("CARGO_TARGET_TMPDIR"), "/x"), "x").unwrap(); }
            \\#[test] fn source() { std::fs::write("src/lib.bl", "").unwrap(); }
            ,
        },
    }) |file| try dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    const app = try dir.realPathFileAlloc(t.io, "p/packages/app", a);
    var out = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{out.written()});
    const made = try make(
        a,
        t.io,
        app,
        &trial.lib,
        .{ .dir = app, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(0, made.status);
    for ([_]S{ "declared", "target" }) |name| {
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .capture = &out.writer }, &.{name}, &out.writer));
    }
    try t.expectEqual(101, try runMade(a, t.io, made, .{ .capture = &out.writer }, &.{"source"}, &out.writer));
    try t.expect(std.mem.find(
        u8,
        out.written(),
        "say `test_writes: [\"packages/app/src\"]` in its package.bl",
    ) != null);
    try t.expectEqualStrings(
        "pub fn one() -> i32 { 1 }\n",
        try dir.readFileAlloc(t.io, "p/packages/app/src/lib.bl", a, .limited(99)),
    );
}

test "rust.check tests run again always where something else than their code can change them" {
    // Known when this is compiled, so that nothing below is compiled for such a system.
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    for ([_][2]S{
        .{
            "#[test] fn a() { std::panic::set_hook(Box::new(|_| {})); }\n#[test] fn b() { assert_eq!(1 + 1, 2); }\n",
            "a b",
        },
        .{
            "unsafe extern \"C\" { fn sysconf(x: i32) -> i64; }\n#[test] fn a() { let _ = std::fs::metadata(\"Cargo.toml\").unwrap().accessed(); unsafe { std::env::set_var(\"RUST_BACKTRACE\", \"0\") } }\n#[test] fn b() { let _ = std::backtrace::Backtrace::capture(); }\n#[test] fn c() {}\n#[test] fn d() { assert!(unsafe { sysconf(4) } != 0); }\n",
            "a b d",
        },
        .{
            "use std::sync::atomic::*;\nstatic X: AtomicU32 = AtomicU32::new(0);\nextern \"C\" fn init() { X.store(5, Ordering::SeqCst); }\n#[used] #[cfg_attr(target_os = \"macos\", unsafe(link_section = \"__DATA,__mod_init_func\"))] #[cfg_attr(target_os = \"linux\", unsafe(link_section = \".init_array\"))] static INIT: extern \"C\" fn() = init;\n#[test] fn a() { assert_eq!(X.load(Ordering::SeqCst), 5); }\n",
            "a",
        },
        .{
            "use std::alloc::*; use std::sync::atomic::*;\nstruct G;\nstatic N: AtomicUsize = AtomicUsize::new(0);\nunsafe impl GlobalAlloc for G { unsafe fn alloc(&self, l: Layout) -> *mut u8 { N.fetch_add(1, Ordering::SeqCst); unsafe { System.alloc(l) } } unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } } }\n#[global_allocator] static A: G = G;\n#[test] fn a() { assert!(N.load(Ordering::SeqCst) < 100_000); }\n#[test] fn b() {}\n",
            "a",
        },
    }) |case| {
        var out = Io.Writer.Allocating.init(a);
        errdefer debug.print("{s}{s}", .{ case[0], out.written() });
        const made = try trial.build(case[0], &out.writer);
        try t.expectEqual(0, try runMade(a, t.io, made, .{ .quiet = true }, &.{}, &out.writer));
        try trial.runs(made, &.{case[1]});
    }
}

test "rust.session a program that needs a system library that is not here is refused by its name" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Unit = graph.Unit;
    const Fixture = struct {
        const prelude =
            "#[rustc_builtin_macro] macro_rules! include {()=>{}} #[rustc_builtin_macro] macro_rules! env {()=>{}}\n";

        fn read(_: A, file: S) !S {
            if (std.mem.eql(u8, file, "sys")) {
                return prelude ++ "include!(\"/out/made.rs\"); pub const V: &str = env!(\"MADE\");";
            }
            if (std.mem.eql(u8, file, "app")) return "fn main() {}";
            return error.FileNotFound;
        }
    };
    const script: Unit = .{
        .package = .{ .dir = "sys", .name = "x-sys", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .crate_name = "build",
        .root = "build",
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
    var sys = script;
    sys.target = .{ .kind = .lib, .name = "x_sys", .path = "lib.rs" };
    sys.crate_name = "x_sys";
    sys.root = "sys";
    sys.build_script = 0;
    // One that reads the first one's metadata wants nothing new.
    var above = sys;
    above.crate_name = "above";
    above.root = "app";
    above.dependencies = &.{.{ .unit = 1, .extern_name = "x_sys" }};
    var app = above;
    app.crate_name = "app";
    app.build_script = null;
    app.dependencies = &.{.{ .unit = 2, .extern_name = "above" }};
    const units = [_]Unit{ script, sys, above, app };
    var plan = try session.Plan.init(a, &units, &.{3});
    plan.scripts = &.{.{
        .digest = @splat(0),
        .out_dir = "/out",
        .ordered = &.{},
        .stdout = "",
        .stderr = "",
        .without = &.{ "x >= 2", "y" },
    }};
    var front = try session.Session.init(a, &.{});
    while (try plan.next(&front, Fixture.read)) |_| {}
    const root = plan.built[3].?;
    try t.expectEqualDeep(
        @as(
            []const names.Lack,
            &.{ .{ .crate = "x_sys", .library = "x >= 2" }, .{ .crate = "x_sys", .library = "y" } },
        ),
        try names.without(a, &.{root}),
    );
    // What the script would have made is not called a file that is missing.
    const faults = plan.built[1].?.faults();
    try t.expectEqual(2, faults.len);
    for (faults) |f| {
        try t.expectEqual(.missing_library, f.code);
        try t.expectEqualStrings("x >= 2, y", f.text);
    }
    var out = Io.Writer.Allocating.init(a);
    // It stops before the machine code, which `run` and scripts need as well.
    try t.expectEqual(null, try program(a, t.io, "", checked, undefined, root, null, &out.writer, null, null));
    try t.expectEqualStrings("not built: `app`: `x_sys` links x >= 2, which is not on this machine\n", out.written());
    out.clearRetainingCapacity();
    try report.without(&out.writer, try names.without(a, &.{root}));
    try t.expectEqualStrings(
        "checked without x >= 2 (for `x_sys`), y (for `x_sys`): not on this machine, so their versions and link lines are not known, and no program can be built\n",
        out.written(),
    );
}

test "rust.world reached bodies through library and path calls" {
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../dep'}\nbridge={path='../bridge'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "dep/Cargo.toml",
        .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
    });
    // Only the caller can see both the generic function and the impls for X and Y.
    try tmp.dir.createDirPath(t.io, "bridge/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "bridge/Cargo.toml",
        .data = "[package]\nname='bridge'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "bridge/src/lib.rs", .data =
        \\pub fn equal<T: PartialEq>(a: &T, b: &T) -> bool { a.eq(b) }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\pub fn same(x: u8) -> u8 { x }
        \\pub fn mapped(x: Option<u8>) -> Option<u8> { x.map(|v| dep::same(v)) }
        \\pub fn pos(xs: &[u8]) -> Option<usize> { xs.iter().position(|v| *v == 1) }
        \\pub fn each(xs: &[u8]) { for (i, x) in xs.iter().enumerate() { let _ = (i,x); } }
        \\pub fn own(a: dep::X, b: dep::X) -> bool { bridge::equal(&a, &b) }
        \\pub fn other(a: dep::Y, b: dep::Y) -> bool { bridge::equal(&a, &b) }
        \\pub fn promoted() -> &'static u8 { &dep::TWO }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep/src/lib.rs", .data =
        \\pub struct X(pub u8);
        \\impl Drop for X { fn drop(&mut self) { self.0 = 0; } }
        \\impl PartialEq for X { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        \\pub fn same(v: u8) -> u8 { v + ONE }
        \\pub const ONE: u8 = 1;
        \\pub struct Y(pub u8);
        \\impl PartialEq for Y { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        \\pub const TWO: u8 = 2;
        \\pub fn unused() {}
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    const lease = try pool.acquirePool(t.io, 2);
    defer lease.release();
    const named = os_fast.envVar("BLAZE_STD");
    // CI supplies rust-src on Linux. Other hosts can use the command's pinned copy.
    const source = if (named) |dir| try Io.Dir.cwd().realPathFileAlloc(t.io, dir, a) else blk: {
        if (builtin.os.tag == .windows) return error.SkipZigTest;
        const dir = try session.pinned(a);
        Io.Dir.cwd().access(t.io, dir, .{}) catch |err| {
            if (err == error.FileNotFound and builtin.os.tag != .linux) return error.SkipZigTest;
            return err;
        };
        break :blk dir;
    };
    var lib = try Library.open(a, general, t.io, source, .to(checked.triple()), null, lease.pool);
    _ = try lib.index(a, general, @intCast(lease.pool.threadCount()));
    defer lib.close();
    var errors = Io.Writer.Allocating.init(a);
    errdefer debug.print("{s}", .{errors.written()});
    var asking: Records = .{ .o = &.{ .dir = root, .graphs = true, .reached = true } };
    const l = try load(a, t.io, &lib, root, checked, lease.pool, &errors.writer, .{
        .from = .fresh,
        .depth = .flow,
        .goal = .main,
        .records = &asking,
    });
    try report.flat(a, &errors.writer, l.dir, l.report);
    try t.expectEqual(0, l.report.status());
    try t.expectEqual(1, asking.units.len);
    const c = l.package.plan.built[asking.units[0]].?;
    var first: ?S = null;
    for (0..2) |_| {
        var output = Io.Writer.Allocating.init(a);
        try @import("../rust/world/graphs.zig").Graphs.write(a, c, l.db, &errors.writer, &output.writer);
        if (first) |bytes| try t.expectEqualStrings(bytes, output.written());
        first = output.written();
    }
    var seen: std.StringHashMapUnmanaged(bool) = .empty;
    var lines = std.mem.tokenizeScalar(u8, first.?, '\n');
    while (lines.next()) |line| {
        const row = (try json.parseFromSliceLeaky(json.Value, a, line, .{})).object;
        const key = row.keys()[0];
        const name = row.values()[0].string;
        if (std.mem.eql(u8, name, "dep::X")) {
            try t.expectEqualStrings("dep::<impl Drop for X>::drop", row.get("destructor").?.string);
        }
        const entry = try seen.getOrPut(a, name);
        try t.expect(!entry.found_existing);
        entry.value_ptr.* = row.contains("graph");
        if (std.mem.eql(u8, key, "body")) try t.expect(entry.value_ptr.* or row.contains("why"));
    }
    try t.expect(!seen.contains("dep::unused"));
    for ([_]S{
        "crate::same",
        "dep::same",
        "dep::ONE",
        "dep::TWO",
        "dep::<impl PartialEq for Y>::eq",
        "bridge::equal",
        "dep::<impl Drop for X>::drop",
        "dep::<impl PartialEq for X>::eq",
        "core::option::<impl Option<T>>::map",
        "core::slice::iter::<impl Iterator for Iter<'a, T>>::position",
        "core::iter::adapters::enumerate::<impl Iterator for Enumerate<I>>::next",
        "core::slice::iter::<impl Iterator for Iter<'a, T>>::next",
    }) |name| {
        errdefer debug.print("missing graph for {s}\n", .{name});
        try t.expect(seen.get(name) orelse false);
    }
}

test "pkgs: a renamed Rust 2015 library is limited after a warm unguarded build" {
    // Its library calls getpid, which Windows does not have.
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "app/dep/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2024'\n[dependencies]\nalias={package='old-dep',path='dep'}\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/dep/Cargo.toml",
        .data = "[package]\nname='old-dep'\nversion='1.0.0'\nedition='2015'\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/dep/src/lib.rs",
        .data = "extern \"C\" { #[cfg_attr(windows, link_name=\"_getpid\")] fn getpid() -> i32; } extern \"C\" fn pid() -> i32 { unsafe { getpid() } } pub extern \"C\" fn value() -> i32 { pid() }",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "#![no_main]\n#[unsafe(no_mangle)] extern \"C\" fn main() -> i32 { let _ = alias::value(); 0 }",
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try run(t.io, .{ .build = .{ .dir = dir } }, &.{}, &out.writer));
    const named_only = (try RunOptions.parse(a, &.{ dir, "--caps", "old-dep=none" })).?;
    try t.expectEqual(2, try run(t.io, named_only, &.{}, &out.writer));
    const unlisted = (try RunOptions.parse(a, &.{ dir, "--caps-default", "none" })).?;
    try t.expectEqual(2, try run(t.io, unlisted, &.{}, &out.writer));
    const denied = (try RunOptions.parse(a, &.{ dir, "--caps", "old-dep=none", "--caps-default", "process" })).?;
    try t.expectEqual(2, try run(t.io, denied, &.{}, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "old-dep@1.0.0 exceeds its capability limit: process") != null);
    const allowed = (try RunOptions.parse(a, &.{ dir, "--caps-default", "none", "--caps", "old-dep=process" })).?;
    try t.expectEqual(0, try run(t.io, allowed, &.{}, &out.writer));
}

test "rust.check build --bin skips broken sibling binaries and reports missing targets" {
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(t.io, "app/src/bin");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "pub const CODE: i32 = 0;",
    });
    // Placed alphabetically before `good.rs` so `Plan.init` retains its slot as unneeded.
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/broken.rs",
        .data = "#![no_main]\n#[unsafe(no_mangle)] extern \"C\" fn main() -> i32 { let _: bool = 1u8; 0 }",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/good.rs",
        .data = "#![no_main]\n#[unsafe(no_mangle)] extern \"C\" fn main() -> i32 { app::CODE }",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/good2.rs",
        .data = "#![no_main]\n#[unsafe(no_mangle)] extern \"C\" fn main() -> i32 { app::CODE }",
    });
    const root = try tmp.dir.realPathFileAlloc(t.io, "app", a);

    // Unfiltered build checks all targets and fails on `broken.rs`.
    {
        var out: Io.Writer.Allocating = .init(a);
        try t.expectEqual(1, try build(t.io, .{ .dir = root }, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), "broken.rs") != null);
    }

    // Filtered `--bin good` builds cleanly with its library dependency without checking `broken.rs`.
    {
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(0, try build(t.io, .{ .dir = root, .bins = &.{"good"} }, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), "built ") != null);
        try t.expect(std.mem.indexOf(u8, out.written(), "good") != null);
        try t.expect(std.mem.indexOf(u8, out.written(), "broken") == null);
    }

    // Multi-bin `--bin good --bin good2` builds both cleanly without checking `broken.rs`.
    {
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        try t.expectEqual(0, try build(t.io, .{ .dir = root, .bins = &.{ "good", "good2" } }, &out.writer));
        try t.expect(std.mem.indexOf(u8, out.written(), "good") != null);
        try t.expect(std.mem.indexOf(u8, out.written(), "good2") != null);
        try t.expect(std.mem.indexOf(u8, out.written(), "broken") == null);
    }

    // Single-target output flags refuse multi-bin selections.
    {
        const out_path = try fs.path.join(a, &.{ root, "single_out" });
        var out: Io.Writer.Allocating = .init(a);
        try t.expectEqual(
            1,
            try build(t.io, .{ .dir = root, .bins = &.{ "good", "good2" }, .output = out_path }, &out.writer),
        );
        try t.expect(std.mem.indexOf(u8, out.written(), "-o names one file") != null);
    }
    {
        const explain_path = try fs.path.join(a, &.{ root, "multi_explain.txt" });
        var out: Io.Writer.Allocating = .init(a);
        try t.expectEqual(
            1,
            try build(t.io, .{ .dir = root, .bins = &.{ "good", "good2" }, .explain = explain_path }, &out.writer),
        );
        try t.expect(std.mem.indexOf(u8, out.written(), "An explanation describes one program.") != null);
    }
    {
        const map_path = try fs.path.join(a, &.{ root, "multi_map.txt" });
        var out: Io.Writer.Allocating = .init(a);
        try t.expectEqual(
            1,
            try build(
                t.io,
                .{ .dir = root, .bins = &.{ "good", "good2" }, .goal = .speed, .profile = .{ .map = map_path } },
                &out.writer,
            ),
        );
        try t.expect(std.mem.indexOf(u8, out.written(), "A profile describes one program.") != null);
    }

    // Missing `--bin` reports status 1, the expected diagnostic, and a `missing_target` row,
    // including when combined with an existing `--bin`.
    for ([_][]const S{ &.{"missing"}, &.{ "good", "missing" } }) |selected| {
        var out: Io.Writer.Allocating = .init(a);
        var rows: Rows = .{ .a = a };
        try t.expectEqual(1, try buildRows(t.io, .{ .dir = root, .bins = selected }, &out.writer, &rows));
        try t.expect(std.mem.indexOf(u8, out.written(), "there is no program `missing` in ") != null);
        try t.expectEqual(1, rows.items.items.len);
        try t.expectEqualStrings("missing_target", rows.items.items[0].code);
        try t.expectEqualStrings("missing", rows.items.items[0].crate);
    }

    // Settled records and cache identities separate unfiltered, single-binary, and multi-binary builds,
    // and canonicalize repeated/reordered `--bin` lists.
    const host = Target.host.?;
    const all_id = try (BuildOptions{ .dir = root }).identity(a, host);
    const good_id = try (BuildOptions{ .dir = root, .bins = &.{"good"} }).identity(a, host);
    const other_id = try (BuildOptions{ .dir = root, .bins = &.{"broken"} }).identity(a, host);
    const pair_id = try (BuildOptions{ .dir = root, .bins = &.{ "good", "good2" } }).identity(a, host);
    const pair_rev_id = try (BuildOptions{ .dir = root, .bins = &.{ "good2", "good", "good2" } }).identity(a, host);
    try t.expect(!std.mem.eql(u8, all_id, good_id));
    try t.expect(!std.mem.eql(u8, good_id, other_id));
    try t.expect(!std.mem.eql(u8, good_id, pair_id));
    try t.expect(!std.mem.eql(u8, all_id, pair_id));
    try t.expectEqualStrings(pair_id, pair_rev_id);
    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    const ready_all = try project.Ready.of(a, &cache, null, .{ .dir = root, .backing = t.allocator, .goal = .targets });
    const ready_good = try project.Ready.of(
        a,
        &cache,
        null,
        .{ .dir = root, .backing = t.allocator, .goal = .targets, .bins = &.{"good"} },
    );
    const ready_broken = try project.Ready.of(
        a,
        &cache,
        null,
        .{ .dir = root, .backing = t.allocator, .goal = .targets, .bins = &.{"broken"} },
    );
    const ready_pair = try project.Ready.of(
        a,
        &cache,
        null,
        .{ .dir = root, .backing = t.allocator, .goal = .targets, .bins = &.{ "good", "good2" } },
    );
    const ready_pair_rev = try project.Ready.of(
        a,
        &cache,
        null,
        .{ .dir = root, .backing = t.allocator, .goal = .targets, .bins = &.{ "good2", "good", "good2" } },
    );
    const settled_all = Settled.of(t.io, root, @splat(1), @splat(2), &ready_all, root, null, all_id);
    const settled_good = Settled.of(t.io, root, @splat(1), @splat(2), &ready_good, root, null, good_id);
    const settled_broken = Settled.of(t.io, root, @splat(1), @splat(2), &ready_broken, root, null, other_id);
    const settled_pair = Settled.of(t.io, root, @splat(1), @splat(2), &ready_pair, root, null, pair_id);
    const settled_pair_rev = Settled.of(t.io, root, @splat(1), @splat(2), &ready_pair_rev, root, null, pair_rev_id);
    try t.expect(!std.mem.eql(u8, &settled_all.key, &settled_good.key));
    try t.expect(!std.mem.eql(u8, &settled_good.key, &settled_broken.key));
    try t.expect(!std.mem.eql(u8, &settled_good.key, &settled_pair.key));
    try t.expect(!std.mem.eql(u8, &settled_all.key, &settled_pair.key));
    try t.expectEqualSlices(u8, &settled_pair.key, &settled_pair_rev.key);
    try t.expect(ready_all.inputs != ready_good.inputs);
    try t.expect(ready_good.inputs != ready_broken.inputs);
    try t.expect(ready_good.inputs != ready_pair.inputs);
    try t.expectEqual(ready_pair.inputs, ready_pair_rev.inputs);
}

test "rust.check test --bin runs selected binary test harnesses without checking broken siblings" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    trial.lib.place = .{ .io = t.io, .home = trial.dir, .key = @splat(1), .owner = 1 };
    try trial.tmp.dir.createDirPath(t.io, "app/src/bin");
    try trial.tmp.dir.createDirPath(t.io, "app/tests");
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2024'\n[[test]]\nname='custom'\npath='tests/custom.rs'\nharness=false\n",
    });
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "pub fn answer() -> i32 { 42 }\npub fn doubled(x: i32) -> i32 { x * 2 }\n",
    });
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/broken.rs",
        .data = "fn main() { let _: bool = 1u8; }",
    });
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/good.rs",
        .data = "fn main() {}\n#[test] fn ok() { assert_eq!(app::doubled(app::answer()), 84); }\n",
    });
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/bin/good2.rs",
        .data = "fn main() {}\n#[test] fn ok2() { assert_eq!(app::doubled(21), app::answer()); }\n",
    });
    try trial.tmp.dir.writeFile(t.io, .{
        .sub_path = "app/tests/custom.rs",
        .data = "fn main() {}",
    });

    // Single `--bin good`.
    {
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        const made = try make(
            a,
            t.io,
            trial.dir,
            &trial.lib,
            .{ .dir = trial.dir, .tests = true, .bins = &.{"good"}, .target = trial.host },
            trial.lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, made.status);
        try t.expectEqual(1, made.programs.len);
        // An unrelated custom-harness test target must not make `--bin good` return status 2.
        try t.expectEqual(
            0,
            try runMade(
                a,
                t.io,
                made,
                .{ .build = .{ .dir = trial.dir, .bins = &.{"good"} }, .quiet = true },
                &.{},
                &out.writer,
            ),
        );
    }

    // Multi-bin `--bin good --bin good2` checks shared library once, builds both harnesses with shared shelf,
    // skips `broken.rs`, and runs both test harnesses cleanly.
    {
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        const made = try make(
            a,
            t.io,
            trial.dir,
            &trial.lib,
            .{ .dir = trial.dir, .tests = true, .bins = &.{ "good", "good2" }, .target = trial.host },
            trial.lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, made.status);
        try t.expectEqual(2, made.programs.len);
        try t.expectEqual(
            0,
            try runMade(
                a,
                t.io,
                made,
                .{ .build = .{ .dir = trial.dir, .bins = &.{ "good", "good2" } }, .quiet = true },
                &.{},
                &out.writer,
            ),
        );
        // Verify the shared instances shelf was active during the multi-bin build.
        const store_dir = try fs.path.join(a, &.{ trial.dir, ".blaze/store/instances-1" });
        var dir = try Io.Dir.cwd().openDir(t.io, store_dir, .{ .iterate = true });
        defer dir.close(t.io);
        var entries_count: usize = 0;
        var it = dir.iterate();
        while (try it.next(t.io)) |_| entries_count += 1;
        try t.expect(entries_count >= 1);
    }

    // Missing `--bin` fails cleanly, including when paired with an existing `--bin`.
    for ([_][]const S{ &.{"missing"}, &.{ "good", "missing" } }) |selected| {
        var missing_out: Io.Writer.Allocating = .init(a);
        var rows: Rows = .{ .a = a };
        const absent = try make(
            a,
            t.io,
            trial.dir,
            &trial.lib,
            .{ .dir = trial.dir, .tests = true, .bins = selected, .target = trial.host, .rows = &rows },
            trial.lease.pool,
            &missing_out.writer,
        );
        try t.expectEqual(1, absent.status);
        try t.expect(std.mem.indexOf(u8, missing_out.written(), "there is no program `missing` in ") != null);
        try t.expectEqual(1, rows.items.items.len);
        try t.expectEqualStrings("missing_target", rows.items.items[0].code);
        try t.expectEqualStrings("missing", rows.items.items[0].crate);
    }
}

test "rust.world typed facts one forty-line function and a package cold and warm" {
    const t = testing;
    const Fixture = struct {
        const line = "    let x = step(x);\n";
        const steps: [37 * line.len]u8 = @bitCast(@as([37][line.len]u8, @splat(line.*)));
        const body = "pub fn mix(x: u32) -> u32 {\n" ++ steps ++ "    x\n}\n";
        const source = mono.fixture[0..std.mem.indexOf(u8, mono.fixture, "fn leaf").?] ++
            "fn step(x: u32) -> u32 { x % 8 + 1 }\n" ++ body ++
            "pub fn first() -> u32 { mix(11) }\npub fn second() -> u32 { mix(17) }\n";

        fn read(_: A, _: S) !S {
            return source;
        }
    };
    try t.expectEqual(40, std.mem.count(u8, Fixture.body, "\n"));
    for ([_]?S{ "crate::mix", null }) |wanted| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var previous: S = "";
        var past: reuse.Past = .{ .key = @splat(1) };
        for (0..2) |turn| {
            var s = try session.Session.init(a, &.{});
            const c = try s.add(.{
                .symbols = s.symbols,
                .id = @fromBackingInt(0),
                .name = "mix",
                .file = "lib.bl",
                .read = Fixture.read,
                .edition = .blaze2027,
            });
            var db = try s.queries(1);
            const opts: WorldOptions = .{ .dir = "", .facts = .{ .definition = wanted } };
            var asked = [_]rust_world.Asked{.{
                .a = a,
                .backing = t.allocator,
                .c = c,
                .dir = "",
                .read = Fixture.read,
                .request = opts.facts,
            }};
            var records: Records = .{ .o = &opts, .asked = &asked, .units = &.{0}, .exact = &.{@splat(2)} };
            past.also = .{ .of = &records, .run = Records.each };
            const start = now();
            _ = try checker.program(a, t.allocator, &db, &.{.{ .crate = c }}, .{}, &past, .flow, null);
            const result = try asked[0].made;
            const elapsed = now() - start;
            var written: Io.Writer.Allocating = .init(a);
            try result.writeFacts(&written.writer);
            const text = written.written();
            for (result.outline.unread.items) |x| debug.print("{s} {s}\n", .{ x.id, x.why });
            try t.expectEqual(0, result.outline.unread.items.len);
            try t.expect(std.mem.indexOf(u8, text, "\"target\"") != null);
            try t.expect(std.mem.indexOf(u8, text, "\"argument\"") != null);
            if (turn == 1) {
                try t.expectEqualStrings(previous, text);
                try t.expectEqual(0, result.made.?[1]);
            }
            debug.print("facts {s} turn {d} one worker {d} rows {d} us\n", .{
                wanted orelse "package",
                turn,
                result.table.len,
                elapsed / 1000,
            });
            previous = text;
            past = .{ .key = past.key, .bytes = past.left orelse past.bytes };
        }
    }
}

test "project.commands feature flags parse consistently across check, build, test, run and world" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const args = &.{ "app", "--no-default-features", "--features", "a,b", "--features", "c d", "--all-features" };
    const want: []const S = &.{ "a", "b", "c", "d" };

    const chk = (try checkOptions(a, args)).?;
    try t.expectEqualStrings("app", chk.dir);
    try t.expect(!chk.default_features and chk.all_features);
    try t.expectEqualDeep(want, chk.features);

    const bld = (try BuildOptions.parse(a, args)).?;
    try t.expectEqualStrings("app", bld.dir);
    try t.expect(!bld.default_features and bld.all_features);
    try t.expectEqualDeep(want, bld.features);

    const tst = (try TestOptions.parse(
        a,
        &.{ "--rerun", "--no-default-features", "--features", "a,b", "--features", "c d", "app" },
    )).?;
    try t.expect(tst.rerun and !tst.build.default_features and !tst.build.all_features);
    try t.expectEqualDeep(want, tst.build.features);

    const rn = (try RunOptions.parse(a, &.{ "--grant", "net", "--no-default-features", "--features", "a b", "app" })).?;
    try t.expect(rn.net and !rn.build.default_features and !rn.build.all_features);
    try t.expectEqualDeep(@as([]const S, &.{ "a", "b" }), rn.build.features);

    const wrld = (try WorldOptions.parse(a, args)).?;
    try t.expectEqualStrings("app", wrld.dir);
    try t.expect(!wrld.default_features and wrld.all_features);
    try t.expectEqualDeep(want, wrld.features);

    for ([_][]const S{
        &.{ "app", "--features" },
        &.{ "app", "--features", "" },
        &.{ "app", "--features", " , " },
        &.{ "app", "--features", "--all-features" },
        &.{ "app", "--features", "a,-b" },
        &.{ "app", "--all-features", "--all-features" },
        &.{ "app", "--no-default-features", "--no-default-features" },
    }) |bad| {
        try t.expectEqual(null, try checkOptions(a, bad));
        try t.expectEqual(null, try BuildOptions.parse(a, bad));
        try t.expectEqual(null, try TestOptions.parse(a, bad));
        try t.expectEqual(null, try RunOptions.parse(a, bad));
        try t.expectEqual(null, try WorldOptions.parse(a, bad));
    }
    try t.expectEqual(null, try TestOptions.parse(a, &.{ "--features", "--rerun", "app" }));
    try t.expectEqual(null, try RunOptions.parse(a, &.{ "--features", "--grant", "net", "app" }));
}

test "project.commands check and build select features for packages and standalone files" {
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "bad/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "bad/Cargo.toml", .data =
        \\[package]
        \\name = "bad"
        \\version = "1.0.0"
        \\edition = "2021"
        \\[features]
        \\default = ["bad_default"]
        \\bad_default = []
        \\alt = []
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "bad/src/main.rs", .data =
        \\#![no_main]
        \\#[cfg(feature = "bad_default")]
        \\fn broken() { let _: bool = 1u8; }
        \\#[unsafe(no_mangle)]
        \\extern "C" fn main() -> i32 {
        \\    #[cfg(feature = "alt")]
        \\    { return 42; }
        \\    #[cfg(not(feature = "alt"))]
        \\    { return 1; }
        \\}
    });
    const bad_dir = try tmp.dir.realPathFileAlloc(t.io, "bad", a);
    var out: Io.Writer.Allocating = .init(a);
    try t.expectEqual(1, try checkWith(t.io, checked, .{ .dir = bad_dir, .from = .fresh }, &out.writer, null));
    try t.expectEqual(
        0,
        try checkWith(
            t.io,
            checked,
            .{ .dir = bad_dir, .from = .fresh, .default_features = false, .features = &.{"alt"} },
            &out.writer,
            null,
        ),
    );
    try t.expectEqual(
        1,
        try checkWith(t.io, checked, .{ .dir = bad_dir, .from = .fresh, .all_features = true }, &out.writer, null),
    );
    try t.expectEqual(
        1,
        try checkWith(
            t.io,
            checked,
            .{ .dir = bad_dir, .from = .fresh, .default_features = false, .all_features = true },
            &out.writer,
            null,
        ),
    );
    try t.expectEqual(1, try build(t.io, .{ .dir = bad_dir }, &out.writer));
    try t.expectEqual(
        0,
        try build(t.io, .{ .dir = bad_dir, .default_features = false, .features = &.{"alt"} }, &out.writer),
    );

    // Standalone file honors explicit `--features` cfg flags.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "solo.rs", .data =
        \\#![no_main]
        \\#[cfg(not(feature = "alt"))]
        \\fn broken() { let _: bool = 1u8; }
        \\#[unsafe(no_mangle)]
        \\extern "C" fn main() -> i32 { 0 }
    });
    const solo = try tmp.dir.realPathFileAlloc(t.io, "solo.rs", a);
    try t.expectEqual(1, try checkWith(t.io, checked, .{ .dir = solo, .from = .fresh }, &out.writer, null));
    try t.expectEqual(
        0,
        try checkWith(t.io, checked, .{ .dir = solo, .from = .fresh, .features = &.{"alt"} }, &out.writer, null),
    );
}

test "project.commands run selects features and alternates without stale binaries" {
    if (Target.host == null) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "pick/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/Cargo.toml", .data =
        \\[package]
        \\name = "pick"
        \\version = "1.0.0"
        \\edition = "2021"
        \\[features]
        \\default = ["bad_default"]
        \\bad_default = []
        \\alt = []
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/src/main.rs", .data =
        \\#![no_main]
        \\#[unsafe(no_mangle)]
        \\extern "C" fn main() -> i32 {
        \\    let mut code: i32 = 0;
        \\    #[cfg(feature = "bad_default")]
        \\    { code |= 1; }
        \\    #[cfg(feature = "alt")]
        \\    { code |= 42; }
        \\    code
        \\}
    });
    const pick_dir = try tmp.dir.realPathFileAlloc(t.io, "pick", a);
    var out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(1, try run(t.io, .{ .build = .{ .dir = pick_dir } }, &.{}, &out.writer));
    try t.expectEqual(
        42,
        try run(
            t.io,
            .{ .build = .{ .dir = pick_dir, .default_features = false, .features = &.{"alt"} } },
            &.{},
            &out.writer,
        ),
    );
    try t.expectEqual(
        43,
        try run(t.io, .{ .build = .{ .dir = pick_dir, .all_features = true } }, &.{}, &out.writer),
    );
    try t.expectEqual(
        43,
        try run(
            t.io,
            .{ .build = .{ .dir = pick_dir, .default_features = false, .all_features = true } },
            &.{},
            &out.writer,
        ),
    );
    try t.expectEqual(
        0,
        try run(t.io, .{ .build = .{ .dir = pick_dir, .default_features = false } }, &.{}, &out.writer),
    );
    // Alternating back to default never returns the previous binary.
    try t.expectEqual(1, try run(t.io, .{ .build = .{ .dir = pick_dir } }, &.{}, &out.writer));
}

test "project.commands feature identity isolates check and build settled records" {
    if (Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const host = Target.host.?;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "pick/src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/Cargo.toml", .data =
        \\[package]
        \\name = "pick"
        \\version = "1.0.0"
        \\edition = "2021"
        \\[features]
        \\default = ["bad_default"]
        \\bad_default = []
        \\alt = []
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/src/main.rs", .data = "fn main() {}\n" });
    const pick_dir = try tmp.dir.realPathFileAlloc(t.io, "pick", a);

    const id_default = try (BuildOptions{ .dir = pick_dir }).identity(a, host);
    const id_no_def = try (BuildOptions{ .dir = pick_dir, .default_features = false }).identity(a, host);
    const id_alt = try (BuildOptions{ .dir = pick_dir, .default_features = false, .features = &.{"alt"} }).identity(
        a,
        host,
    );
    const id_with_def_alt = try (BuildOptions{ .dir = pick_dir, .features = &.{"alt"} }).identity(a, host);
    const id_all = try (BuildOptions{ .dir = pick_dir, .all_features = true }).identity(a, host);
    const id_no_def_all = try (BuildOptions{
        .dir = pick_dir,
        .default_features = false,
        .all_features = true,
    }).identity(
        a,
        host,
    );
    const id_ab = try (BuildOptions{ .dir = pick_dir, .features = &.{ "a", "b" } }).identity(a, host);
    const id_ba_dup = try (BuildOptions{ .dir = pick_dir, .features = &.{ "b", "a", "b" } }).identity(a, host);
    try t.expectEqualStrings(id_ab, id_ba_dup);
    const ids_list = [_]S{ id_default, id_no_def, id_alt, id_with_def_alt, id_all, id_no_def_all };
    for (ids_list, 0..) |lhs, i| {
        for (ids_list[i + 1 ..]) |rhs| try t.expect(!std.mem.eql(u8, lhs, rhs));
    }
    const chk_default = try checkIdentity(a, &.{}, false, true);
    const chk_alt = try checkIdentity(a, &.{"alt"}, false, false);
    try t.expectEqualStrings("", chk_default);
    try t.expect(!std.mem.eql(u8, chk_default, chk_alt));
    try t.expect(!std.mem.eql(u8, chk_alt, id_alt));

    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    const opt_def: project.Options = .{ .dir = pick_dir, .backing = t.allocator, .goal = .targets };
    var opt_alt = opt_def;
    opt_alt.graph.default_features = false;
    opt_alt.graph.features = &.{"alt"};
    const ready_def = try project.Ready.of(a, &cache, null, opt_def);
    const ready_alt = try project.Ready.of(a, &cache, null, opt_alt);
    var witness_def: files.Witness = .{ .a = a, .io = t.io };
    var opened_def = try ready_def.open(a, null, t.io, opt_def, &witness_def);
    opened_def.release();
    var witness_alt: files.Witness = .{ .a = a, .io = t.io };
    var opened_alt = try ready_alt.open(a, null, t.io, opt_alt, &witness_alt);
    opened_alt.release();

    // Check settled records stay isolated between feature sets.
    var rec_chk_alt = Settled.of(t.io, pick_dir, @splat(1), @splat(2), &ready_alt, pick_dir, null, chk_alt);
    var rec_chk_def = Settled.of(t.io, pick_dir, @splat(1), @splat(2), &ready_def, pick_dir, null, chk_default);
    try t.expect(!std.mem.eql(u8, &rec_chk_alt.key, &rec_chk_def.key));
    try rec_chk_alt.keep(a, .{}, &witness_alt, try opened_alt.made(a), null);
    try t.expectEqual(.yes, try rec_chk_alt.holds(a, pick_dir, ready_alt.reader(t.io), .{}));
    try t.expectEqual(.no, try rec_chk_def.holds(a, pick_dir, ready_def.reader(t.io), .{}));

    // Build settled records invalidate when another feature build overwrites the output program.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/prog", .data = "default-bin" });
    const prog = try fs.path.join(a, &.{ pick_dir, "prog" });
    var rec_bld_def = Settled.of(t.io, pick_dir, @splat(1), @splat(2), &ready_def, pick_dir, null, id_default);
    var rec_bld_alt = Settled.of(t.io, pick_dir, @splat(1), @splat(2), &ready_alt, pick_dir, null, id_alt);
    try rec_bld_def.keep(a, .{}, &witness_def, &.{}, .{ .made = &.{prog} });
    try t.expectEqual(.yes, try rec_bld_def.holds(a, pick_dir, ready_def.reader(t.io), .{}));
    try t.expectEqual(.no, try rec_bld_alt.holds(a, pick_dir, ready_alt.reader(t.io), .{}));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pick/prog", .data = "alt-bin-different-len" });
    try rec_bld_alt.keep(a, .{}, &witness_alt, &.{}, .{ .made = &.{prog} });
    try t.expectEqual(.yes, try rec_bld_alt.holds(a, pick_dir, ready_alt.reader(t.io), .{}));
    switch (try rec_bld_def.holds(a, pick_dir, ready_def.reader(t.io), .{})) {
        .edited => |cmp| try t.expectEqual(@as(usize, 0), cmp.edited.count()),
        else => return error.ExpectedEdited,
    }
}

test "project.commands test respects --no-default-features, --features and --all-features" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\version = "1.0.0"
        \\edition = "2024"
        \\[features]
        \\default = ["bad_default"]
        \\bad_default = []
        \\alt = []
    });
    try trial.tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\#[cfg(feature = "bad_default")]
        \\fn broken() { let _: bool = 1u8; }
        \\pub fn value() -> i32 {
        \\    let mut v = 0;
        \\    #[cfg(feature = "alt")]
        \\    { v += 42; }
        \\    v
        \\}
        \\#[test]
        \\fn selected_features() {
        \\    assert_eq!(value(), 42);
        \\}
    });
    var out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{out.written()});

    // Default features activate `bad_default` and fail to compile.
    const def_made = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(1, def_made.status);

    // `--all-features` also activates `bad_default` and fails to compile.
    const all_made = try make(
        a,
        t.io,
        trial.dir,
        &trial.lib,
        .{ .dir = trial.dir, .tests = true, .all_features = true, .target = trial.host },
        trial.lease.pool,
        &out.writer,
    );
    try t.expectEqual(1, all_made.status);

    // `--no-default-features --features alt` skips `bad_default`, compiles, and passes the test.
    const alt_build: BuildOptions = .{
        .dir = trial.dir,
        .tests = true,
        .default_features = false,
        .features = &.{"alt"},
        .target = trial.host,
    };
    const alt_made = try make(a, t.io, trial.dir, &trial.lib, alt_build, trial.lease.pool, &out.writer);
    try t.expectEqual(0, alt_made.status);
    try t.expectEqual(
        0,
        try runMade(a, t.io, alt_made, .{ .build = alt_build, .quiet = true }, &.{}, &out.writer),
    );
}

/// Portable pack-slot name shared across worktrees of the same target while separating workspace members and targets.
fn packName(a: A, package_name: S, printed_file: S, target_name: S) !S {
    return fmt.allocPrint(a, "{s}:{s}:{s}", .{ package_name, printed_file, target_name });
}

/// Portable package-level pack name shared by sibling targets and worktrees of the same package.
/// Returns null for standalone files or callers without a package directory so each stays isolated.
fn sharedPackName(a: A, package_name: S, package_dir: ?S, printed: ?names.Printed) !?S {
    if (package_name.len == 0) return null;
    const dir = package_dir orelse return null;
    const rel_dir: S = if (printed) |p| blk: {
        if (std.mem.eql(u8, dir, p.dir)) break :blk if (p.as.len != 0) p.as else ".";
        break :blk try p.file(a, dir);
    } else dir;
    return try fmt.allocPrint(a, "{s}:{s}", .{ package_name, rel_dir });
}

test "rust.check packName shares across worktrees and separates standalone files and targets" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const a_test = try packName(a, "demo", "crates/a/src/lib.rs", "demo-tests");
    const b_test = try packName(a, "demo", "crates/b/src/lib.rs", "demo-tests");
    const a_bin = try packName(a, "demo", "crates/a/src/main.rs", "demo");
    const solo_a = try packName(a, "", "alpha.rs", "alpha");
    const solo_b = try packName(a, "", "beta.rs", "beta");
    try t.expect(!std.mem.eql(u8, a_test, b_test));
    try t.expect(!std.mem.eql(u8, a_test, a_bin));
    try t.expect(!std.mem.eql(u8, solo_a, solo_b));

    const wt_a: names.Printed = .{ .dir = "/work/wt-a", .as = "" };
    const wt_b: names.Printed = .{ .dir = "/work/wt-b", .as = "" };
    const shared_a1 = (try sharedPackName(a, "demo", "/work/wt-a/crates/a", wt_a)).?;
    const shared_a2 = (try sharedPackName(a, "demo", "/work/wt-b/crates/a", wt_b)).?;
    const shared_b = (try sharedPackName(a, "demo", "/work/wt-a/crates/b", wt_a)).?;
    const shared_other = (try sharedPackName(a, "other", "/work/wt-a/crates/a", wt_a)).?;
    const shared_root = (try sharedPackName(a, "demo", "/work/wt-a", wt_a)).?;
    try t.expectEqualStrings("demo:crates/a", shared_a1);
    try t.expectEqualStrings(shared_a1, shared_a2);
    try t.expect(!std.mem.eql(u8, shared_a1, shared_b));
    try t.expect(!std.mem.eql(u8, shared_a1, shared_other));
    try t.expectEqualStrings("demo:.", shared_root);
    try t.expectEqual(@as(?S, null), try sharedPackName(a, "", "/work/wt-a", wt_a));
    try t.expectEqual(@as(?S, null), try sharedPackName(a, "demo", null, wt_a));
}

test "project.commands sibling bins share one package pack while isolating xround sidecars" {
    if (comptime Target.host == null) return error.SkipZigTest;
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();

    const dir = trial.tmp.dir;
    for ([_]S{ "store", "pkg/src/bin" }) |sub| try dir.createDirPath(t.io, sub);
    const store_home = try dir.realPathFileAlloc(t.io, "store", a);
    const pkg_dir = try dir.realPathFileAlloc(t.io, "pkg", a);
    try dir.writeFile(t.io, .{ .sub_path = "pkg/Cargo.toml", .data =
        \\[package]
        \\name = "shared_bins"
        \\version = "1.0.0"
        \\edition = "2024"
    });
    try dir.writeFile(t.io, .{ .sub_path = "pkg/src/lib.rs", .data =
        \\#[inline(never)]
        \\pub fn mix(mut x: u64) -> u64 {
        \\    let mut i = 0u64;
        \\    while i < 8 {
        \\        x = x.wrapping_mul(6364136223846793005).wrapping_add(i + 1);
        \\        x ^= x >> 17;
        \\        i += 1;
        \\    }
        \\    x
        \\}
    });
    try dir.writeFile(t.io, .{ .sub_path = "pkg/src/bin/alpha.rs", .data =
        \\fn main() {
        \\    assert_eq!(shared_bins::mix(7), shared_bins::mix(7));
        \\}
    });
    try dir.writeFile(t.io, .{ .sub_path = "pkg/src/bin/beta.rs", .data =
        \\fn main() {
        \\    assert_ne!(shared_bins::mix(7), shared_bins::mix(9));
        \\}
    });

    var out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{out.written()});
    const bins = [_]S{ "alpha", "beta" };
    const opts: BuildOptions = .{ .dir = pkg_dir, .bins = &bins, .goal = .speed, .target = trial.host };
    const made = try make(a, t.io, store_home, &trial.lib, opts, trial.lease.pool, &out.writer);
    try t.expectEqual(0, made.status);
    try t.expectEqual(@as(usize, 2), made.programs.len);

    const countMatching = struct {
        fn run(io: Io, base: S, sub: S, prefix: S, suffix: S) !usize {
            var d = Io.Dir.openDirAbsolute(io, base, .{}) catch return 0;
            defer d.close(io);
            var sub_dir = d.openDir(io, sub, .{ .iterate = true }) catch return 0;
            defer sub_dir.close(io);
            var it = sub_dir.iterate();
            var n: usize = 0;
            while (try it.next(io)) |entry| {
                if (entry.kind != .file) continue;
                if (std.mem.startsWith(u8, entry.name, prefix) and std.mem.endsWith(u8, entry.name, suffix)) n += 1;
            }
            return n;
        }
    }.run;

    // Both bins route into one shared `pkg-*.speed` base pack for both `native-1` and `opt-1`.
    try t.expectEqual(@as(usize, 1), try countMatching(t.io, store_home, ".blaze/store/native-1", "pkg-", ".speed"));
    try t.expectEqual(@as(usize, 1), try countMatching(t.io, store_home, ".blaze/store/opt-1", "pkg-", ".speed"));
    // Each sibling bin keeps its own isolated `.xround` sidecar (not prefixed with `pkg-`).
    try t.expectEqual(@as(usize, 2), try countMatching(t.io, store_home, ".blaze/store/opt-1", "", ".speed.xround"));
    try t.expectEqual(@as(usize, 0), try countMatching(t.io, store_home, ".blaze/store/opt-1", "pkg-", ".xround"));
}

test "rust.host two worktrees share native pack slots while keeping CARGO_MANIFEST_DIR and diagnostics exact" {
    if (comptime Target.host == null) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();

    const dir = trial.tmp.dir;
    for ([_]S{ "store", "wt-a/src", "wt-b/src" }) |sub| try dir.createDirPath(t.io, sub);
    const store_home = try dir.realPathFileAlloc(t.io, "store", a);
    const wt_a = try dir.realPathFileAlloc(t.io, "wt-a", a);
    const wt_b = try dir.realPathFileAlloc(t.io, "wt-b", a);
    const manifest =
        \\[package]
        \\name = "wt_shared"
        \\version = "1.0.0"
        \\edition = "2024"
    ;
    const pure_src =
        \\pub fn add(a: i32, b: i32) -> i32 { a + b }
        \\#[test] fn math_and_file() {
        \\    assert_eq!(add(20, 22), 42);
        \\    assert_eq!(file!(), "src/lib.rs");
        \\}
    ;
    for ([_]S{ "wt-a", "wt-b" }) |wt| {
        try dir.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ wt, "Cargo.toml" }), .data = manifest });
        try dir.writeFile(t.io, .{ .sub_path = try fs.path.join(a, &.{ wt, "src/lib.rs" }), .data = pure_src });
    }

    const countEntries = struct {
        fn run(io: Io, base: S, sub: S) !usize {
            var d = Io.Dir.openDirAbsolute(io, base, .{}) catch return 0;
            defer d.close(io);
            var sub_dir = d.openDir(io, sub, .{ .iterate = true }) catch return 0;
            defer sub_dir.close(io);
            var it = sub_dir.iterate();
            var n: usize = 0;
            while (try it.next(io)) |entry| {
                if (entry.kind == .file) n += 1;
            }
            return n;
        }
    }.run;

    var out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}", .{out.written()});

    const opt_a: BuildOptions = .{ .dir = wt_a, .tests = true, .goal = .build, .target = trial.host };
    const made_a = try make(a, t.io, store_home, &trial.lib, opt_a, trial.lease.pool, &out.writer);
    try t.expectEqual(0, made_a.status);
    try t.expectEqual(0, try runMade(a, t.io, made_a, .{ .build = opt_a, .quiet = true }, &.{}, &out.writer));
    const native_files_a = try countEntries(t.io, store_home, ".blaze/store/native-1");
    try t.expect(native_files_a >= 1);

    // Identical crate in WT-B routes to the exact same native-1 pack slot (no new slot file created).
    const opt_b: BuildOptions = .{ .dir = wt_b, .tests = true, .goal = .build, .target = trial.host };
    const made_b = try make(a, t.io, store_home, &trial.lib, opt_b, trial.lease.pool, &out.writer);
    try t.expectEqual(0, made_b.status);
    try t.expectEqual(0, try runMade(a, t.io, made_b, .{ .build = opt_b, .quiet = true }, &.{}, &out.writer));
    try t.expectEqual(native_files_a, try countEntries(t.io, store_home, ".blaze/store/native-1"));

    // Soundness: env!("CARGO_MANIFEST_DIR") in WT-B must return WT-B's own directory, never WT-A's.
    const env_src =
        \\pub fn add(a: i32, b: i32) -> i32 { a + b }
        \\#[test] fn manifest_dir_is_own_worktree() {
        \\    assert_eq!(add(20, 22), 42);
        \\    assert_eq!(file!(), "src/lib.rs");
        \\    let runtime_dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        \\    assert_eq!(env!("CARGO_MANIFEST_DIR"), runtime_dir.as_str());
        \\}
    ;
    for ([_]S{ "wt-a/src/lib.rs", "wt-b/src/lib.rs" }) |sub| {
        try dir.writeFile(t.io, .{ .sub_path = sub, .data = env_src });
    }
    const env_a = try make(a, t.io, store_home, &trial.lib, opt_a, trial.lease.pool, &out.writer);
    try t.expectEqual(0, env_a.status);
    try t.expectEqual(0, try runMade(a, t.io, env_a, .{ .build = opt_a, .quiet = true }, &.{}, &out.writer));
    const env_b = try make(a, t.io, store_home, &trial.lib, opt_b, trial.lease.pool, &out.writer);
    try t.expectEqual(0, env_b.status);
    try t.expectEqual(0, try runMade(a, t.io, env_b, .{ .build = opt_b, .quiet = true }, &.{}, &out.writer));

    // Soundness: diagnostics in WT-B report WT-B's path and never leak WT-A's path.
    try dir.writeFile(t.io, .{ .sub_path = "wt-b/src/lib.rs", .data = "pub fn broken() -> bool { 1u8 }\n" });
    out.clearRetainingCapacity();
    const broken_b = try make(a, t.io, store_home, &trial.lib, opt_b, trial.lease.pool, &out.writer);
    try t.expectEqual(1, broken_b.status);
    try t.expect(std.mem.find(u8, out.written(), "src/lib.rs") != null);
    try t.expect(std.mem.find(u8, out.written(), "wt-a") == null);
}

test "project.commands multi-target test and build release target arenas and preserve run modes" {
    if (comptime Target.host == null) return error.SkipZigTest;
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    if (os_fast.envVar("BLAZE_STD") == null) return error.SkipZigTest;
    defer @import("../rust/flow/drops/audit.zig").allow(.states);
    const t = testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: Arena = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{ "app/src/bin", "app/tests" }) |path_name| try tmp.dir.createDirPath(t.io, path_name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\version = "1.0.0"
        \\edition = "2024"
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data =
        \\pub fn mix(seed: u64) -> u64 {
        \\    let mut v = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        \\    v ^= v >> 17;
        \\    v.wrapping_mul(0x9e37_79b9_7f4a_7c15)
        \\}
        \\#[test]
        \\fn lib_unit() {
        \\    assert_ne!(mix(1), mix(2));
        \\}
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/bin/helper.rs", .data =
        \\fn main() {
        \\    println!("helper:{}", app::mix(7));
        \\}
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/bin/other.rs", .data =
        \\fn main() {
        \\    println!("other:{}", app::mix(9));
        \\}
    });
    for (0..6) |i| {
        const sub = try fmt.allocPrint(a, "app/tests/t{d}.rs", .{i});
        const body = if (i == 0)
            \\use std::process::Command;
            \\#[test]
            \\fn t0_runs_helper_and_tmpdir() {
            \\    let tmp = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
            \\    std::fs::write(tmp.join("ok.txt"), "yes").unwrap();
            \\    assert_eq!(std::fs::read_to_string(tmp.join("ok.txt")).unwrap(), "yes");
            \\    let out = Command::new(env!("CARGO_BIN_EXE_helper")).output().unwrap();
            \\    assert!(out.status.success());
            \\    assert!(String::from_utf8(out.stdout).unwrap().starts_with("helper:"));
            \\}
        else
            try fmt.allocPrint(
                a,
                \\#[test]
                \\fn t{d}_uses_lib_and_tmpdir() {{
                \\    let tmp = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
                \\    std::fs::write(tmp.join("n.txt"), "{d}").unwrap();
                \\    assert_ne!(app::mix({d}), 0);
                \\}}
            ,
                .{ i, i, i + 10 },
            );
        try tmp.dir.writeFile(t.io, .{ .sub_path = sub, .data = body });
    }
    const dir = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var driver: Persistent = try .init(t.io);
    defer driver.deinit();
    try driver.loadTestLibrary(dir);
    driver.enter();
    defer driver.exit();

    // Persistent session: runTests with --list, --inventory, --why, stays=true, then repeat in the same session.
    var list_events: Io.Writer.Allocating = .init(a);
    var list_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n{s}\n", .{ list_out.written(), list_events.written() });
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .list = true, .events = &list_events.writer, .quiet = true },
        &.{},
        &list_out.writer,
    ));
    try t.expectEqual(7, std.mem.count(u8, list_events.written(), "\"listed\""));
    try t.expect(std.mem.find(u8, list_events.written(), "\"complete\":true") != null);

    var run_events: Io.Writer.Allocating = .init(a);
    var run_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n{s}\n", .{ run_out.written(), run_events.written() });
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .why = true, .events = &run_events.writer, .quiet = true },
        &.{},
        &run_out.writer,
    ));
    try t.expectEqual(7, std.mem.count(u8, run_events.written(), "\"outcome\":\"ok\""));

    // Second runTests in the same persistent session confirms the shared library survived `build_arena.deinit()`.
    var rerun_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{rerun_out.written()});
    try t.expectEqual(0, try runTests(
        t.io,
        .{ .build = .{ .dir = dir, .stays = true }, .rerun = true, .quiet = true },
        &.{},
        &rerun_out.writer,
    ));

    // Multi-binary build and --explain on a single binary both succeed.
    var build_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{build_out.written()});
    try t.expectEqual(0, try build(t.io, .{ .dir = dir, .stays = true }, &build_out.writer));
    try t.expect(std.mem.find(u8, build_out.written(), "helper") != null);
    try t.expect(std.mem.find(u8, build_out.written(), "other") != null);

    const explain_path = try fs.path.join(a, &.{ dir, "explain.txt" });
    var explain_out: Io.Writer.Allocating = .init(a);
    errdefer debug.print("{s}\n", .{explain_out.written()});
    try t.expectEqual(
        0,
        try build(
            t.io,
            .{ .dir = dir, .bins = &.{"helper"}, .explain = explain_path, .explain_only = "main", .stays = true },
            &explain_out.writer,
        ),
    );
    try t.expect((try Io.Dir.cwd().statFile(t.io, explain_path, .{})).size > 0);

    // Per-target arenas keep compilation output out of `make()`'s outer arena across targets.
    var single_arena: Arena = .init(t.allocator);
    defer single_arena.deinit();
    var multi_arena: Arena = .init(t.allocator);
    defer multi_arena.deinit();
    var m1_out: Io.Writer.Allocating = .init(a);
    var m6_out: Io.Writer.Allocating = .init(a);
    const one_made = try make(
        single_arena.allocator(),
        t.io,
        dir,
        testLibrary(),
        .{ .dir = dir, .tests = true, .bins = &.{"t1"}, .target = Target.host.? },
        driver.lease.pool,
        &m1_out.writer,
    );
    try t.expectEqual(0, one_made.status);
    try t.expectEqual(1, one_made.programs.len);
    const six_made = try make(
        multi_arena.allocator(),
        t.io,
        dir,
        testLibrary(),
        .{ .dir = dir, .tests = true, .target = Target.host.? },
        driver.lease.pool,
        &m6_out.writer,
    );
    try t.expectEqual(0, six_made.status);
    try t.expectEqual(9, six_made.programs.len);
    // Without per-target arenas, compiling 9 test binaries + helper in outer `a` would grow it by many MiB.
    try t.expect(multi_arena.capacity() < single_arena.capacity() + (16 << 20));
}

test "project.commands detachForRun shares package metadata across units and releases source arena" {
    const t = testing;
    const TargetMeta = @FieldType(project.Unit, "target");
    const unit_count = 24;
    var run_arena: Arena = .init(t.allocator);
    defer run_arena.deinit();
    const detached = blk: {
        var build_arena: Arena = .init(t.allocator);
        defer build_arena.deinit();
        const build_a = build_arena.allocator();
        const targets = try build_a.alloc(TargetMeta, unit_count);
        for (targets, 0..) |*dst, i| {
            dst.* = .{
                .name = try fmt.allocPrint(build_a, "t{d}", .{i}),
                .path = "",
                .kind = .@"test",
                .tests = if (i == 0) .own else .harness,
            };
        }
        const units = try build_a.alloc(project.Unit, unit_count);
        for (units, 0..) |*u, i| {
            u.* = .{
                .package = .{
                    .name = "pkg",
                    .version = "0.1.0",
                    .dir = try build_a.dupe(u8, "/tmp/pkg"),
                    .targets = targets,
                    .env = &.{.{ .name = "KEY", .value = "VAL" }},
                    .test_writes = .{ .root = "/tmp/pkg", .paths = &.{"/tmp/pkg/out"}, .project = false },
                },
                .target = targets[i],
                .crate_name = "",
                .root = "",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = true,
            };
        }
        const made: Made = .{
            .status = 0,
            .dir = try build_a.dupe(u8, "/tmp/pkg"),
            .programs = &.{"/tmp/pkg/target/blaze/deps/t1-test-tests"},
            .started = &.{"/tmp/pkg/target/blaze/helper"},
            .plan = .{ .units = units, .needed = &.{}, .built = &.{}, .ns = &.{}, .instructions = &.{} },
        };
        break :blk try detachForRun(run_arena.allocator(), made);
    };
    const plan = detached.plan.?;
    try t.expectEqual(unit_count, plan.units.len);
    for (plan.units[1..]) |u| {
        // Every unit in the same package shares the deduplicated target and env slices.
        try t.expectEqual(plan.units[0].package.targets.ptr, u.package.targets.ptr);
        try t.expectEqual(plan.units[0].package.env.ptr, u.package.env.ptr);
        try t.expectEqual(plan.units[0].package.test_writes.paths.ptr, u.package.test_writes.paths.ptr);
    }
    try t.expectEqualStrings("KEY", plan.units[0].package.env[0].name);
    try t.expectEqualStrings("VAL", plan.units[0].package.env[0].value);
    const own = try ownHarnesses(run_arena.allocator(), plan.units, "/tmp/pkg");
    try t.expectEqual(1, own.len);
    try t.expectEqualStrings("t0", own[0]);
}

test "project.commands profile.release check overrides control intrinsics and inherited overflow" {
    const host = Target.host orelse return error.SkipZigTest;
    const named = os_fast.envVar("BLAZE_STD");
    if (named == null and builtin.os.tag != .linux) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(t.io, try threads());
    defer lease.release();
    var lib = try Library.load(a, general, t.io, .to(host.triple()), lease.pool);
    defer lib.close();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const cases = [_]struct {
        dir: S,
        profile: S,
        prefix: S,
        want: S,
        overflows: bool,
    }{
        .{
            .dir = "default_speed",
            .profile = "",
            .prefix = "const=true,true rt=true,false",
            .want = "const=true,true rt=true,false pow=err\n",
            .overflows = true,
        },
        .{
            .dir = "no_overflow",
            .profile = "[profile.release]\noverflow-checks = false\n",
            .prefix = "const=true,true rt=false,false",
            .want = "const=true,true rt=false,false pow=ok(2808348672)\n",
            .overflows = false,
        },
        .{
            .dir = "with_debug",
            .profile = "[profile.release]\ndebug-assertions = true\n",
            .prefix = "const=true,true rt=true,true",
            .want = "const=true,true rt=true,true pow=err\n",
            .overflows = true,
        },
        .{
            .dir = "no_overflow_with_debug",
            .profile = "[profile.release]\noverflow-checks = false\ndebug-assertions = true\n",
            .prefix = "const=true,true rt=false,true",
            .want = "const=true,true rt=false,true pow=ok(2808348672)\n",
            .overflows = false,
        },
    };
    const main_rs =
        \\#![feature(core_intrinsics)]
        \\use std::{hint::black_box, io::Write};
        \\const ON: (bool, bool) = (core::intrinsics::overflow_checks(), core::intrinsics::ub_checks());
        \\fn main() {
        \\    let ov = core::intrinsics::overflow_checks();
        \\    let ub = core::intrinsics::ub_checks();
        \\    print!("const={},{} rt={},{}", ON.0, ON.1, ov, ub);
        \\    let _ = std::io::stdout().flush();
        \\    #[cfg(panic = "unwind")]
        \\    match std::panic::catch_unwind(|| black_box(1_000_000u32).pow(black_box(3))) {
        \\        Ok(v) => println!(" pow=ok({v})"),
        \\        Err(_) => println!(" pow=err"),
        \\    }
        \\    #[cfg(panic = "abort")]
        \\    {
        \\        let v = black_box(1_000_000u32).pow(black_box(3));
        \\        println!(" pow=ok({v})");
        \\    }
        \\}
    ;
    for (cases) |c| {
        const src_dir = try fmt.allocPrint(a, "{s}/src", .{c.dir});
        try tmp.dir.createDirPath(t.io, src_dir);
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "{s}/Cargo.toml", .{c.dir}),
            .data = try fmt.allocPrint(
                a,
                "[package]\nname = \"{s}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{s}",
                .{ c.dir, c.profile },
            ),
        });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fmt.allocPrint(a, "{s}/src/main.rs", .{c.dir}),
            .data = main_rs,
        });
        const pkg_dir = try tmp.dir.realPathFileAlloc(t.io, c.dir, a);
        const bin = try fs.path.join(a, &.{ pkg_dir, "bin" });
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        const made = try make(
            a,
            t.io,
            pkg_dir,
            &lib,
            .{ .dir = pkg_dir, .output = bin, .target = host, .goal = .speed },
            lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, made.status);
        const got = try process.run(a, t.io, .{ .argv = &.{bin} });
        // A Windows target has no unwinding yet, so an overflow panic aborts after flushing the prefix.
        if (builtin.os.tag == .windows and c.overflows) {
            try t.expect(got.term != .exited or got.term.exited != 0);
            try t.expectEqualStrings(c.prefix, got.stdout);
        } else {
            try t.expectEqual(process.Child.Term{ .exited = 0 }, got.term);
            try t.expectEqualStrings(c.want, got.stdout);
        }
    }
}

test "project.commands single-file build applies profile cfgs and isolates settled cache" {
    const host = Target.host orelse return error.SkipZigTest;
    const named = os_fast.envVar("BLAZE_STD");
    if (named == null and builtin.os.tag != .linux) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(t.io, try threads());
    defer lease.release();
    var lib = try Library.load(a, general, t.io, .to(host.triple()), lease.pool);
    defer lib.close();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "solo.rs",
        .data =
        \\#![feature(core_intrinsics, cfg_overflow_checks, cfg_ub_checks)]
        \\fn main() {
        \\    println!(
        \\        "cfg={},{},{} rt={},{}",
        \\        cfg!(overflow_checks),
        \\        cfg!(debug_assertions),
        \\        cfg!(ub_checks),
        \\        core::intrinsics::overflow_checks(),
        \\        core::intrinsics::ub_checks(),
        \\    );
        \\}
        \\
        ,
    });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const file = try fs.path.join(a, &.{ dir, "solo.rs" });
    for ([_]struct { goal: native.Goal, out: S, want: S }{
        .{ .goal = .build, .out = "bin_build", .want = "cfg=true,true,true rt=true,true\n" },
        .{ .goal = .speed, .out = "bin_speed", .want = "cfg=true,false,false rt=true,false\n" },
        .{ .goal = .size, .out = "bin_size", .want = "cfg=true,false,false rt=true,false\n" },
    }) |c| {
        const bin = try fs.path.join(a, &.{ dir, c.out });
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        const made = try make(
            a,
            t.io,
            dir,
            &lib,
            .{ .dir = file, .output = bin, .target = host, .goal = c.goal },
            lease.pool,
            &out.writer,
        );
        try t.expectEqual(0, made.status);
        const got = try process.run(a, t.io, .{ .argv = &.{bin} });
        try t.expectEqual(process.Child.Term{ .exited = 0 }, got.term);
        try t.expectEqualStrings(c.want, got.stdout);
    }
    const id_build = try (BuildOptions{ .dir = file, .goal = .build }).identity(a, host);
    const id_speed = try (BuildOptions{ .dir = file, .goal = .speed }).identity(a, host);
    const id_size = try (BuildOptions{ .dir = file, .goal = .size }).identity(a, host);
    const id_test = try (BuildOptions{ .dir = file, .goal = .build, .tests = true }).identity(a, host);
    const identities = [_]S{ id_build, id_speed, id_size, id_test };
    for (identities, 0..) |lhs, i| {
        for (identities[i + 1 ..]) |rhs| try t.expect(!std.mem.eql(u8, lhs, rhs));
    }
    var cache: graph.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    var opt_build: project.Options = .{ .dir = dir, .file = "solo.rs", .backing = t.allocator, .goal = .targets };
    opt_build.graph.profile = .dev;
    var opt_speed = opt_build;
    opt_speed.graph.profile = .optimized;
    var opt_test = opt_build;
    opt_test.graph.testing = true;
    const ready_build = try project.Ready.of(a, &cache, null, opt_build);
    const ready_speed = try project.Ready.of(a, &cache, null, opt_speed);
    const ready_test = try project.Ready.of(a, &cache, null, opt_test);
    try t.expect(!std.mem.eql(u8, &ready_build.keys[0], &ready_speed.keys[0]));
    try t.expect(!std.mem.eql(u8, &ready_build.keys[0], &ready_test.keys[0]));
    try t.expect(!std.mem.eql(u8, &ready_speed.keys[0], &ready_test.keys[0]));
    var witness_build: files.Witness = .{ .a = a, .io = t.io };
    var opened_build = try ready_build.open(a, null, t.io, opt_build, &witness_build);
    opened_build.release();
    var witness_speed: files.Witness = .{ .a = a, .io = t.io };
    var opened_speed = try ready_speed.open(a, null, t.io, opt_speed, &witness_speed);
    opened_speed.release();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "solo_out", .data = "build-bin" });
    const prog = try fs.path.join(a, &.{ dir, "solo_out" });
    var rec_build = Settled.of(t.io, dir, @splat(1), @splat(2), &ready_build, dir, "solo.rs", id_build);
    var rec_speed = Settled.of(t.io, dir, @splat(1), @splat(2), &ready_speed, dir, "solo.rs", id_speed);
    const rec_size = Settled.of(t.io, dir, @splat(1), @splat(2), &ready_speed, dir, "solo.rs", id_size);
    const rec_test = Settled.of(t.io, dir, @splat(1), @splat(2), &ready_test, dir, "solo.rs", id_test);
    const keys = [_][32]u8{ rec_build.key, rec_speed.key, rec_size.key, rec_test.key };
    for (keys, 0..) |lhs, i| {
        for (keys[i + 1 ..]) |rhs| try t.expect(!std.mem.eql(u8, &lhs, &rhs));
    }
    try rec_build.keep(a, .{}, &witness_build, &.{}, .{ .made = &.{prog} });
    try t.expectEqual(.yes, try rec_build.holds(a, dir, ready_build.reader(t.io), .{}));
    try t.expectEqual(.no, try rec_speed.holds(a, dir, ready_speed.reader(t.io), .{}));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "solo_out", .data = "speed-bin-different-len" });
    try rec_speed.keep(a, .{}, &witness_speed, &.{}, .{ .made = &.{prog} });
    try t.expectEqual(.yes, try rec_speed.holds(a, dir, ready_speed.reader(t.io), .{}));
    switch (try rec_build.holds(a, dir, ready_build.reader(t.io), .{})) {
        .edited => |cmp| try t.expectEqual(@as(usize, 0), cmp.edited.count()),
        else => return error.ExpectedEdited,
    }
}

test "project.commands checkedProgram reports linked after resolving bare #[link]" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const host = Target.host orelse return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    if ((try @import("sonames.zig").find(a, t.io, "z", false, &.{})) == null) return error.SkipZigTest;
    const lease = try pool.acquirePool(t.io, try threads());
    defer lease.release();
    var lib = try Library.load(a, general, t.io, .to(host.triple()), lease.pool);
    defer lib.close();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "linked.rs",
        .data =
        \\#[link(name = "z")]
        \\unsafe extern "C" {
        \\    fn zlibVersion() -> *const u8;
        \\}
        \\fn main() {
        \\    let _ = unsafe { zlibVersion() };
        \\}
        \\
        ,
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "pure.rs", .data = "fn main() {}\n" });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]struct { name: S, want_linked: bool }{
        .{ .name = "linked.rs", .want_linked = true },
        .{ .name = "pure.rs", .want_linked = false },
    }) |case| {
        const file = try fs.path.join(a, &.{ dir, case.name });
        var out: Io.Writer.Allocating = .init(a);
        errdefer debug.print("{s}", .{out.written()});
        var loaded = try load(
            a,
            t.io,
            &lib,
            file,
            host,
            lease.pool,
            &out.writer,
            .{ .from = .fresh, .depth = .graph },
        );
        defer loaded.package.release();
        try t.expectEqual(@as(u8, 0), loaded.report.status());
        const root = loaded.package.plan.built[loaded.package.plan.built.len - 1].?;
        const built = try checkedProgram(
            a,
            t.io,
            dir,
            host,
            loaded.db,
            root,
            lease.pool,
            &out.writer,
            null,
            null,
            null,
            false,
            .{ .goal = .build },
            null,
            null,
            null,
            null,
            null,
        );
        try t.expect(built != null);
        try t.expectEqual(case.want_linked, built.?.linked);
    }
}
