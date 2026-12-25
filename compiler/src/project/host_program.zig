//! Compiles the program of a build script with this compiler. It runs nothing: host/ starts what is made here,
//! confined.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const cache = @import("../rust/host/cache.zig");
const session = @import("../rust/session.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const Unit = @import("../rust/package/mod.zig").Unit;
const files = @import("files.zig");
const commands = @import("commands.zig");
const Library = @import("library.zig").Library;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const Io = std.Io;
const Dir = Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const mem = std.mem;

pub const Compiler = struct {
    io: Io,
    library: *const Library,
    /// Keeps the machine code of functions from one program to the next.
    code: S,
    /// They hold the outputs of the scripts that ran before.
    stored: []const S,
    workers: ?*WorkPool,

    /// Raise it when a program that is already stored may do something wrong, so
    /// that every script is compiled again. A script's meaning does not depend on
    /// this compiler, so its own build is not an input: naming it here would
    /// compile every script again after each edit.
    const version = "native-program-v3";

    /// What changes the meaning of a program besides its own source.
    pub fn digest(a: A) ![32]u8 {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, version);
        cache.add(&h, try session.pinned(a));
        return cache.finish(&h);
    }

    /// Writes the program of unit `index` to `to`: a script, or for a macro crate the program that runs its macros,
    /// with its source beside it. Null, or why there is none. `scripts` and `macros` are what its libraries need.
    /// `seen` gets the files that a script is made of.
    pub fn compile(
        c: Compiler,
        a: A,
        units: []const Unit,
        index: usize,
        scripts: []const ?host.Output,
        macros: *const host.expander.Macros,
        seen: ?*files.Reader.Seen,
        to: S,
    ) !?S {
        if (units[index].target.kind == .proc_macro) {
            const crate = try c.resolved(a, units, index, scripts, macros, null);
            const list = try host.macros.listed(a, crate.plan.built[index].?);
            const all = try host.macros.programUnits(a, c.io, units, index, list, std.fs.path.dirname(to).?);
            return c.linked(a, try c.resolved(a, all, all.len - 1, scripts, macros, null), all.len - 1, to);
        }
        return c.linked(a, try c.resolved(a, units, index, scripts, macros, seen), index, to);
    }

    /// What `resolved` makes of a program. Its macros have given all they give by then.
    pub const Resolved = struct { plan: *session.Plan, front: *session.Session };

    pub fn resolved(
        c: Compiler,
        a: A,
        units: []const Unit,
        index: usize,
        scripts: []const ?host.Output,
        macros: *const host.expander.Macros,
        seen: ?*files.Reader.Seen,
    ) !Resolved {
        const plan = try a.create(session.Plan);
        plan.* = try .init(a, units, &.{index});
        plan.scripts = scripts;
        plan.macros = macros;
        const reaches = try a.alloc(files.Reach, plan.units.len);
        for (plan.units, plan.needed, reaches) |unit, needed, *to| to.* = if (!needed) .{} else .{
            .dirs = try mem.concat(
                a,
                S,
                &.{
                    &.{try Dir.cwd().realPathFileAlloc(c.io, unit.package.dir, a)},
                    try host.modules.beside(a, c.io, unit),
                },
            ),
            .workspace = unit.package.workspace,
            .foreseen = true,
        };
        const front = try a.create(session.Session);
        front.* = try c.library.program(a, std.heap.smp_allocator);
        errdefer front.lane.deinit();
        _ = try files.build(plan, front, .{ .io = c.io, .roots = c.stored, .units = reaches, .seen = seen }, c.workers);
        // Never link or remember a refusal for a host program built from partial inputs.
        if (macros.given) |given| try given.requireComplete();
        return .{ .plan = plan, .front = front };
    }

    /// Null, or why there is no program.
    pub fn linked(c: Compiler, a: A, r: Resolved, index: usize, to: S) !?S {
        for (r.plan.built) |built| if (built) |crate| if (try rejected(a, crate)) |why| return why;
        const db = try a.create(session.Database);
        db.* = try r.front.queries(if (c.workers) |p| @intCast(p.threadCount()) else 1);
        var why = Io.Writer.Allocating.init(a);
        const made = try commands.program(
            a,
            c.io,
            c.code,
            commands.checked,
            db,
            r.plan.built[index].?,
            c.workers,
            &why.writer,
            null,
            null,
        ) orelse return why.written();
        try made.image.?.write(a, c.io, to, made.product.entry, r.plan.units[index].crate_name);
        return null;
    }
};

/// What a `compile_error!` of the crate says. No body needs to reach it, so nothing else would stop the program.
fn rejected(a: A, crate: *const Crate) !?S {
    for (crate.faults()) |fault| {
        if (fault.code != .compile_error) continue;
        var words = mem.tokenizeAny(u8, fault.text, " \r\n\t");
        var out = Io.Writer.Allocating.init(a);
        const w = &out.writer;
        try w.print("not built: `{s}`: compile_error:", .{crate.options.name});
        // The message can have many lines, and `causes` reads one cause from each.
        while (words.next()) |word| try w.print(" {s}", .{word});
        if (try crate.find(fault.place, @backingInt(fault.token))) |at| {
            try w.print(" at {s}:{d}", .{ at.file, at.line() });
        }
        return out.written();
    }
    return null;
}

pub const Cause = struct {
    name: S,
    /// The first function that it stops, with its file and line. Empty where the reason has none.
    at: S = "",

    pub fn format(c: Cause, w: *Io.Writer) Io.Writer.Error!void {
        try w.writeAll(c.name);
        if (c.at.len != 0) try w.print(" at {s}", .{c.at});
    }
};

/// The causes in what `Compiler.compile` answers.
pub fn causes(a: A, why: S) ![]const Cause {
    var out: std.ArrayList(Cause) = .empty;
    var lines = mem.tokenizeScalar(u8, why, '\n');
    const head = lines.next() orelse return error.NoReason;
    while (lines.next()) |line| {
        if (line[0] != ' ') {
            const count = mem.findScalar(u8, line, ' ') orelse return error.NoReason;
            try out.append(a, .{ .name = line[count + 1 ..] });
        } else if (out.items.len == 0) return error.NoReason else {
            const last = &out.items[out.items.len - 1];
            if (last.at.len == 0) last.at = mem.trim(u8, line, " ");
        }
    }
    if (out.items.len == 0) {
        const at = mem.find(u8, head, "`: ") orelse return error.NoReason;
        try out.append(a, .{ .name = head[at + 3 ..] });
    }
    return out.items;
}

test "project.host_program every refusal has a cause" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectEqualDeep(
        @as([]const Cause, &.{ .{ .name = "GapA", .at = "f  a.rs:1" }, .{ .name = "blocked by flow: B", .at = "g" } }),
        try causes(
            a,
            "not built: `x` cannot be built yet.\n2 GapA\n    f  a.rs:1\n    h\n1 blocked by flow: B\n    g\n",
        ),
    );
    try t.expectEqualDeep(@as([]const Cause, &.{.{ .name = "GapC" }}), try causes(a, "not built: `x`: GapC\n"));
    try t.expectError(error.NoReason, causes(a, ""));
}

test "project.host_program a compile_error of the crate stops its program" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fixture = struct {
        fn read(_: A, file: S) !S {
            return if (mem.eql(u8, file, "build.rs"))
                \\#[rustc_builtin_macro(compile_error)] macro_rules! compile_error { () => {} }
                \\#[cfg(not(feature = "a"))]
                \\compile_error!("choose\n  a feature");
                \\fn main() {}
            else
                error.FileNotFound;
        }
    };
    var unit: Unit = .{
        .package = .{ .dir = "x", .name = "x", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = "build.rs",
        .crate_name = "build_script_build",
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
    for ([_]bool{ false, true }) |on| {
        if (on) unit.features = &.{"a"};
        var plan = try session.Plan.init(a, &.{unit}, &.{0});
        var front = try session.Session.init(a, &.{});
        while (try plan.next(&front, Fixture.read)) |_| {}
        const why = try rejected(a, plan.built[0].?);
        if (on) {
            try t.expectEqual(null, why);
            continue;
        }
        try t.expectEqualStrings(
            "not built: `build_script_build`: compile_error: choose a feature at build.rs:3",
            why.?,
        );
        try t.expectEqualStrings("compile_error: choose a feature at build.rs:3", (try causes(a, why.?))[0].name);
    }
}
