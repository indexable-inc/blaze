//! What the driver and its worker say to each other: what a run may use, and how it ended.
const std = @import("std");
const fmt = std.fmt;
const mem = std.mem;
const assert = std.debug.assert;
const testing = std.testing;
const debug = std.debug;

/// How a worker ends. `worker.c` has the same names and numbers.
pub const Status = enum(u8) {
    done = 0,
    arguments = 64,
    preparation = 65,
    directory = 66,
    confinement = 67,
    variable = 68,
    image = 69,
    entry = 70,
    supervisor = 71,
    failed = 72,
    clock = 73,
    memory = 74,
    busy = 75,
    processes = 76,
    tool_killed = 77,
    processor = 78,
    file_size = 79,

    /// A worker that a signal ended is a supervisor that failed. Null for a number that no worker ends with.
    pub fn of(term: std.process.Child.Term) ?Status {
        return if (term == .exited) std.enums.fromInt(Status, term.exited) else .supervisor;
    }
};

/// What one run may use. No answer depends on them, and none of a run that met one is stored: so they are in no key.
pub const Limits = struct {
    /// Of the processor, of a program and of each that it starts.
    cpu_s: u64,
    /// Of one written file.
    file_bytes: u64 = 64 << 20,
    /// Accumulated idle time. A loaded machine can leave a run idle even when it has work to do.
    wall_s: u64,
    /// Elapsed time, including time spent working.
    all_s: u64,
    /// Resident. A run that holds less, but more than it waited for, is ended too once the machine has no more ready.
    memory_bytes: u64 = 1 << 30,
    /// Living processes of the run.
    processes: u64 = 16,

    /// The most that a worker takes as `processes`.
    pub const processes_max: u64 = 1024;
    /// The largest tool measured on 8 cores took 1504 MiB. On the first C++ link Zig compiles its C++ library
    /// in one process per core. Compiling SQLite in one file took 859 MiB.
    const awaited_bytes_max: u64 = 2 << 30;
    /// What the machine keeps for the person's own programs, unless an eighth of it is less.
    const spare_bytes_max: u64 = 4 << 30;

    comptime {
        for ([_]Limits{ library, program, builder, macros, tool }) |l| assert(l.alone().valid());
        assert(awaited_bytes_max > 0);
        assert(awaited_bytes_max <= tool.memory_bytes);
    }

    pub const library: Limits = .{ .cpu_s = 5, .wall_s = 5, .all_s = 900, .memory_bytes = 256 << 20 };
    /// Generators such as those of cranelift need tens of seconds of the processor, and a script that builds a compiler
    /// from C++ waits for its tools for half an hour. One that parses a large crate with syn took 622 MiB.
    pub const program: Limits = .{ .cpu_s = 120, .wall_s = 180, .all_s = 3600 };
    /// A program with tools may build a library and run its tests: libsodium had passed 54 of its 77 after 120 s.
    /// Parallel builds (`NUM_JOBS` up to 8) may run a build driver, subshells, and tool shims concurrently.
    pub const builder: Limits = .{ .cpu_s = 600, .wall_s = 180, .all_s = 3600, .processes = 64 };
    /// wasm_bindgen takes 231 MB for web-sys as leptos has it, the most of the crates that were measured.
    pub const macros: Limits = .{ .cpu_s = 120, .wall_s = 180, .all_s = 3600, .memory_bytes = 512 << 20 };
    /// Has room for one large source file, and for Zig's parallel C/C++ runtime compiles on many-core machines.
    pub const tool: Limits = .{
        .cpu_s = 600,
        .file_bytes = 1 << 30,
        .wall_s = 600,
        .all_s = 600,
        .memory_bytes = 4 << 30,
        .processes = 256,
    };

    /// Each share fits in an eighth of the machine so even a tool with a large limit waits for at most a quarter.
    pub fn bounds(l: Limits, all_bytes: u64) Bounds {
        const eighth = all_bytes / 8;
        return .{
            .limits = l,
            .awaited_bytes = @min(l.memory_bytes, awaited_bytes_max, eighth),
            .spare_bytes = @min(spare_bytes_max, eighth),
        };
    }

    /// For a check of the worker itself: it waits for its whole limit and keeps nothing for other programs.
    pub fn alone(l: Limits) Bounds {
        return .{ .limits = l, .awaited_bytes = l.memory_bytes, .spare_bytes = 0 };
    }
};

/// The worker's first argument is these numbers, in the order of `names`. `bounded` in `worker.c` reads them too.
pub const Bounds = struct {
    limits: Limits,
    /// What has to be ready before the run starts, beside what the machine keeps for other programs. A run that holds
    /// more than `awaited_bytes` ends as busy once nothing is ready beside `spare_bytes`.
    awaited_bytes: u64,
    spare_bytes: u64,

    const names = std.meta.fieldNames(Limits) ++ .{ "awaited_bytes", "spare_bytes" };

    fn at(b: *Bounds, comptime name: []const u8) *u64 {
        return if (@hasField(Limits, name)) &@field(b.limits, name) else &@field(b, name);
    }

    pub fn valid(b: Bounds) bool {
        const l = b.limits;
        return l.processes >= 1 and l.processes <= Limits.processes_max and b.awaited_bytes <= l.memory_bytes;
    }

    pub fn text(b: Bounds, a: mem.Allocator) ![:0]const u8 {
        assert(b.valid());
        var given = b;
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        inline for (names, 0..) |name, i| {
            if (i != 0) try out.writer.writeByte(',');
            try out.writer.print("{d}", .{given.at(name).*});
        }
        return out.toOwnedSliceSentinel(0);
    }

    /// Null for anything but eight numbers that `valid` accepts.
    pub fn parse(given: []const u8) ?Bounds {
        var b: Bounds = undefined;
        var parts = mem.splitScalar(u8, given, ',');
        inline for (names) |name| {
            b.at(name).* = fmt.parseInt(u64, parts.next() orelse return null, 10) catch return null;
        }
        return if (parts.next() == null and b.valid()) b else null;
    }

    /// The limit that ended a run, with its size, or that the machine had no room. Null when neither did.
    pub fn met(b: Bounds, a: mem.Allocator, term: std.process.Child.Term) !?[]const u8 {
        const l = b.limits;
        return switch (Status.of(term) orelse return null) {
            .clock => try fmt.allocPrint(a, "the limit of {d} s without work, or {d} s of the clock", .{
                l.wall_s,
                l.all_s,
            }),
            .memory => try fmt.allocPrint(a, "the limit of {d} MiB of memory", .{l.memory_bytes >> 20}),
            .busy => try b.busy(a),
            .processes => try fmt.allocPrint(a, "the limit of {d} processes", .{l.processes}),
            .processor => try fmt.allocPrint(a, "the limit of {d} s of the processor", .{l.cpu_s}),
            .file_size => try fmt.allocPrint(a, "the limit of {d} MiB for one file", .{l.file_bytes >> 20}),
            .done, .arguments, .preparation, .directory, .confinement, .variable, .image, .entry => null,
            .supervisor, .failed, .tool_killed => null,
        };
    }

    fn busy(b: Bounds, a: mem.Allocator) ![]const u8 {
        const ready_bytes = @as(u128, b.awaited_bytes) + b.spare_bytes;
        const ready_mib = std.math.divCeil(u128, ready_bytes, 1 << 20) catch unreachable;
        const spare_mib = std.math.divCeil(u64, b.spare_bytes, 1 << 20) catch unreachable;
        const start =
            "this machine had no room for more processes or memory; a run like this starts once {d} MiB are " ++
            "ready, {d} of them for other programs";
        if (b.awaited_bytes == b.limits.memory_bytes) {
            return fmt.allocPrint(a, start, .{ ready_mib, spare_mib });
        }
        return fmt.allocPrint(a, start ++ ", and takes more than {d} MiB only while more is ready", .{
            ready_mib,
            spare_mib,
            std.math.divCeil(u64, b.awaited_bytes, 1 << 20) catch unreachable,
        });
    }
};

/// The options that a worker knows, in front of the roots.
const options = [_][]const u8{ "+exec", "+exec-read", "+home", "+library", "+stdin", "+tool", "+tools" };

/// What a worker reads, and how it ends. Each worker holds this text, and says it when it cannot read its limits.
/// A store keeps workers by it, so a driver never starts one that reads something else. The text does not say in which
/// unit a number is, nor what follows an option: a change of those has to change the number in front. The new line ends
/// it, so that no text begins with another one.
pub const protocol = blk: {
    var all: []const u8 = "blaze-host-worker 1 reads";
    for (Bounds.names ++ options) |name| all = all ++ " " ++ name;
    all = all ++ " and ends with";
    for (std.enums.values(Status)) |status| {
        all = all ++ fmt.comptimePrint(" {t}={d}", .{ status, @backingInt(status) });
    }
    break :blk all ++ "\n";
};

test "rust.host.bounds a machine with little memory keeps less of it for other programs" {
    const mb = 1 << 20;
    const gb = 1 << 30;
    // MemTotal on a laptop sold with 8 GB.
    const laptop = 7_094_124 * 1024;
    for ([_]struct { limits: Limits, all_bytes: u64, awaited_bytes: u64, spare_bytes: u64 }{
        .{ .limits = .tool, .all_bytes = 64 * gb, .awaited_bytes = 2 * gb, .spare_bytes = 4 * gb },
        .{ .limits = .tool, .all_bytes = 32 * gb, .awaited_bytes = 2 * gb, .spare_bytes = 4 * gb },
        .{ .limits = .tool, .all_bytes = 16 * gb, .awaited_bytes = 2 * gb, .spare_bytes = 2 * gb },
        .{ .limits = .tool, .all_bytes = 8 * gb, .awaited_bytes = 1 * gb, .spare_bytes = 1 * gb },
        .{ .limits = .tool, .all_bytes = laptop, .awaited_bytes = laptop / 8, .spare_bytes = laptop / 8 },
        .{ .limits = .tool, .all_bytes = 4 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 512 * mb },
        .{ .limits = .builder, .all_bytes = 8 * gb, .awaited_bytes = 1 * gb, .spare_bytes = 1 * gb },
        .{ .limits = .builder, .all_bytes = 4 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 512 * mb },
        .{ .limits = .macros, .all_bytes = 64 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 4 * gb },
        .{ .limits = .macros, .all_bytes = 32 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 4 * gb },
        .{ .limits = .macros, .all_bytes = 16 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 2 * gb },
        .{ .limits = .macros, .all_bytes = 8 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 1 * gb },
        .{ .limits = .macros, .all_bytes = laptop, .awaited_bytes = 512 * mb, .spare_bytes = laptop / 8 },
        .{ .limits = .macros, .all_bytes = 4 * gb, .awaited_bytes = 512 * mb, .spare_bytes = 512 * mb },
        .{ .limits = .macros, .all_bytes = 2 * gb, .awaited_bytes = 256 * mb, .spare_bytes = 256 * mb },
    }) |case| {
        errdefer debug.print("{d} of {d}\n", .{ case.limits.memory_bytes, case.all_bytes });
        const bounds = case.limits.bounds(case.all_bytes);
        try testing.expect(bounds.valid());
        try testing.expectEqual(case.awaited_bytes, bounds.awaited_bytes);
        try testing.expectEqual(case.spare_bytes, bounds.spare_bytes);
    }
}

test "rust.host.bounds no run waits for more than its limit beside the reserve, or a quarter of the machine" {
    const mb = 1 << 20;
    const gb = 1 << 30;
    // Odd steps include sizes that do not divide evenly into eighths.
    var all_bytes: u64 = 0;
    while (all_bytes <= 130 * gb) : (all_bytes += 61 * mb + 4099) {
        const reserve_bytes = @min(4 * gb, all_bytes / 8);
        var limits: Limits = .tool;
        limits.memory_bytes = 0;
        while (limits.memory_bytes <= 9 * gb) : (limits.memory_bytes += 127 * mb + 13) {
            errdefer debug.print("{d} of {d}\n", .{ limits.memory_bytes, all_bytes });
            const bounds = limits.bounds(all_bytes);
            try testing.expect(bounds.valid());
            const ready_bytes = bounds.awaited_bytes + bounds.spare_bytes;
            try testing.expect(ready_bytes <= @min(limits.memory_bytes + reserve_bytes, all_bytes / 4));
        }
    }
}

test "rust.host.bounds a worker reads what the driver wrote" {
    const bounds: Bounds = .{
        .limits = .{ .cpu_s = 1, .file_bytes = 2, .wall_s = 3, .all_s = 4, .memory_bytes = 8, .processes = 6 },
        .awaited_bytes = 7,
        .spare_bytes = 5,
    };
    const text = try bounds.text(testing.allocator);
    defer testing.allocator.free(text);
    try testing.expectEqualStrings("1,2,3,4,8,6,7,5", text);
    try testing.expectEqual(bounds, Bounds.parse(text));
    for ([_][]const u8{
        "",                "1,1,1,1,1,16,1",     "1,1,1,1,1,16,1,1,1", "1,1,1,1,1,x,1,1",
        "1,1,1,1,1,0,1,1", "1,1,1,1,1,1025,1,1", "1,1,1,1,1,16,2,1",
    }) |bad| try testing.expectEqual(null, Bounds.parse(bad));
}

test "rust.host.bounds worker.c has the same numbers, and reads the bounds in the same order" {
    const source = @embedFile("worker.c");
    var code: [source.len]u8 = undefined;
    var n: usize = 0;
    for (source) |c| {
        if (std.ascii.isWhitespace(c)) continue;
        code[n] = c;
        n += 1;
    }
    const all = code[0..n];
    _, var rest = mem.cut(u8, all, "staticintbounded(") orelse return error.TestUnexpectedResult;
    inline for (Bounds.names) |name| {
        const reads = "&b->" ++ name ++ ",";
        const at = mem.find(u8, rest, "&b->") orelse return error.TestUnexpectedResult;
        try testing.expect(mem.startsWith(u8, rest[at..], reads));
        rest = rest[at + reads.len ..];
    }
    try testing.expect(mem.startsWith(u8, rest, fmt.comptimePrint("&end)=={d}&&", .{Bounds.names.len})));
    inline for (comptime std.enums.values(Status)) |status| {
        var upper: [32]u8 = undefined;
        const name = std.ascii.upperString(&upper, @tagName(status));
        var line: [48]u8 = undefined;
        const says = try fmt.bufPrint(&line, "{s}={d},", .{ name, @backingInt(status) });
        errdefer debug.print("{s}\n", .{says});
        try testing.expectEqual(1, mem.count(u8, all, says));
    }
    try testing.expectEqual(1, mem.count(u8, all, fmt.comptimePrint("MAX_PROCESSES={d}}}", .{Limits.processes_max})));
}

test "rust.host.bounds the macOS worker advertises the driver's protocol" {
    _, const rest = mem.cut(u8, @embedFile("worker.c"), "protocol[]") orelse return error.TestUnexpectedResult;
    const declaration, _ = mem.cutScalar(u8, rest, ';') orelse return error.TestUnexpectedResult;
    var parts = mem.splitScalar(u8, declaration, '"');
    var marker: std.Io.Writer.Allocating = .init(testing.allocator);
    defer marker.deinit();
    while (parts.next() != null) try marker.writer.writeAll(parts.next() orelse break);
    const text = mem.cutSuffix(u8, marker.written(), "\\n") orelse return error.TestUnexpectedResult;
    try testing.expectEqualStrings(protocol[0 .. protocol.len - 1], text);
}

test "rust.host.bounds the protocol has every option that a worker knows" {
    for ([_][]const u8{ @embedFile("worker.c"), @embedFile("linux_worker.zig") }) |all| {
        var seen: [options.len]bool = @splat(false);
        var lines = mem.splitScalar(u8, all, '\n');
        while (lines.next()) |line| {
            if (mem.startsWith(u8, line, "test ")) break;
            if (mem.startsWith(u8, mem.trimStart(u8, line, &std.ascii.whitespace), "//")) continue;
            var literals = mem.splitScalar(u8, line, '"');
            while (literals.next() != null) {
                const literal = literals.next() orelse break;
                if (!mem.startsWith(u8, literal, "+")) continue;
                const known = for (options, &seen) |option, *yes| {
                    if (mem.eql(u8, option, literal)) break yes;
                } else {
                    debug.print("{s}\n", .{literal});
                    return error.TestUnexpectedResult;
                };
                known.* = true;
            }
        }
        try testing.expectEqual(@as([options.len]bool, @splat(true)), seen);
    }
}

test "rust.host.bounds a run that met one is told which" {
    const tool = Limits.tool.bounds(4 << 30);
    const script = Limits.builder.bounds(8 << 30);
    for ([_]struct { Bounds, Status, ?[]const u8 }{
        .{
            Limits.tool.bounds(7_094_124 * 1024),
            .busy,
            "this machine had no room for more processes or memory; a run like this starts once 1732 MiB are ready, " ++
                "866 of them for other programs, and takes more than 866 MiB only while more is ready",
        },
        .{ tool, .done, null },
        .{ tool, .clock, "the limit of 600 s without work, or 600 s of the clock" },
        .{ tool, .memory, "the limit of 4096 MiB of memory" },
        .{
            tool,
            .busy,
            "this machine had no room for more processes or memory; a run like this starts once 1024 MiB are ready, " ++
                "512 of them for other programs, and takes more than 512 MiB only while more is ready",
        },
        .{
            script,
            .busy,
            "this machine had no room for more processes or memory; a run like this starts once 2048 MiB are ready, " ++
                "1024 of them for other programs",
        },
        .{ tool, .processes, "the limit of 256 processes" },
        .{ tool, .processor, "the limit of 600 s of the processor" },
        .{ tool, .file_size, "the limit of 1024 MiB for one file" },
    }) |case| {
        const bounds, const status, const expected = case;
        const said = try bounds.met(testing.allocator, .{ .exited = @backingInt(status) });
        defer if (said) |text| testing.allocator.free(text);
        try testing.expectEqualDeep(expected, said);
    }
}
