//! What the driver tells a worker of one run, and what the worker answers. worker.c has both too: `parse_limits` reads
//! the same text, and its statuses are these.
const std = @import("std");
const Allocator = std.mem.Allocator;
const S = []const u8;
const fmt = std.fmt;

/// How a worker ends, as in worker.c. `Runner.ended` has the error of each.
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

    /// One that a signal ended did not see its guest to the end.
    pub fn of(term: std.process.Child.Term) Status {
        return switch (term) {
            .exited => |code| std.enums.fromInt(Status, code) orelse .failed,
            else => .supervisor,
        };
    }
};

/// What one run may use. No answer depends on them, and none of a run that met one is stored: so they are in no key.
pub const Limits = struct {
    /// Seconds of the processor, of a program and of each that it starts.
    cpu_s: u64,
    /// Bytes of one written file.
    file_bytes: u64 = 64 << 20,
    /// Seconds in which neither the program nor a tool worked, and seconds of the clock in all. They only end a run
    /// that waits for ever: on a loaded Mac, a build with 30 s of work took more than 180.
    wall_s: u64,
    all_s: u64,
    /// Resident bytes, of a program with all that it starts.
    memory_bytes: u64 = 256 << 20,
    /// The worker starts the run when the machine has so many bytes ready, beside what the person's own programs keep.
    takes_bytes: u64 = 256 << 20,

    pub const library: Limits = .{ .cpu_s = 5, .wall_s = 5, .all_s = 900 };
    /// Generators such as those of cranelift need tens of seconds of the processor, and a script that builds a compiler
    /// from C++ waits for its tools for half an hour.
    pub const program: Limits = .{ .cpu_s = 120, .wall_s = 180, .all_s = 3600 };
    /// A program with tools may build a library and run its tests: libsodium had passed 54 of its 77 after 120 s.
    pub const builder: Limits = .{ .cpu_s = 600, .wall_s = 180, .all_s = 3600 };
    /// wasm_bindgen takes 231 MB for web-sys as leptos has it, the most of the crates that were measured. A run waits
    /// for all of the limit, which is little enough for any machine.
    pub const macros: Limits = .{
        .cpu_s = 120,
        .wall_s = 180,
        .all_s = 3600,
        .memory_bytes = 512 << 20,
        .takes_bytes = 512 << 20,
    };
    /// The limit has room for one large source file. The first C++ program that a script links takes 1504 MiB, the
    /// most that was measured, because Zig then compiles its C++ library. All of SQLite in one file takes 859.
    pub const tool: Limits = .{
        .cpu_s = 600,
        .file_bytes = 1 << 30,
        .wall_s = 600,
        .all_s = 600,
        .memory_bytes = 4 << 30,
        .takes_bytes = 3 << 29,
    };

    comptime {
        for ([_]Limits{ library, program, builder, macros, tool }) |l| {
            std.debug.assert(l.takes_bytes <= l.memory_bytes);
        }
    }

    const names = std.meta.fieldNames(Limits);

    /// `text` with the name of each number in its place. A name ends in its unit, so this says all that a worker has to
    /// know to read the numbers.
    pub const form = form: {
        var out: S = names[0];
        for (names[1..]) |name| out = out ++ "," ++ name;
        break :form out;
    };

    /// The worker's first argument: the numbers in the order of the fields.
    pub fn text(l: Limits, a: Allocator) !S {
        std.debug.assert(l.takes_bytes <= l.memory_bytes);
        var out: std.Io.Writer.Allocating = .init(a);
        errdefer out.deinit();
        inline for (names, 0..) |name, i| try out.writer.print("{s}{d}", .{ if (i == 0) "" else ",", @field(l, name) });
        return out.toOwnedSlice();
    }

    pub fn parse(said: S) error{HostArguments}!Limits {
        var l: Limits = undefined;
        var it = std.mem.splitScalar(u8, said, ',');
        inline for (names) |name| {
            @field(l, name) = fmt.parseInt(u64, it.next() orelse return error.HostArguments, 10) catch
                return error.HostArguments;
        }
        return if (it.next() == null) l else error.HostArguments;
    }

    /// Why the worker ended or refused a run: a limit with its size, a machine without room, or a worker of another
    /// build. Null for every other end, where the caller shows what was written to stderr.
    pub fn reason(l: Limits, a: Allocator, term: std.process.Child.Term) !?S {
        return switch (Status.of(term)) {
            .arguments => "the worker beside blaze reads other arguments: build both with `zig build install user`",
            .clock => try fmt.allocPrint(a, "the limit of {d} s without work, or {d} s of the clock", .{
                l.wall_s,
                l.all_s,
            }),
            .memory => try fmt.allocPrint(a, "the limit of {d} MiB of memory", .{l.memory_bytes >> 20}),
            .busy => "this machine had no room for more processes or memory",
            .processes => "the limit of 16 processes",
            .processor => try fmt.allocPrint(a, "the limit of {d} s of the processor", .{l.cpu_s}),
            .file_size => try fmt.allocPrint(a, "the limit of {d} MiB for one file", .{l.file_bytes >> 20}),
            else => null,
        };
    }
};

test "rust.host a worker reads the limits as the driver wrote them" {
    const t = std.testing;
    const given: Limits = .{
        .cpu_s = 1,
        .file_bytes = 2,
        .wall_s = 3,
        .all_s = 4,
        .memory_bytes = 6,
        .takes_bytes = 5,
    };
    const text = try given.text(t.allocator);
    defer t.allocator.free(text);
    // worker.c reads them in this order.
    try t.expectEqualStrings("1,2,3,4,6,5", text);
    try t.expectEqual(given, try Limits.parse(text));
    for ([_]S{ "", "1,2,3,4,6", "1,2,3,4,6,5,7", "1,2,3,4,6,", "1,2,3,4,6,x" }) |wrong| {
        try t.expectError(error.HostArguments, Limits.parse(wrong));
    }
}
