//! Run the actual cell entry with a table owned by the test. A later cell may
//! still hold a pointer into any earlier library or slot.
const std = @import("std");
const builtin = @import("builtin");
const live = @import("live_session.zig");
const t = std.testing;
const S = []const u8;
const events = @import("events.zig");
const Sample = events.Sample;

fn number(comptime n: S) Sample {
    return .{ .Number = n };
}

fn list(items: []const Sample) Sample {
    return .{ .List = .{ .items = items, .len = items.len } };
}

const Entry = *const fn ([*]const [*]u8, *live.Report) callconv(.c) u32;

const Trial = struct {
    const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;

    tmp: t.TmpDir,
    arena: std.heap.ArenaAllocator,
    session: live.Session,
    slots: std.ArrayList([*]u8) = .empty,
    images: std.ArrayList(*anyopaque) = .empty,
    shown: ?[]u8 = null,

    fn init() !Trial {
        if (!supported) return error.SkipZigTest;
        var tmp = t.tmpDir(.{});
        errdefer tmp.cleanup();
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        errdefer arena.deinit();
        const dir = try tmp.dir.realPathFileAlloc(t.io, ".", arena.allocator());
        var session: live.Session = .{ .backing = t.allocator, .io = t.io, .dir = dir };
        errdefer session.deinit();
        // Isolate the pinned library audit from the bodies supplied by each test.
        if (try session.add("") != .ready) return error.UnexpectedCellFault;
        session.abandon();
        try @import("../rust/flow/drops/audit.zig").expect(.{ .states = 3 });
        return .{ .arena = arena, .tmp = tmp, .session = session };
    }

    fn deinit(s: *Trial) void {
        if (!supported) return;
        // Large functions of the library are not walked to the end.
        @import("../rust/flow/drops/audit.zig").allow(.states);
        while (s.images.pop()) |handle| std.debug.assert(std.c.dlclose(handle) == 0);
        s.session.deinit();
        s.arena.deinit();
        s.tmp.cleanup();
    }

    fn run(s: *Trial, text: S, expected: ?Sample) !void {
        return s.limited(text, expected, 128, false);
    }

    fn limited(s: *Trial, text: S, expected: ?Sample, limit: usize, transient: bool) !void {
        if (!supported) return error.SkipZigTest;
        const next = switch (try s.session.add(text)) {
            .faults => |faults| {
                for (faults) |f| std.debug.print("cell {d} ({s}) {s}\n", .{ f.cell, text, f.message });
                return error.UnexpectedCellFault;
            },
            .ready => |r| r,
        };
        errdefer s.session.abandon();
        const a = s.arena.allocator();
        const path = try a.dupeSentinel(u8, next.path, 0);
        try s.images.ensureUnusedCapacity(a, 1);
        const handle = std.c.dlopen(path.ptr, .{ .NOW = true, .LOCAL = true }) orelse {
            std.debug.print("{s}\n", .{std.c.dlerror() orelse "no reason"});
            return error.LibraryOpenFailed;
        };
        s.images.appendAssumeCapacity(handle);
        const entry: Entry = @ptrCast(@alignCast(std.c.dlsym(handle, "cell") orelse return error.MissingCellEntry));
        const first = s.slots.items.len;
        s.shown = null;
        const Wire = struct { id: u32, size: usize, alignment: usize };
        const wire = try a.alloc(Wire, next.new_slots.len);
        for (try next.slotsFor(Wire, wire)) |slot| {
            try t.expectEqual(s.slots.items.len, slot.id);
            try t.expect(std.math.isPowerOfTwo(slot.alignment) and slot.alignment <= 16);
            const bytes = try a.alignedAlloc(u8, .@"16", @max(slot.size, 1));
            @memset(bytes, 0);
            if (next.shown == slot.id) s.shown = bytes;
            try s.slots.append(a, bytes.ptr);
        }
        var buffer: [129]u8 = @splat(0xa5);
        var report = live.Report.init(buffer[0..limit]);
        try t.expectEqual(0, entry(s.slots.items.ptr, &report));
        try t.expectEqual(0xa5, buffer[limit]);
        if (expected) |answer| {
            const bytes = report.text() orelse return error.TestUnexpectedResult;
            try t.expectEqualDeep(answer, try events.sample(a, bytes));
            try t.expect(next.type_name != null and next.size != null);
            if (transient) {
                try t.expectEqual(null, next.shown);
                return s.session.commit();
            }
            const id = next.shown orelse return error.MissingResult;
            try t.expectEqual(next.size.?, s.shown.?.len);
            try t.expect(id >= first and id < s.slots.items.len);
            for (next.bindings) |binding| {
                if (binding.id != id) continue;
                try t.expect(std.mem.startsWith(u8, binding.name, "r"));
                try t.expect(binding.type_name.len != 0);
                break;
            } else return error.MissingResultBinding;
        } else if (limit < buffer.len - 1) {
            try t.expect(report.text() == null);
        }
        s.session.commit();
    }

    fn refused(s: *Trial, text: S, earlier: ?u32, current: u32) !void {
        switch (try s.session.add(text)) {
            .ready => {
                s.session.abandon();
                return error.ExpectedCellFault;
            },
            .faults => |faults| {
                for (faults) |f| {
                    if (f.message.len == 0) continue;
                    if (earlier) |n| {
                        if ((f.cell == current and f.related == n) or (f.cell == n and f.related == current)) return;
                    } else if (f.cell == current) return;
                }
                return error.MissingCellNumbers;
            },
        }
    }
};

test "rust.live Vec contents and a result survive a cell without replay" {
    var s = try Trial.init();
    defer s.deinit();
    try s.refused("let v = Vec::new();", null, 1);
    try s.run("let mut v = Vec::<i32>::new();", null);
    try s.run("v.push(42);", null);
    try s.run("v[0]", number("42"));
    // A replay could produce the same vector. Only the test writes this value.
    const place = s.shown orelse return error.MissingResult;
    try t.expectEqual(@sizeOf(i32), place.len);
    const r3: *i32 = @ptrCast(@alignCast(place.ptr));
    try t.expectEqual(42, r3.*);
    r3.* = 91;
    try s.run("v.push(7);", null);
    try s.run("[r3, v.len() as i32]", list(&.{ number("91"), number("2") }));
    try s.limited("123456", null, 3, false);
    try s.run("drop(move v);", null);
}

test "rust.live show a temporary borrow without keeping a dangling slot" {
    var s = try Trial.init();
    defer s.deinit();
    try s.limited("String::from(\"abc\").as_str()", .{ .Text = .{ .start = "abc", .len = 3 } }, 64, true);
    try s.refused("r1", null, 2);
    try s.limited("&String::from(\"xyz\")", .{ .Text = .{ .start = "xyz", .len = 3 } }, 64, true);
    try s.run("let x = String::from(\"kept\");", null);
    try s.run("&x", .{ .Text = .{ .start = "kept", .len = 4 } });
    try s.run("r4.len()", number("4"));
    try s.run("drop(move x);", null);
}

test "rust.live an already inferred integer cannot be widened by another cell" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("let x = 1;", null);
    try s.refused("let _: i64 = x;", null, 2);
    try s.run("x + 1i32", number("2"));
}

test "rust.live a move survives and a refused or abandoned cell leaves no binding" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("let original = String::from(\"once\");", null);
    try s.run("let moved = move original;", null);
    try s.refused("original.len()", 2, 3);
    switch (try s.session.add("let hidden = move moved;")) {
        .ready => s.session.abandon(),
        .faults => return error.UnexpectedCellFault,
    }
    try s.refused("hidden.len()", null, 3);
    try s.run("moved.len()", number("4"));
    try s.run("drop(move moved);", null);
}

test "rust.live a loan points at the old binding through shadowing and a loop mutates the new one" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("let x = 17;", null);
    try s.run("let saved = &x;", null);
    try s.run("let mut x = 0;", null);
    try s.run("while x < 5 { x += 1; }", null);
    try s.run("[*saved, x]", list(&.{ number("17"), number("5") }));
}

test "rust.live using a loan after a write names the write and the new use" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("let mut x = 17;", null);
    try s.run("let saved = &x;", null);
    try s.run("*saved", number("17"));
    try s.run("x = 19;", null);
    try s.refused("*saved", 4, 5);
    try s.run("x", number("19"));
}

test "rust.live redefined function leaves a closure and pointer calling the original" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("fn answer() -> i32 { 17 } fn call() -> i32 { answer() }", null);
    try s.run("let f = || answer(); let g: fn() -> i32 = answer;", null);
    try s.run("fn answer() -> i32 { 42 }", null);
    try s.run("[answer(), call(), f(), g()]", list(&.{ number("42"), number("42"), number("17"), number("17") }));
}

test "rust.live drop each owned String once on overwrite and after a move" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("struct Counted<'a>(String, &'a std::cell::Cell<usize>);", null);
    try s.run("impl Drop for Counted<'_> { fn drop(mut self) { self.1.set(self.1.get() + self.0.len()); } }", null);
    try s.run("let total = std::cell::Cell::new(0usize);", null);
    try s.run("let mut x = Counted(String::from(\"a\"), &total);", null);
    try s.run("if total.get() == 7 { drop(move x); };", null);
    try s.run("total.get()", number("0"));
    try s.run("x = Counted(String::from(\"bc\"), &total);", null);
    try s.run("total.get()", number("1"));
    try s.run("let y = move x;", null);
    try s.run("x = Counted(String::from(\"defg\"), &total);", null);
    try s.run("total.get()", number("1"));
    try s.run("drop(move y);", null);
    try s.run("total.get()", number("3"));
    try s.run("if total.get() == 3 { drop(move x); };", null);
    try s.run("total.get()", number("7"));
    try s.run("x = Counted(String::from(\"z\"), &total); drop(move x);", null);
    try s.run("total.get()", number("8"));
}

test "rust.live replacing a local impl keeps the first closure's method" {
    var s = try Trial.init();
    defer s.deinit();
    try s.run("struct Score(i32); impl Score { fn value(self) -> i32 { self.0 } }", null);
    try s.run("let prior = || Score(6).value();", null);
    try s.run("impl Score { fn value(self) -> i32 { 2 * self.0 } }", null);
    try s.run("[prior(), Score(6).value()]", list(&.{ number("6"), number("12") }));
}
