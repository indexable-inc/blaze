//! Replay a small filesystem transaction from fresh state for each declared
//! error at each call. Setup and inspection use std.testing.io directly.
const std = @import("std");
const Io = std.Io;
const real = std.testing.io;
const testing = std.testing;
const Context = ?*anyopaque;
const Event = struct { name: []const u8, errors: []const anyerror };
pub const Failure = struct { operation: []const u8, err: anyerror };

pub fn check(comptime run: anytype) !void {
    var events: std.ArrayList(Event) = .empty;
    defer events.deinit(testing.allocator);
    var trace: Trace = .{ .events = &events };
    const io: Io = .{ .userdata = &trace, .vtable = &table };
    try run(io, null);
    try testing.expect(events.items.len != 0);
    for (events.items, 0..) |event, index| {
        for (event.errors) |err| {
            errdefer std.debug.print("operation {d} {s} with {t}\n", .{ index, event.name, err });
            trace = .{ .events = &events, .index = index, .failure = err };
            try run(io, Failure{ .operation = event.name, .err = err });
            try testing.expect(trace.fired);
        }
    }
}

const Trace = struct {
    events: *std.ArrayList(Event),
    index: usize = 0,
    failure: ?anyerror = null,
    count: usize = 0,
    fired: bool = false,

    fn inject(ctx: Context, comptime name: []const u8, comptime E: type) E!void {
        const self: *Trace = @ptrCast(@alignCast(ctx.?));
        if (self.fired) return;
        if (self.failure) |err| {
            std.debug.assert(std.mem.eql(u8, self.events.items[self.count].name, name));
            if (self.count == self.index) {
                self.fired = true;
                return @errorCast(err);
            }
            self.count += 1;
        } else {
            self.events.append(testing.allocator, .{ .name = name, .errors = errors(E) }) catch
                @panic("cannot record test operations");
        }
    }
};

fn errors(comptime E: type) []const anyerror {
    return comptime blk: {
        const names = @typeInfo(E).error_set.error_names.?;
        var values: [names.len]anyerror = undefined;
        for (names, &values) |n, *v| v.* = @field(E, n);
        const done = values;
        break :blk &done;
    };
}

fn operate(ctx: Context, op: Io.Operation) Io.Cancelable!Io.Operation.Result {
    switch (op) {
        inline .file_read_streaming, .file_write_streaming => |payload, tag| {
            const E = @TypeOf(payload).Error;
            Trace.inject(ctx, @tagName(tag), E || Io.Cancelable) catch |err| {
                if (err == error.Canceled) return error.Canceled;
                return @unionInit(Io.Operation.Result, @tagName(tag), @as(E, @errorCast(err)));
            };
        },
        .device_io_control, .net_receive, .net_send, .net_read, .net_write => @panic("expected file I/O"),
    }
    return real.vtable.operate(real.userdata, op);
}

const table = blk: {
    @setEvalBranchQuota(100_000);
    var v = Io.failing.vtable.*;
    v.operate = operate;
    for (@typeInfo(Io.VTable).@"struct".field_names) |name| {
        if (std.mem.startsWith(u8, name, "dir") or std.mem.startsWith(u8, name, "file"))
            @field(v, name) = wrapper(name);
    }
    break :blk v;
};

// Infallible operations like close also need the backing Io's userdata.
fn wrapper(comptime name: []const u8) @FieldType(Io.VTable, name) {
    const F = @typeInfo(@typeInfo(@FieldType(Io.VTable, name)).pointer.child).@"fn";
    const P = F.param_types;
    const R = F.return_type.?;
    const W = struct {
        fn call(ctx: Context, args: anytype) R {
            if (R != void) try Trace.inject(ctx, name, @typeInfo(R).error_union.error_set);
            return @call(.auto, @field(real.vtable, name), .{real.userdata} ++ args);
        }

        fn one(ctx: Context, a: P[1].?) R {
            return call(ctx, .{a});
        }

        fn two(ctx: Context, a: P[1].?, b: P[2].?) R {
            return call(ctx, .{ a, b });
        }

        fn three(ctx: Context, a: P[1].?, b: P[2].?, c: P[3].?) R {
            return call(ctx, .{ a, b, c });
        }

        fn four(ctx: Context, a: P[1].?, b: P[2].?, c: P[3].?, d: P[4].?) R {
            return call(ctx, .{ a, b, c, d });
        }

        fn five(ctx: Context, a: P[1].?, b: P[2].?, c: P[3].?, d: P[4].?, e: P[5].?) R {
            return call(ctx, .{ a, b, c, d, e });
        }
    };
    if (P.len == 2) return W.one;
    if (P.len == 3) return W.two;
    if (P.len == 4) return W.three;
    if (P.len == 5) return W.four;
    if (P.len == 6) return W.five;
    @compileError("unsupported Io operation " ++ name);
}
