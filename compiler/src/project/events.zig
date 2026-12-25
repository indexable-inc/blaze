//! Native side of packages/session. Record fields follow its sorted map order.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;
const Writer = std.Io.Writer;
const Json = std.json.Value;
const heap = std.heap;
const json = std.json;
const mem = std.mem;
const meta = std.meta;
const testing = std.testing;

pub const Request = union(enum) {
    Cell: Started,
    Compile: struct { function: @import("commands.zig").FunctionRef, target: S },
    Run: struct { digest: S },
    Export: struct { digest: S },
    Sample: struct { ask: Ask, cell: u32 },
    Undo: struct { cell: u32 },
    Stop: struct { cell: u32 },
};
pub const Ask = struct { depth: u32 = 3, items: u32 = 10, path: []const Step = &.{}, skip: u64 = 0, text: u32 = 64 };
pub const Step = union(enum) { Field: S, Item: u64 };

pub const Event = struct { cell: u32, seq: u64, what: What };
pub const What = union(enum) {
    Started: Started,
    Compiled: @import("commands.zig").Artifact.Info,
    Edited: struct { behavior: S, edit: Edit },
    Choice: struct { behavior: S, options: []const Fix },
    Problem: Problem,
    Output: Output,
    Touched: Touch,
    Refused: struct { grant: S, touch: Touch },
    Value: Value,
    Ended: struct { how: Ending, micros: u64 },
};
pub const Started = struct { by: S, source: S };
pub const Output = struct { at: u64, bytes: S, stream: Stream };
pub const Stream = enum { Out, Err };
pub const Touch = struct { act: Act, target: S };
pub const Act = enum { Read, Write, Create, Remove, Connect, Listen, Start, Env };
pub const Ending = union(enum) {
    Done,
    Refused,
    Failed: struct { message: S, ty: S },
    Panicked: struct { at: ?Place = null, message: S },
    Stopped: struct { limit: Limit },
    Crashed: struct { signal: ?u32 = null },
};
pub const Limit = enum { Time, Memory, Output, Asked };

pub const Problem = struct {
    also: []const Note = &.{},
    at: Place,
    because: ?u64 = null,
    code: ?S = null,
    fixes: []const Fix = &.{},
    level: Level = .Error,
    message: S,
};
pub const Level = enum { Error, Warning };
pub const Note = struct { at: Place, text: S };
pub const Fix = struct { adds: u32 = 0, edits: []const Edit, leaves: u32 = 0, says: S };
pub const Edit = struct { at: Place, new: S };
pub const Place = struct { end: u32, line: u32, source: Source, start: u32 };
pub const Source = union(enum) { Cell: u32, File: S };

pub const Value = struct { name: S, sample: Sample, ty: S };
pub const Sample = union(enum) {
    Unit,
    InvalidStep,
    Bool: bool,
    Number: S,
    Text: struct { len: u64, start: S },
    Bytes: Bytes,
    List: struct { items: []const Sample, len: ?u64 },
    Record: struct { fields: []const Field, name: S, private: u32 = 0, variant: ?S = null },
    Opaque: struct { ty: S },
    Deeper: struct { ty: S },
};
pub const Bytes = struct { len: u64, start: S };
pub const Field = struct { name: S, value: Sample };

pub fn line(a: A, value: Event) !S {
    var out: Writer.Allocating = .init(a);
    defer out.deinit();
    try write(&out.writer, value, false);
    try out.writer.writeByte('\n');
    return out.toOwnedSlice();
}

fn binary(comptime T: type, comptime key: S) bool {
    return (T == Output and mem.eql(u8, key, "bytes")) or (T == Bytes and mem.eql(u8, key, "start"));
}

pub fn write(w: *Writer, v: anytype, comptime bytes: bool) (Writer.Error || error{InvalidSessionData})!void {
    const T = @TypeOf(v);
    if (T == S and !bytes) {
        if (!std.unicode.utf8ValidateSlice(v)) return error.InvalidSessionData;
        return json.Stringify.value(v, .{}, w);
    }
    if (@typeInfo(T) == .optional) {
        if (v) |some| return write(w, some, false);
        return w.writeAll("null");
    }
    if (@typeInfo(T) == .pointer) {
        try w.writeByte('[');
        for (v, 0..) |item, i| {
            if (i != 0) try w.writeByte(',');
            try write(w, item, false);
        }
        return w.writeByte(']');
    }
    if (@typeInfo(T) == .@"struct") {
        try w.writeByte('{');
        inline for (comptime meta.fieldNames(T), 0..) |name, i| {
            if (i != 0) try w.writeByte(',');
            try w.writeAll("\"" ++ name ++ "\":");
            try write(w, @field(v, name), comptime binary(T, name));
        }
        return w.writeByte('}');
    }
    if (@typeInfo(T) == .@"union") {
        inline for (comptime meta.fieldNames(T)) |name| {
            if (mem.eql(u8, @tagName(v), name)) {
                if (@FieldType(T, name) == void) return w.writeAll("\"" ++ name ++ "\"");
                try w.writeAll("{\"" ++ name ++ "\":");
                try write(w, @field(v, name), false);
                return w.writeByte('}');
            }
        }
        unreachable;
    }
    return json.Stringify.value(v, .{}, w);
}

/// Supply a request arena. Strings and slices live until the arena is reset.
pub fn request(a: A, raw: S) !Request {
    return decode(Request, a, raw);
}

pub fn event(a: A, raw: S) !Event {
    return decode(Event, a, raw);
}

pub fn sample(a: A, raw: S) !Sample {
    return decode(Sample, a, raw);
}

fn decode(comptime T: type, a: A, raw: S) !T {
    // Drop the dynamic tree after each frame. A long stream would otherwise
    // keep a JSON node per byte until the end of the cell.
    var scratch = heap.ArenaAllocator.init(heap.page_allocator);
    defer scratch.deinit();
    const j = try json.parseFromSliceLeaky(Json, scratch.allocator(), raw, .{ .parse_numbers = false });
    return read(T, a, j, false, 256);
}

const ReadError = error{ InvalidSessionData, OutOfMemory };

fn read(comptime T: type, a: A, j: Json, comptime bytes: bool, depth: u16) ReadError!T {
    const invalid = error.InvalidSessionData;
    if (depth == 0) return invalid;
    if (T == S and !bytes) return if (j == .string) try a.dupe(u8, j.string) else invalid;
    if (T == bool) return if (j == .bool) j.bool else invalid;
    if (@typeInfo(T) == .int) {
        if (j != .number_string) return invalid;
        return std.fmt.parseInt(T, j.number_string, 10) catch invalid;
    }
    if (@typeInfo(T) == .@"enum") {
        if (j != .string) return invalid;
        return meta.stringToEnum(T, j.string) orelse invalid;
    }
    if (@typeInfo(T) == .optional) {
        if (j == .null) return null;
        return try read(@typeInfo(T).optional.child, a, j, false, depth - 1);
    }
    if (@typeInfo(T) == .pointer) {
        if (j != .array) return invalid;
        const Item = @typeInfo(T).pointer.child;
        const items = try a.alloc(Item, j.array.items.len);
        for (items, j.array.items) |*dest, item| dest.* = try read(Item, a, item, false, depth - 1);
        return items;
    }
    if (@typeInfo(T) == .@"struct") {
        if (j != .object) return invalid;
        var value: T = undefined;
        inline for (comptime meta.fieldNames(T)) |name| {
            const field = j.object.get(name) orelse return invalid;
            @field(value, name) = try read(@FieldType(T, name), a, field, comptime binary(T, name), depth - 1);
        }
        return value;
    }
    if (@typeInfo(T) == .@"union") {
        const unit = j == .string;
        if (!unit and (j != .object or j.object.count() != 1)) return invalid;
        const tag = if (unit) j.string else j.object.keys()[0];
        inline for (comptime meta.fieldNames(T)) |name| {
            if (mem.eql(u8, tag, name)) {
                const Payload = @FieldType(T, name);
                if (unit != (Payload == void)) return invalid;
                if (Payload == void) return @unionInit(T, name, {});
                return @unionInit(T, name, try read(Payload, a, j.object.values()[0], false, depth - 1));
            }
        }
        return invalid;
    }
    @compileError("unknown session type " ++ @typeName(T));
}

test "session wire matches recorded JSON lines from packages/session" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    inline for (.{ Event, Request, Ask }, .{ "events", "requests", "asks" }) |T, file| {
        const raw = try std.Io.Dir.cwd().readFileAlloc(
            testing.io,
            "../packages/session/samples/" ++ file ++ ".jsonl",
            a,
            .limited(1 << 20),
        );
        var lines = mem.tokenizeScalar(u8, raw, '\n');
        var out: Writer.Allocating = .init(a);
        defer out.deinit();
        while (lines.next()) |data| {
            if (T == Event) {
                try out.writer.writeAll(try line(a, try event(a, data)));
            } else {
                const value = if (T == Request) try request(a, data) else try decode(Ask, a, data);
                try write(&out.writer, value, false);
                try out.writer.writeByte('\n');
            }
        }
        try testing.expect(raw.len > 0);
        try testing.expectEqualStrings(raw, out.written());
    }
}

test "session output is always bytes even across a UTF-8 boundary" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const text = "é!";
    for (text, 0..) |_, i| {
        const bytes = text[i..][0..1];
        const encoded = try line(a, .{
            .cell = 1,
            .seq = i + 2,
            .what = .{ .Output = .{ .at = i, .stream = .Err, .bytes = bytes } },
        });
        const output = (try event(a, encoded)).what.Output;
        try testing.expectEqualStrings(bytes, output.bytes);
        try testing.expectEqual(@as(u64, i), output.at);
    }
}

test "session request rejects missing fields, multiple variants and overflowing cell numbers" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    for ([_]S{
        \\{"Sample":{"cell":1,"ask":{}}}
        ,
        \\{"Stop":{"cell":1},"Undo":{"cell":2}}
        ,
        \\{"Undo":{"cell":4294967296}}
        ,
    }) |data| try testing.expectError(error.InvalidSessionData, request(arena.allocator(), data));
}
