//! A model as a function: a question in, a Zig value out. It runs `claude` or `codex` with the account that is signed
//! in on this machine, without tools, in an empty folder, so that an answer depends on the question alone. The same
//! question is asked once.
const std = @import("std");
const r = @import("run.zig");
const mem = std.mem;
const json = std.json;
const Dev = r.Dev;
const S = []const u8;

pub const Account = enum { claude, codex };
/// Small for what one look at the text decides, big for what takes judgment.
pub const Size = enum { small, big };

pub const Model = struct {
    account: Account = .claude,
    size: Size,

    pub fn name(m: Model) S {
        return switch (m.account) {
            .claude => switch (m.size) {
                .small => "claude-haiku-5-5",
                .big => "claude-opus-5-6",
            },
            .codex => switch (m.size) {
                .small => "gpt-6-luna",
                .big => "gpt-6.3-astra",
            },
        };
    }
};

pub const Question = struct {
    /// What holds for every question of its kind.
    rules: S,
    text: S,
};

pub fn Answered(comptime T: type) type {
    return union(enum) {
        answer: T,
        /// Why there is none.
        refused: S,
    };
}

/// Where answers are kept and where the programs run.
pub const Desk = struct {
    kept: S,
    empty: S,
    /// Asked now, and not read from an earlier answer.
    asked: std.atomic.Value(usize) = .init(0),

    pub fn init(d: *Dev) !Desk {
        return .{ .kept = try d.makeDir(try d.path(&.{ d.compiler, ".zig-cache", "ask" })), .empty = try d.scratch() };
    }

    /// Threads may call it.
    pub fn ask(desk: *Desk, d: *Dev, comptime T: type, model: Model, q: Question) !Answered(T) {
        const schema = comptime schemaOf(T);
        var hash: std.crypto.hash.Blake3 = .init(.{});
        for ([_]S{ model.name(), q.rules, schema, q.text }) |part| {
            hash.update(mem.asBytes(&@as(u64, part.len)));
            hash.update(part);
        }
        var digest: [16]u8 = undefined;
        hash.final(&digest);
        const id = std.fmt.bytesToHex(digest, .lower);
        const file = try d.path(&.{ desk.kept, try d.fmt("{s}.json", .{&id}) });
        if (d.read(file)) |known| {
            if (parse(T, d, known)) |answer| return .{ .answer = answer } else |_| {}
        } else |err| if (err != error.FileNotFound) return err;

        _ = desk.asked.fetchAdd(1, .monotonic);
        const said = switch (model.account) {
            .claude => try claude(d, desk.empty, model, q, schema),
            .codex => try codex(d, desk.empty, model, q, schema, &id),
        };
        const text = switch (said) {
            .ok => |text| text,
            .refused => |why| return .{ .refused = r.tail(mem.trim(u8, why, " \n"), 3) },
        };
        const answer = parse(T, d, text) catch |err| return .{ .refused = try d.fmt("{t}: {s}", .{ err, text }) };
        try d.write(file, text);
        return .{ .answer = answer };
    }
};

fn parse(comptime T: type, d: *Dev, text: S) !T {
    return json.parseFromSliceLeaky(T, d.a, text, .{ .allocate = .alloc_always });
}

fn claude(d: *Dev, empty: S, model: Model, q: Question, schema: S) !r.Said {
    const said = try d.ask(.{ .cwd = empty, .argv = &.{
        "claude",                   "-p",              q.text, "--model",         model.name(),
        "--safe-mode",              "--tools",         "",     "--effort",        "medium",
        "--no-session-persistence", "--json-schema",   schema, "--system-prompt", q.rules,
        "--strict-mcp-config",      "--output-format", "json",
    } });
    if (said == .refused) return said;
    const Reply = struct { is_error: bool, result: S = "", structured_output: ?json.Value = null };
    const reply = try json.parseFromSliceLeaky(Reply, d.a, said.ok, .{ .ignore_unknown_fields = true });
    const value = reply.structured_output orelse return .{ .refused = reply.result };
    if (reply.is_error) return .{ .refused = reply.result };
    return .{ .ok = try json.Stringify.valueAlloc(d.a, value, .{}) };
}

fn codex(d: *Dev, empty: S, model: Model, q: Question, schema: S, id: S) !r.Said {
    const form = try d.path(&.{ empty, try d.fmt("{s}.schema", .{id}) });
    const out = try d.path(&.{ empty, try d.fmt("{s}.out", .{id}) });
    try d.write(form, schema);
    const said = try d.ask(.{ .cwd = empty, .argv = &.{
        "codex",
        "exec",
        "--ephemeral",
        "--ignore-user-config",
        "--ignore-rules",
        "-s",
        "read-only",
        "-c",
        "model_reasoning_effort=medium",
        "--skip-git-repo-check",
        "-m",
        model.name(),
        "-o",
        out,
        "--output-schema",
        form,
        "--",
        try d.fmt("{s}\n\n{s}", .{ q.rules, q.text }),
    } });
    return if (said == .refused) said else .{ .ok = try d.read(out) };
}

/// The JSON Schema of a type, in the part of it that both programs hold a model to: every field is required.
fn schemaOf(comptime T: type) S {
    return switch (@typeInfo(T)) {
        .bool => "{\"type\":\"boolean\"}",
        .int => "{\"type\":\"integer\"}",
        .@"enum" => out: {
            var names: S = "";
            for (@typeInfo(T).@"enum".field_names, 0..) |name, i| {
                names = names ++ (if (i == 0) "\"" else ",\"") ++ name ++ "\"";
            }
            break :out "{\"type\":\"string\",\"enum\":[" ++ names ++ "]}";
        },
        .pointer => |pointer| if (T == S)
            "{\"type\":\"string\"}"
        else
            "{\"type\":\"array\",\"items\":" ++ schemaOf(pointer.child) ++ "}",
        .@"struct" => out: {
            var names: S = "";
            var fields: S = "";
            for (std.meta.fieldNames(T), 0..) |name, i| {
                const comma = if (i == 0) "" else ",";
                names = names ++ comma ++ "\"" ++ name ++ "\"";
                fields = fields ++ comma ++ "\"" ++ name ++ "\":" ++ schemaOf(@FieldType(T, name));
            }
            break :out "{\"type\":\"object\",\"additionalProperties\":false,\"required\":[" ++ names ++
                "],\"properties\":{" ++ fields ++ "}}";
        },
        else => @compileError("no JSON Schema for " ++ @typeName(T)),
    };
}

test "a type is its own schema" {
    const Answer = struct { renames: []const struct { old: S, sure: bool } };
    try std.testing.expectEqualStrings(
        \\{"type":"object","additionalProperties":false,"required":["renames"],"properties":{"renames":{"type":"array","items":{"type":"object","additionalProperties":false,"required":["old","sure"],"properties":{"old":{"type":"string"},"sure":{"type":"boolean"}}}}}}
    , comptime schemaOf(Answer));
    try std.testing.expectEqualStrings(
        \\{"type":"string","enum":["small","big"]}
    , comptime schemaOf(Size));
}
