//! Build script stdout. Linker arguments and libraries must retain emission order.
const std = @import("std");
const Env = @import("../package/model.zig").Env;
const S = []const u8;
const A = std.mem.Allocator;
const mem = std.mem;
const testing = std.testing;
const List = std.ArrayList(Directive);

pub const Directive = union(enum) {
    rerun_path: S,
    rerun_env: S,
    link_arg: LinkArg,
    link_lib: S,
    link_search: S,
    cfg: S,
    check_cfg: S,
    env: Env,
    err: S,
    warning: S,
    metadata: Env,
};

pub const LinkArg = struct {
    target: enum { all, cdylib, bin, bins, tests, examples, benches },
    bin: ?S = null,
    flag: S,
};

const Key = enum {
    rerun_path,
    rerun_env,
    link_arg,
    cdylib,
    bin,
    bins,
    tests,
    examples,
    benches,
    link_lib,
    link_search,
    flags,
    cfg,
    check_cfg,
    env,
    err,
    warning,
    metadata,
};

const keys = std.StaticStringMap(Key).initComptime(.{
    .{ "rerun-if-changed", .rerun_path },
    .{ "rerun-if-env-changed", .rerun_env },
    .{ "rustc-link-arg", .link_arg },
    .{ "rustc-cdylib-link-arg", .cdylib },
    .{ "rustc-link-arg-cdylib", .cdylib },
    .{ "rustc-link-arg-bin", .bin },
    .{ "rustc-link-arg-bins", .bins },
    .{ "rustc-link-arg-tests", .tests },
    .{ "rustc-link-arg-examples", .examples },
    .{ "rustc-link-arg-benches", .benches },
    .{ "rustc-link-lib", .link_lib },
    .{ "rustc-link-search", .link_search },
    .{ "rustc-flags", .flags },
    .{ "rustc-cfg", .cfg },
    .{ "rustc-check-cfg", .check_cfg },
    .{ "rustc-env", .env },
    .{ "error", .err },
    .{ "warning", .warning },
    .{ "metadata", .metadata },
});

fn pair(text: S) !Env {
    const i = mem.findScalar(u8, text, '=') orelse return error.MissingDirectiveEquals;
    if (i == 0) return error.EmptyDirectiveKey;
    return .{ .name = text[0..i], .value = text[i + 1 ..] };
}

fn flags(a: A, out: *List, value: S) !void {
    var words = mem.tokenizeAny(u8, value, std.ascii.whitespace[0..]);
    while (words.next()) |flag| {
        if (flag.len < 2 or flag[0] != '-' or (flag[1] != 'l' and flag[1] != 'L'))
            return error.ForbiddenBuildScriptFlag;
        const operand = if (flag.len > 2) flag[2..] else words.next() orelse return error.MissingBuildScriptFlagValue;
        try out.append(a, if (flag[1] == 'l') .{ .link_lib = operand } else .{ .link_search = operand });
    }
}

/// The result borrows stdout. Diagnostics are data, including explicit script errors.
pub fn parse(a: A, stdout: S) ![]const Directive {
    var out: List = .empty;
    errdefer out.deinit(a);
    var lines = mem.splitScalar(u8, stdout, '\n');
    while (lines.next()) |line| {
        if (!mem.startsWith(u8, line, "cargo:")) continue;
        const modern = line.len > 6 and line[6] == ':';
        const text = mem.trimEnd(u8, line[if (modern) @as(usize, 7) else 6..], std.ascii.whitespace[0..]);
        if (!std.unicode.utf8ValidateSlice(text)) return error.InvalidDirectiveUtf8;
        if (mem.findScalar(u8, text, 0) != null) return error.NulInDirective;
        const kv = try pair(text);
        const key = keys.get(kv.name) orelse {
            if (modern) return error.UnknownBuildScriptDirective;
            try out.append(a, .{ .metadata = kv });
            continue;
        };
        const value = kv.value;
        const directive: Directive = switch (key) {
            .flags => {
                try flags(a, &out, value);
                continue;
            },
            .env => .{ .env = try pair(value) },
            .metadata => .{ .metadata = if (modern) try pair(value) else kv },
            .bin => blk: {
                const arg = try pair(value);
                break :blk .{ .link_arg = .{ .target = .bin, .bin = arg.name, .flag = arg.value } };
            },
            .link_arg => .{ .link_arg = .{ .target = .all, .flag = value } },
            inline .cdylib, .bins, .tests, .examples, .benches => |target| .{ .link_arg = .{
                .target = @field(@FieldType(LinkArg, "target"), @tagName(target)),
                .flag = value,
            } },
            inline .cfg,
            .check_cfg,
            .err,
            .warning,
            .link_lib,
            .link_search,
            .rerun_path,
            .rerun_env,
            => |tag| @unionInit(
                Directive,
                @tagName(tag),
                value,
            ),
        };
        try out.append(a, directive);
    }
    return out.toOwnedSlice(a);
}

test "rust.host ordered build script stdout" {
    const a = testing.allocator;
    const actual = try parse(a, "noise\xff\ncargo:rerun-if-changed=src/x\r\n" ++
        \\cargo::rerun-if-env-changed=VAR
        \\cargo::rustc-link-arg=-s
        \\cargo:rustc-cdylib-link-arg=-a
        \\cargo::rustc-link-arg-cdylib=-b
        \\cargo:rustc-link-arg-bin=app=-x=y
        \\cargo::rustc-link-arg-bins=-c
        \\cargo::rustc-link-arg-tests=-d
        \\cargo::rustc-link-arg-examples=-e
        \\cargo::rustc-link-arg-benches=-f
        \\cargo::rustc-link-lib=static=x
        \\cargo::rustc-flags=-L native=dir -ly -l z -Lfoo
        \\cargo::rustc-link-search=dir with spaces
        \\cargo:rustc-cfg=foo="bar"
        \\cargo::rustc-check-cfg=cfg(foo)
        \\cargo::rustc-env=FOO=
        \\cargo:error=failed
        \\cargo::warning=a=b
        \\cargo:include=x=y
        \\cargo::metadata=include=z
        \\cargo:metadata=legacy
    );
    defer a.free(actual);
    const expected: []const Directive = &.{
        .{ .rerun_path = "src/x" },
        .{ .rerun_env = "VAR" },
        .{ .link_arg = .{ .target = .all, .flag = "-s" } },
        .{ .link_arg = .{ .target = .cdylib, .flag = "-a" } },
        .{ .link_arg = .{ .target = .cdylib, .flag = "-b" } },
        .{ .link_arg = .{ .target = .bin, .bin = "app", .flag = "-x=y" } },
        .{ .link_arg = .{ .target = .bins, .flag = "-c" } },
        .{ .link_arg = .{ .target = .tests, .flag = "-d" } },
        .{ .link_arg = .{ .target = .examples, .flag = "-e" } },
        .{ .link_arg = .{ .target = .benches, .flag = "-f" } },
        .{ .link_lib = "static=x" },
        .{ .link_search = "native=dir" },
        .{ .link_lib = "y" },
        .{ .link_lib = "z" },
        .{ .link_search = "foo" },
        .{ .link_search = "dir with spaces" },
        .{ .cfg = "foo=\"bar\"" },
        .{ .check_cfg = "cfg(foo)" },
        .{ .env = .{ .name = "FOO", .value = "" } },
        .{ .err = "failed" },
        .{ .warning = "a=b" },
        .{ .metadata = .{ .name = "include", .value = "x=y" } },
        .{ .metadata = .{ .name = "include", .value = "z" } },
        .{ .metadata = .{ .name = "metadata", .value = "legacy" } },
    };
    try testing.expectEqualDeep(expected, actual);
}

test "rust.host malformed build directives discard partial output" {
    const cases = [_]struct { S, anyerror }{
        .{ "cargo::include=x", error.UnknownBuildScriptDirective },
        .{ "cargo::metadata=x", error.MissingDirectiveEquals },
        .{ "cargo::rustc-link-arg-bin==x", error.EmptyDirectiveKey },
        .{ "cargo:rustc-env=X", error.MissingDirectiveEquals },
        .{ "cargo::rustc-flags=-lx -Copt-level=3", error.ForbiddenBuildScriptFlag },
        .{ "cargo::rustc-flags=-L", error.MissingBuildScriptFlagValue },
        .{ "cargo::rustc-env=X=\x00", error.NulInDirective },
        .{ "cargo:warning=\xff", error.InvalidDirectiveUtf8 },
    };
    for (cases) |case| try testing.expectError(case[1], parse(testing.allocator, case[0]));
}
