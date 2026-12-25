//! Saved permissions are data. The catalog supplies the exact identity, never the permission.
const std = @import("std");
const lexer = @import("../rust/syntax/lexer.zig");
const remote = @import("../rust/package/gh_fetch.zig");
const S = []const u8;
const mem = std.mem;

pub const Grant = union(enum) { net, stdin, audio, read: S, write: S, env: S };

pub fn parse(text: S) ?Grant {
    if (mem.eql(u8, text, "net")) return .net;
    if (mem.eql(u8, text, "stdin")) return .stdin;
    if (mem.eql(u8, text, "audio")) return .audio;
    for (text) |c| if (std.ascii.isControl(c)) return null;
    if (mem.cutPrefix(u8, text, "fs=ro:")) |p| return if (p.len == 0) null else .{ .read = p };
    if (mem.cutPrefix(u8, text, "fs=rw:")) |p| return if (p.len == 0) null else .{ .write = p };
    if (mem.cutPrefix(u8, text, "env=")) |name| {
        return if (name.len == 0 or mem.findScalar(u8, name, '=') != null) null else .{ .env = name };
    }
    return null;
}

const Field = enum { package, source, bin, allow };

/// Validate even unrelated rules before returning any permissions. Returned strings borrow bytes.
pub fn select(a: mem.Allocator, bytes: S, name: S, source: S, bin: S) ![]const Grant {
    var lexed = try lexer.lex(a, bytes);
    defer lexed.deinit(a);
    const tags = lexed.tokens.items(.tag);
    if (lexed.invalid_count != 0 or lexed.doc_comment_count != 0 or tags[0] != .l_bracket) {
        return error.ExpectedGrantList;
    }
    var selected: std.ArrayList(Grant) = .empty;
    errdefer selected.deinit(a);
    var i: usize = 1;
    while (tags[i] != .r_bracket) {
        if (tags[i] != .ident or !mem.eql(u8, lexed.slice(bytes, i), "Grant") or tags[i + 1] != .l_brace) {
            return error.ExpectedGrant;
        }
        i += 2;
        var fields = std.EnumArray(Field, ?S).initFill(null);
        while (tags[i] != .r_brace) {
            if (tags[i] != .ident) return error.ExpectedGrantField;
            const field = std.meta.stringToEnum(Field, lexed.slice(bytes, i)) orelse return error.UnknownGrantField;
            if (fields.get(field) != null) return error.DuplicateGrantField;
            if (tags[i + 1] != .colon or tags[i + 2] != .str_lit) return error.ExpectedGrantString;
            // Every path and permission must appear verbatim in the file.
            const raw = lexed.slice(bytes, i + 2);
            if (raw.len < 3 or raw[raw.len - 1] != '"') return error.ExpectedGrantString;
            const value = raw[1 .. raw.len - 1];
            for (value) |c| if (std.ascii.isControl(c) or c == '\\') return error.InvalidGrantString;
            fields.set(field, value);
            i += 3;
            if (tags[i] == .r_brace) break;
            if (tags[i] != .comma) return error.ExpectedGrantComma;
            i += 1;
        }
        const package = fields.get(.package) orelse return error.MissingGrantPackage;
        const pin = fields.get(.source) orelse return error.MissingGrantSource;
        const binary = fields.get(.bin) orelse return error.MissingGrantBinary;
        const allow = fields.get(.allow) orelse return error.MissingGrantPermission;
        if (!mem.startsWith(u8, pin, "github:")) return error.ExpectedPinnedSource;
        const spec = try remote.parseRemoteSpec(pin) orelse return error.ExpectedPinnedSource;
        if (!remote.isCommit(spec.ref)) return error.ExpectedPinnedSource;
        const grant = parse(allow) orelse return error.InvalidGrant;
        switch (grant) {
            .net, .stdin, .audio, .env => {},
            .read, .write => |path| if (!std.fs.path.isAbsolute(path)) return error.ExpectedAbsoluteGrantPath,
        }
        if (mem.eql(u8, package, name) and mem.eql(u8, pin, source) and mem.eql(u8, binary, bin)) {
            try selected.append(a, grant);
        }
        i += 1;
        if (tags[i] == .r_bracket) break;
        if (tags[i] != .comma) return error.ExpectedGrantComma;
        i += 1;
    }
    if (tags[i + 1] != .eof) return error.ExpectedEndOfGrantList;
    if (selected.items.len == 0) return error.NoMatchingGrant;
    return selected.toOwnedSlice(a);
}

test "pkgs: grant paths cannot be empty or contain control bytes" {
    const t = std.testing;
    try t.expectEqualStrings(".", parse("fs=ro:.").?.read);
    try t.expectEqualStrings("my files", parse("fs=rw:my files").?.write);
    try t.expectEqualStrings("TOKEN", parse("env=TOKEN").?.env);
    try t.expect(parse("audio").? == .audio and parse("audio=in") == null);
    for ([_]S{
        "",           "all",    "env",    "env=",              "env=A=b",
        "env=A\n",    "fs=ro:", "fs=rw:", "fs=rw:/ok\x00more", "fs=ro:a\nb",
        "fs=rw:\x7f",
    }) |bad| {
        try t.expect(parse(bad) == null);
    }
}

const pin_test = "github:owner/repo@0123456789012345678901234567890123456789";
const entry_test = "Grant { package: \"tool\", source: \"" ++ pin_test ++ "\", bin: \"app\", ";

test "pkgs: saved grants match the catalog name, source including subpath, and binary" {
    const t = std.testing;
    const bytes = "[" ++ entry_test ++ "allow: \"net\" }," ++ entry_test ++ "allow: \"stdin\", }," ++
        "Grant { allow: \"net\", package: \"other\", bin: \"app\", source: \"" ++ pin_test ++ "\" },]";
    const found = try select(t.allocator, bytes, "tool", pin_test, "app");
    defer t.allocator.free(found);
    try t.expectEqual(2, found.len);
    try t.expect(found[0] == .net);
    try t.expect(found[1] == .stdin);
    try t.expectError(error.NoMatchingGrant, select(t.allocator, bytes, "wrong", pin_test, "app"));
    try t.expectError(error.NoMatchingGrant, select(t.allocator, bytes, "tool", pin_test ++ "/cli", "app"));
    try t.expectError(
        error.NoMatchingGrant,
        select(t.allocator, bytes, "tool", pin_test[0 .. pin_test.len - 1] ++ "a", "app"),
    );
    try t.expectError(error.NoMatchingGrant, select(t.allocator, bytes, "tool", pin_test, "other"));
    try t.expectError(error.NoMatchingGrant, select(t.allocator, "[]", "tool", pin_test, "app"));
}

test "pkgs: invalid saved grant rejects the whole policy" {
    const t = std.testing;
    const start = "[" ++ entry_test ++ "allow: \"net\" }, " ++ entry_test;
    try t.expectError(
        error.ExpectedAbsoluteGrantPath,
        select(t.allocator, start ++ "allow: \"fs=ro:.\" }]", "tool", pin_test, "app"),
    );
    try t.expectError(error.InvalidGrant, select(t.allocator, start ++ "allow: \"all\" }]", "tool", pin_test, "app"));
    try t.expectError(
        error.DuplicateGrantField,
        select(t.allocator, start ++ "bin: \"x\" }]", "tool", pin_test, "app"),
    );
    try t.expectError(
        error.ExpectedGrantString,
        select(t.allocator, start ++ "allow: run() }]", "tool", pin_test, "app"),
    );
    try t.expectError(error.MissingGrantPermission, select(t.allocator, start ++ "}]", "tool", pin_test, "app"));
    try t.expectError(error.ExpectedGrantString, select(t.allocator, start ++ "allow:", "tool", pin_test, "app"));
    try t.expectError(
        error.ExpectedPinnedSource,
        select(
            t.allocator,
            "[Grant { package: \"tool\", source: \"github:owner/repo@main\", bin: \"app\", allow: \"net\" }]",
            "tool",
            pin_test,
            "app",
        ),
    );
}

test "pkgs: saved paths are absolute and literal" {
    const t = std.testing;
    const bytes = "[" ++ entry_test ++ "allow: \"fs=ro:/my files\" }]";
    const found = try select(t.allocator, bytes, "tool", pin_test, "app");
    defer t.allocator.free(found);
    try t.expectEqual(1, found.len);
    try t.expectEqualStrings("/my files", found[0].read);
    try t.expectError(
        error.InvalidGrantString,
        select(t.allocator, "[" ++ entry_test ++ "allow: \"fs=ro:/a\\0\" }]", "tool", pin_test, "app"),
    );
}
