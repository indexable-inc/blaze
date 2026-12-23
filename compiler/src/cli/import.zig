//! Session bindings hold names, never paths or grants. Only a reference to
//! the alias resolves the source. A successful resolution pins the commit.
const std = @import("std");
const lexer = @import("../rust/syntax/lexer.zig");
const remote = @import("../rust/package/gh_fetch.zig");
const commands = @import("../project/commands.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub const Binding = struct { alias: S, url: S, pin: ?S = null };

fn spec(a: A, binding: Binding) !remote.RemoteSpec {
    if (!std.mem.startsWith(u8, binding.url, "github.com/")) return error.InvalidRemoteSpec;
    var result = try remote.parseRemoteSpec(try a.print("https://{s}", .{binding.url})) orelse return error.InvalidRemoteSpec;
    if (binding.pin) |commit| {
        if (!remote.isCommit(commit)) return error.InvalidSession;
        result.ref = commit;
    }
    return result;
}

pub fn declaration(a: A, text: S) !?Binding {
    if (!std.mem.startsWith(u8, text, "let") or std.mem.find(u8, text, "import") == null) return null;
    var l = try lexer.lex(a, text);
    defer l.deinit(a);
    const t = l.tokens.items(.tag);
    if (l.invalid_count != 0 or !(t.len == 8 or (t.len == 9 and t[7] == .semi))) return null;
    if (t[0] != .kw_let or t[1] != .ident or t[2] != .eq or t[3] != .ident or t[4] != .l_paren or t[5] != .str_lit or t[6] != .r_paren or !std.mem.eql(u8, l.slice(text, 3), "import")) return null;
    const binding: Binding = .{ .alias = l.slice(text, 1), .url = try lexer.unescapeStringLit(a, l.slice(text, 5), .str_lit) };
    if (!std.mem.startsWith(u8, binding.url, "github.com/")) return null;
    _ = try spec(a, binding);
    return binding;
}

pub fn dependencies(a: A, io: std.Io, text: S, bindings: []Binding, err: *std.Io.Writer) !?S {
    if (bindings.len == 0 or std.mem.find(u8, text, "::") == null) return null;
    var l = try lexer.lex(a, text);
    defer l.deinit(a);
    const t = l.tokens.items(.tag);
    var deps: std.Io.Writer.Allocating = .init(a);
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (t, 0..) |tag, i| {
        if (tag != .ident or t[i + 1] != .colon_colon or (i != 0 and t[i - 1] == .colon_colon)) continue;
        const alias = l.slice(text, i);
        if ((try seen.getOrPut(a, alias)).found_existing) continue;
        for (bindings) |*binding| {
            if (!std.mem.eql(u8, alias, binding.alias)) continue;
            const at = try commands.checkout(a, io, try spec(a, binding.*), err);
            binding.pin = at.commit;
            var cache = try @import("../project/package.zig").registry(a, io, null);
            const package = try @import("../rust/package/mod.zig").about(a, &cache, at.path);
            try @import("call.zig").dependency(a, &deps.writer, alias, package.name, at.path);
            break;
        }
    }
    return if (deps.written().len == 0) null else deps.written();
}

test "a remote binding needs no checkout before a qualified use" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var bindings = [_]Binding{(try declaration(a, "let z = import(\"github.com/x/y\");")).?};
    try std.testing.expectEqualStrings("z", bindings[0].alias);
    var log: std.Io.Writer.Allocating = .init(a);
    try std.testing.expect(try dependencies(a, std.testing.io, "\"z::unused\"", &bindings, &log.writer) == null);
    try std.testing.expectError(error.InvalidRemoteSpec, declaration(a, "let z = import(\"github.com/x/-y\")"));
}
