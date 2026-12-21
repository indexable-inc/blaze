//! Conservative, span-insensitive attribute expansions. Declines leave the
//! original attribute and item together for the ordinary macro path.
const std = @import("std");
const lang = @import("../mod.zig");
const registry = @import("registry.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Tokens = []const lang.Token;
pub const Replacement = struct { text: S, end: usize };
const Result = error{OutOfMemory}!?Replacement;

fn at(ts: Tokens, i: usize, word: S) bool {
    return i < ts.len and ts[i].is(word);
}

pub fn expand(a: A, s: S, ts: Tokens, start: usize, cfg: registry.PatchConfig) Result {
    if (!at(ts, start, "#") or !at(ts, start + 1, "[")) return null;
    const close = lang.match(ts, start + 1) catch return null;
    const attr = ts[start + 2 .. close];
    if (attr.len == 0) return null;
    const qualified = at(attr, 1, "::");
    const path_len: usize = if (qualified) 3 else 1;
    if (attr.len < path_len) return null;
    const name = attr[path_len - 1];
    const args = attr[path_len..];
    const empty = args.len == 0 or (args.len == 2 and args[0].is("(") and args[1].is(")"));
    var i = close + 1;
    if (name.is("pin_project") and attr[0].is("pin_project") and empty and registry.enabledFor(cfg, "pin-project-internal", name.text)) return project(a, s, ts, i);
    const trace = name.is("instrument") and (!qualified or attr[0].is("tracing"));
    const tokio = qualified and attr[0].is("tokio") and (name.is("main") or name.is("test"));
    if (!tokio and !trace) return null;
    if (!registry.enabledFor(cfg, if (trace) "tracing-attributes" else "tokio-macros", name.text)) return null;
    const public = at(ts, i, "pub");
    if (public) i += 1;
    if (tokio) {
        if (!at(ts, i, "async")) return null;
        i += 1;
    }
    if (!at(ts, i, "fn") or !at(ts, i + 2, "(") or !lang.isIdentStart(ts[i + 1].text[0])) return null;
    const params = lang.match(ts, i + 2) catch return null;
    const skip = args.len == 3 and args[0].is("(") and args[1].is("skip_all") and args[2].is(")");
    if (params != i + 3 and !(trace and skip)) return null;
    var body = params + 1;
    if (at(ts, body, "->")) {
        body += 1;
        while (body < ts.len and !ts[body].is("{")) : (body += 1) {
            if (ts[body].is(";") or ts[body].is("where") or ts[body].is("[")) return null;
        }
    }
    if (!at(ts, body, "{")) return null;
    const end = lang.match(ts, body) catch return null;
    for (ts[i..end], i..) |t, j| {
        if (t.is("$") or t.is("__blaze_enter") or (t.is("crate") and at(ts, j + 1, "::"))) return null;
        if (t.is("!") and lang.isIdentStart(ts[j - 1].text[0])) return null;
    }
    const signature = s[ts[i].start..ts[body].start];
    const block = s[ts[body].start..ts[end].end];
    const vis: S = if (public) "pub " else "";
    if (trace) {
        if (!empty and !skip) return null;
        return .{ .end = end + 1, .text = try std.fmt.allocPrint(a, "{s}{s}{{ let __blaze_enter = ::tracing::info_span!(\"{s}\").entered(); {s} }}", .{ vis, signature, ts[i + 1].text, block }) };
    }
    const testing = name.is("test");
    var multi = !testing;
    if (!empty) {
        if (args.len != 5 or !args[0].is("(") or !args[1].is("flavor") or !args[2].is("=") or !args[4].is(")")) return null;
        if (args[3].is("\"current_thread\"")) multi = false else if (args[3].is("\"multi_thread\"")) multi = true else return null;
    }
    return .{ .end = end + 1, .text = try std.fmt.allocPrint(a, "{s}{s}{s}{{ ::tokio::runtime::Builder::{s}().enable_all().build().expect(\"Failed building the Runtime\").block_on(async {s}) }}", .{
        if (testing) @as(S, "#[::core::prelude::v1::test] ") else "", vis, signature, if (multi) @as(S, "new_multi_thread") else "new_current_thread", block,
    }) };
}

// Restrict fields to explicitly qualified primitive types. Their Unpin proof
// makes Pin::new and get_mut sufficient without unchecked projections.
const primitives = std.StaticStringMap(void).initComptime(.{
    .{"bool"}, .{"char"}, .{"usize"}, .{"isize"}, .{"u8"}, .{"u16"}, .{"u32"}, .{"u64"}, .{"u128"}, .{"i8"}, .{"i16"}, .{"i32"}, .{"i64"}, .{"i128"}, .{"f32"}, .{"f64"},
});
fn project(a: A, s: S, ts: Tokens, start: usize) Result {
    if (!at(ts, start, "struct") or !at(ts, start + 2, "{")) return null;
    const name = ts[start + 1].text;
    if (!lang.isIdentStart(name[0]) or std.mem.startsWith(u8, name, "__Blaze")) return null;
    const end = lang.match(ts, start + 2) catch return null;
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(a, s[ts[start].start..ts[start + 2].end]);
    const Field = struct { name: S, ty: S, pinned: bool };
    var fields: std.ArrayList(Field) = .empty;
    var i = start + 3;
    var has_pin = false;
    while (i < end) {
        const pinned = at(ts, i, "#");
        if (pinned) {
            if (!at(ts, i + 1, "[") or !at(ts, i + 2, "pin") or !at(ts, i + 3, "]")) return null;
            i += 4;
            has_pin = true;
        }
        if (i + 2 >= end or !lang.isIdentStart(ts[i].text[0]) or !ts[i + 1].is(":") or !primitives.has(ts[i + 2].text)) return null;
        try fields.append(a, .{ .name = ts[i].text, .ty = ts[i + 2].text, .pinned = pinned });
        try out.appendSlice(a, s[ts[i].start..ts[i + 2].end]);
        try out.append(a, ',');
        i += 3;
        if (i < end) {
            if (!ts[i].is(",")) return null;
            i += 1;
        }
    }
    if (!has_pin) return null;
    try out.appendSlice(a, "} const _: () = { trait __BlazeGuard {} impl<T: ::core::ops::Drop> __BlazeGuard for T {} ");
    try out.print(a, "impl __BlazeGuard for {s} {{}} impl ::core::marker::Unpin for {s} {{}} ", .{ name, name });
    for ([_]bool{ true, false }) |mutable| {
        const qual: S = if (mutable) "mut " else "";
        const suffix: S = if (mutable) "" else "_ref";
        try out.print(a, "struct __BlazeProjection{s}<'p> {{", .{suffix});
        for (fields.items) |f| {
            try out.print(a, "{s}: {s}&'p {s}::core::primitive::{s}{s},", .{ f.name, if (f.pinned) @as(S, "::core::pin::Pin<") else "", qual, f.ty, if (f.pinned) @as(S, ">") else "" });
        }
        try out.print(a, "}} impl {s} {{ fn project{s}<'p>(self: ::core::pin::Pin<&'p {s}Self>) -> __BlazeProjection{s}<'p> {{ let p = self.{s}(); __BlazeProjection{s} {{", .{ name, suffix, qual, suffix, if (mutable) @as(S, "get_mut") else "get_ref", suffix });
        for (fields.items) |f| {
            try out.print(a, "{s}: {s}&{s}p.{s}{s},", .{ f.name, if (f.pinned) @as(S, "::core::pin::Pin::new(") else "", qual, f.name, if (f.pinned) @as(S, ")") else "" });
        }
        try out.appendSlice(a, "} } } ");
    }
    try out.appendSlice(a, "};");
    return .{ .text = out.items, .end = end + 1 };
}

test "attribute patches preserve bodies and decline span-sensitive calls" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = struct { input: S, expected: ?S };
    for ([_]Case{
        .{ .input = "#[tokio::test] async fn work() {}", .expected = "new_current_thread" },
        .{ .input = "#[tracing::instrument] fn work() -> u32 { 9 }", .expected = "info_span!(\"work\")" },
        .{ .input = "#[pin_project] struct P { #[pin] x:u32, y:bool }", .expected = "Pin::new(&mut p.x)" },
        .{ .input = "#[instrument] fn work() { line!(); }", .expected = null },
        .{ .input = "#[pin_project] struct P { #[pin] x:Opaque }", .expected = null },
    }) |case| {
        const ts = try lang.tokenize(a, case.input);
        const result = try expand(a, case.input, ts, 0, .{});
        if (case.expected) |part| {
            const r = result orelse return error.NoExpansion;
            try std.testing.expectEqual(ts.len, r.end);
            try std.testing.expect(std.mem.indexOf(u8, r.text, part) != null);
        } else try std.testing.expect(result == null);
    }
}
