//! Expansion through the public transform and execution in the live driver.
const std = @import("std");
const lang = @import("../mod.zig");
const live = @import("../lang_tests.zig").live;
const t = std.testing;
const S = []const u8;

// Match complete token sequences, including literals and punctuation.
fn expansion(src: S, fragments: []const S) !void {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bytes = (try lang.transform(a, src, .{})) orelse return error.NoExpansion;
    errdefer std.debug.print("expansion of {s}:\n{s}\n", .{ src, bytes });
    const tokens = try lang.tokenize(a, bytes);
    for (tokens) |tok| try t.expect(!tok.is("derive"));
    for (fragments) |part| {
        const expected = try lang.tokenize(a, part);
        outer: for (tokens, 0..) |_, i| {
            if (tokens.len - i < expected.len) return error.MissingExpansion;
            for (expected, 0..) |token, j| if (!tokens[i + j].is(token.text)) continue :outer;
            break :outer;
        } else return error.MissingExpansion;
    }
}

const point =
    \\#[derive(Debug,Clone,PartialEq,Default,Hash)]
    \\struct Point { x:i64, y:i64 }
    \\fn main()->i64 {
    \\    let p = Point { x:40, y:2 };
    \\    let q = p.clone();
    \\    if q == p && q != Point::default() { q.x + q.y } else { 1 }
    \\}
;
const mode =
    \\#[derive(Debug,Clone,PartialEq,Default,Hash)]
    \\enum Mode { Fast, #[default] Strict }
    \\fn main()->i64 {
    \\    let m = Mode::default();
    \\    if m.clone() == Mode::Strict && m != Mode::Fast { 42 } else { 1 }
    \\}
;

fn liveExpanded(src: S) !void {
    const code = (try lang.transform(t.allocator, src, .{})) orelse return error.NoExpansion;
    defer t.allocator.free(code);
    try live(code, 42);
}
test "patches JIT struct clone compares fields and rejects default" {
    try expansion(point, &.{ "impl ::core::fmt::Debug for Point", "impl ::core::hash::Hash for Point", "fn clone(&self) -> Self" });
    try live(point, 42);
    try liveExpanded(point);
}
test "patches JIT enum default selects non-first variant and survives clone" {
    try expansion(mode, &.{ "impl ::core::cmp::PartialEq for Mode", "impl ::core::default::Default for Mode" });
    try live(mode, 42);
    try liveExpanded(mode);
}
test "patches leave unsupported input intact" {
    for ([_]S{
        "#[derive(Clone)] struct P { #[cfg(feature=\"x\")] x:i64 }",
        "#[derive(Clone)] enum E { #[cfg(any())] A, B }",
        "#[derive(Debug)] union U { n:u32 }",
        "#[derive(Clone)] struct X { v: $crate::T }",
        "macro_rules! make { () => { #[derive(Clone)] struct P; } }",
        "#[derive(PartialEq)] struct P { x: ty!() }",
    }) |src| {
        const result = try lang.transform(t.allocator, src, .{});
        defer if (result) |s| t.allocator.free(s);
        if (result) |s| try t.expectEqualStrings(src, s);
    }
}
test "patches disabling serde leaves independent derives enabled" {
    const serde = "#[derive(Serialize)] struct Wire { value:u32 }";
    const src = serde ++ " #[derive(Clone)] struct Other { x:u32 }";
    const out = (try lang.transform(t.allocator, src, .{ .patches = .{ .disabled_crates = &.{"serde_derive"} } })) orelse return error.NoExpansion;
    defer t.allocator.free(out);
    try t.expect(std.mem.indexOf(u8, out, serde) != null);
    try t.expect(std.mem.indexOf(u8, out, "#[derive(Clone)]") == null);
    try t.expect(std.mem.indexOf(u8, out, "fn clone") != null);
}
test "patches paste transforms every case modifier" {
    try expansion("paste! { fn [<do_ HTTP :lower _ x :upper _ WideField :snake _ some_name :camel>]() {} }", &.{"fn do_http_X_wide_field_SomeName() {}"});
}

test "patches serde field names and defaults follow the serialized schema" {
    try expansion(
        \\#[derive(Serialize,Deserialize)] #[serde(rename_all="camelCase")]
        \\struct Wire { #[serde(default)] user_id:u32, #[serde(skip)] hidden:u32 }
    , &.{
        "__s.serialize_struct(\"Wire\", 1)?",
        "::serde::ser::SerializeStruct::serialize_field(&mut __state, \"userId\", __f0)?",
        "hidden: ::core::default::Default::default()",
        "__d.deserialize_struct(\"Wire\", &[\"userId\",], __Visitor0)",
    });
}
test "patches thiserror display and conversion" {
    try expansion(
        \\#[derive(Error)] enum Fault { #[error("bad")] Bad(#[from] Cause) }
    , &.{ "impl ::core::fmt::Display for Fault", "\"bad\"", "impl ::core::convert::From<Cause> for Fault { fn from(__v: Cause) -> Self { Self::Bad(__v) } }" });
}
test "patches bytemuck, derive_more and strum implementations" {
    try expansion("#[repr(C)] #[derive(Zeroable,Pod)] struct Bytes { x:u32 }", &.{ "unsafe impl ::bytemuck::Zeroable for Bytes where u32: ::bytemuck::Zeroable {}", "unsafe impl ::bytemuck::Pod for Bytes" });
    try expansion("#[derive(From)] struct Id(u32);", &.{"impl ::core::convert::From<u32> for Id { fn from(__v: u32) -> Self { Self(__v) } }"});
    try expansion("#[derive(EnumCount)] enum Kind {One,Two}", &.{"impl ::strum::EnumCount for Kind { const COUNT: usize = 2; }"});
}

test "patches marker bounds and ordering use tuple fields" {
    try expansion("#[derive(Clone,Copy,PartialEq,Eq,PartialOrd,Ord)] struct Pair(i32,u8);", &.{
        "impl ::core::marker::Copy for Pair where i32: ::core::marker::Copy, u8: ::core::marker::Copy {}",
        "impl ::core::cmp::Eq for Pair where i32: ::core::cmp::Eq, u8: ::core::cmp::Eq {}",
        "::core::cmp::PartialOrd::partial_cmp(&self.0, &__other.0)",
        "::core::cmp::Ord::cmp(&self.1, &__other.1)",
    });
}

test "patches serde enum aliases are read but canonical names are written" {
    try expansion(
        \\#[derive(Serialize,Deserialize)] enum Event {
        \\  #[serde(rename="ready",alias="waiting")] Ready, Data(u32)
        \\}
    , &.{
        "__s.serialize_unit_variant(\"Event\", 0, \"ready\")",
        "\"ready\" | \"waiting\" => ::core::result::Result::Ok(__Key(0))",
        "0 => __v.unit_variant().map(|_| Event::Ready)",
        "__v.newtype_variant().map(Event::Data)",
    });
}

test "patches skip comments literals and disabled files without allocation" {
    var empty = std.heap.FixedBufferAllocator.init(&.{});
    try t.expect(try lang.transform(empty.allocator(),
        \\// paste! { [<x y>] }
        \\const S: &str = r#"#[derive(Clone)] struct T;"#;
    , .{}) == null);
    try t.expect(try lang.transform(empty.allocator(), point, .{ .patches = .{ .disable_all = true } }) == null);
}
test "patches JIT debug and hash inspect derived fields" {
    const src =
        \\use std::hash::{Hash, Hasher};
        \\#[derive(Debug,Clone,PartialEq,Default,Hash)] struct Point { x:i64,y:i64 }
        \\struct H(u64);
        \\impl Hasher for H {
        \\ fn write(&mut self, bytes:&[u8]) { for &b in bytes {self.0 = self.0.wrapping_add(b as u64);} }
        \\ fn finish(&self)->u64 {self.0}
        \\}
        \\fn digest<T:Hash>(p:&T)->u64 {let mut h=H(0); p.hash(&mut h); h.finish()}
        \\fn main()->i64 {
        \\ let p=Point{x:40,y:2}; let q=p.clone();
        \\ if format!("{:?}",q).contains("40") && digest(&q)==digest(&p) && digest(&q)!=digest(&Point::default()) {42} else {1}
        \\}
    ;
    try live(src, 42);
    try liveExpanded(src);
}

test "disabled derive keeps its helpers on a shared item" {
    const src = "#[derive(Serialize,Clone)] struct Wire { #[serde(skip)] value:u32 }";
    const out = (try lang.transform(t.allocator, src, .{ .patches = .{ .disabled_crates = &.{"serde_derive"} } })) orelse return error.NoExpansion;
    defer t.allocator.free(out);
    try t.expect(std.mem.indexOf(u8, out, "#[derive(Serialize)]") != null);
    try t.expect(std.mem.indexOf(u8, out, "#[serde(skip)]") != null);
    try t.expect(std.mem.indexOf(u8, out, "fn clone") != null);
}

test "patch statistics count only committed implementations" {
    var stats: lang.registry.ComptimePatchStats = .{};
    const out = (try lang.transform(t.allocator, "#[derive(Serialize,Clone)] struct Unit;", .{
        .stats = &stats,
        .patches = .{ .versions = &.{.{ .crate_name = "serde_derive", .version = "2.0.0" }} },
    })) orelse return error.NoExpansion;
    defer t.allocator.free(out);
    try t.expectEqual(1, stats.hits);
    try t.expectEqual(1, stats.declined);
    try t.expectEqual(lang.registry.Declined.version, stats.last_decline.?);
}

test "primitive conversions use declared discriminants" {
    try expansion("#[repr(u8)] #[derive(IntoPrimitive, TryFromPrimitive, FromRepr)] enum State { Cold=2, Hot=9 }", &.{
        "impl ::core::convert::From<State> for u8",
        "impl ::num_enum::TryFromPrimitive for State",
        "if number == Self::Hot as u8 { return ::core::option::Option::Some(Self::Hot); }",
    });
}
