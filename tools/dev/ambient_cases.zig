const std = @import("std");

pub fn cases(comptime ambient: type) !void {
    const check = struct {
        fn sites(path: []const u8, source: []const u8, comptime expected: anytype) !void {
            var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
            defer arena.deinit();
            const file = try ambient.scan(arena.allocator(), path, source);
            try std.testing.expectEqual(expected.len, file.sites.items.len);
            inline for (expected, 0..) |pair, i| {
                const site = file.sites.items[i];
                try std.testing.expectEqual(pair[0], site.line);
                try std.testing.expectEqual(@as(@TypeOf(site.col), pair[1]), site.col);
            }
        }
    }.sites;
    const lib = "crates/demo/src/lib.rs";
    try check(lib,
        \\use std::fs; use std::path::Path;
        \\use crate::std::fs;
        \\use crate::{std::fs, other};
        \\use ::std::time;
        \\extern crate std;
        \\fn f() { bstd::fs::Dir; blaze_std::path::Path; }
    , .{ .{ 1, .standard }, .{ 4, .standard }, .{ 5, .standard } });
    try check(lib,
        \\// std::time::Instant::now()
        \\/* outer /* nested */ std::env::var("X") */
        \\let s = "\"std::path\" env::var(";
        \\let t = br##"std::fs "#
        \\Instant::now()"##;
        \\let q = '"'; std::fs::read(p);
    , .{.{ 6, .standard }});
    try check(lib,
        \\fn f() { Instant::now(); bstd::Io::native(w); }
        \\#[cfg(test)]
        \\mod tests { fn g() { std::time::Instant::now(); testing::os(); } }
        \\#[test] fn check() { std::env::var("X"); }
        \\#[cfg(test)] use std::fs;
        \\#[cfg(not(test))] fn live() { testing::native(); }
    , .{ .{ 1, .clock }, .{ 1, .world }, .{ 6, .test_root } });
    try check(lib,
        \\let t = x.now(); let u = c.system_wall_ns();
        \\pub fn system_wall_ns() -> u64 { 0 }
        \\let f = Instant::now;
        \\assert!(ok(std::env::var("X")));
        \\let w = system_wall_ns(); let n = now();
        \\getrandom(); SipKey::random(); process::exit(1);
    , .{ .{ 4, .standard }, .{ 4, .env }, .{ 5, .clock }, .{ 6, .random }, .{ 6, .random }, .{ 6, .exit } });
    const entry =
        \\fn helper() -> &'static Os {
        \\    Os::process()
        \\}
        \\fn main() {
        \\    let os = blaze_core::Os::process();
        \\}
    ;
    try check("crates/demo/src/main.rs", entry, .{.{ 2, .world }});
    try check("crates/demo/examples/x.rs", entry, .{.{ 2, .world }});
    try check(lib, entry, .{ .{ 2, .world }, .{ 5, .world } });
    try check(lib,
        \\fn main(cx: &Cx, io: bstd::Io) -> R { r() }
        \\fn other(io: Io) {}
        \\mod m { pub fn main(cx: &Cx, out: Out, data: Dir<ReadOnly>) {} }
        \\const T: &str = "fn main(cx: &Cx, io: Io)";
        \\fn main(_: &mut Io, n: IoKind) {}
    , .{ .{ 1, .world }, .{ 5, .world } });
    const refs =
        \\fn bad(io: &Io) {}
        \\fn bad_path(io: &'a bstd::io::Io) {}
        \\struct Bad<'a> { io: &'a Io }
        \\fn good(out: &Out, fs: &Fs) {}
    ;
    try check(lib, refs, .{ .{ 1, .world }, .{ 2, .world }, .{ 3, .world } });
    try check("crates/blaze-std/src/lib.rs", refs, .{});
    try check(lib,
        \\pub fn home() -> Option<std::ffi::OsString> {
        \\    std::env::var_os("HOME")
        \\}
    , .{ .{ 1, .standard }, .{ 2, .standard }, .{ 2, .env } });
}
