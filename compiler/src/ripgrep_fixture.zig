//! Host tool. Zig publishes the output directory only after every checksum passes.
const std = @import("std");
const fetch = @import("store/gh_fetch.zig");

// The upstream tree used by the 105-file corpus tests (Cargo.toml 16.0.0).
const commit = "4a51093f78bfbef86d89275f4916fd6b6039fe9e";
const digest = "a35ff7ff910401d2e9445017a4226a7eb407a73c4583ff611b46e9e4d76aef21";

pub fn main(init: std.process.Init) !void {
    const arena = init.arena.allocator();
    const args = try init.minimal.args.toSlice(arena);
    const root = args[1];
    const cargo = args[2];
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(init.io, root);
    try fetch.extract(arena, init.io, root, "https://codeload.github.com/BurntSushi/ripgrep/tar.gz/" ++ commit, digest);
    const lock = try std.fs.path.join(arena, &.{ root, "Cargo.lock" });
    const bytes = try cwd.readFileAlloc(init.io, lock, arena, .limited(1024 * 1024));
    _ = try fetch.fetchLocked(arena, init.io, cargo, bytes);
}
