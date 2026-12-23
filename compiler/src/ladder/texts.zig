//! The sources that examples are taken from. A finished crate has none, so each file is read once in a run.
const std = @import("std");
const Text = @import("../rust/names/text.zig").Text;
const io = std.Io.Threaded.global_single_threaded.io();

var lock: std.Io.Mutex = .init;
var arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator);
var read: std.StringHashMapUnmanaged([]const u8) = .empty;

pub fn of(text: *const Text) ![]const u8 {
    if (text.bytes) |bytes| return bytes;
    try lock.lock(io);
    defer lock.unlock(io);
    // An edit within a run gives the file another text.
    if (read.get(text.file)) |bytes| if (bytes.len == text.len) return bytes;
    const a = arena.allocator();
    const bytes = try text.read(a, @import("../project/files.zig").again);
    try read.put(a, try a.dupe(u8, text.file), bytes);
    return bytes;
}

/// At the start of a run: the files can have changed since the last one of this process. What was given out stays.
pub fn forget() void {
    lock.lockUncancelable(io);
    defer lock.unlock(io);
    read.clearRetainingCapacity();
}
