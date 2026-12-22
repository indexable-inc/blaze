//! The sources that examples are taken from. A crate out of an image has none, so each file is read once and kept until
//! the program ends.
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
    if (read.get(text.file)) |bytes| return bytes;
    const a = arena.allocator();
    const bytes = try text.read(a, @import("../project/files.zig").again);
    try read.put(a, try a.dupe(u8, text.file), bytes);
    return bytes;
}
