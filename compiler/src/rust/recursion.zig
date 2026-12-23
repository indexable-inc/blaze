//! How deep the answer to one question may lead: `#![recursion_limit = "N"]`, a rule of Rust. How deep written code
//! may nest is `nesting.zig`'s.
const std = @import("std");
const nesting = @import("nesting.zig");

/// rustc's, for a crate that does not say.
pub const default = 128;

/// How many goals may be open at once. rustc's solver goes twice as deep as the crate says below the goal it is asked.
pub fn goals(limit: usize) usize {
    return @min(limit * 2 + 1, nesting.limit);
}

/// Of the crate whose question `q` answers: a dependency's body has the limit of its own crate, whoever asks.
/// Of the program's root for an instance, which no crate alone decides.
pub fn of(q: anytype) usize {
    const Q = std.meta.Child(@TypeOf(q));
    if (comptime !@hasField(Q, "db") or !@hasField(Q, "current")) return default;
    if (q.stack.items.len != 0) return at(q, q.stack.items[q.stack.items.len - 1].def.crate);
    return q.program_limit orelse at(q, @backingInt(q.current));
}

fn at(q: anytype, crate: usize) usize {
    return if (crate < q.db.offsets.len) ofCrate(q.db.crates.inReuseKey()[crate]) else default;
}

/// A thread's stack holds `nesting.limit` steps, so a crate that asks for more gets that.
pub fn ofCrate(c: anytype) usize {
    if (comptime !@hasField(std.meta.Child(@TypeOf(c)), "builtins")) return default;
    return @min(c.builtins.attributes.recursion_limit orelse default, nesting.limit);
}
