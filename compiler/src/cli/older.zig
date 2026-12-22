//! Which commands of an installed blaze the older compiler serves, `blaze-old` beside this one. This compiler serves
//! all others. `release rows` (tools/release) runs each row's proof with this compiler on every system in the row, and
//! fails when one passes: then delete the row. Without `blaze-old`, as on Linux x86-64, the table does not count.
const std = @import("std");
const builtin = @import("builtin");
const S = []const u8;

pub const file = "blaze-old";

/// A package that `release rows` writes, whose command a proof runs.
pub const Package = enum {
    /// Prints a line, and has a test.
    plain,
    /// Has a build script, and prints what it set.
    script,
    /// Writes a file outside of its package, and so does its test.
    writes,
};

pub const Row = struct {
    command: S,
    systems: enum { all, linux } = .all,
    /// What this compiler does not do.
    why: S,
    proof: []const S,
    package: Package = .plain,

    fn here(r: Row) bool {
        return r.systems == .all or builtin.os.tag == .linux;
    }
};

const absent = "there is no such command";
pub const rows = [_]Row{
    .{ .command = "check", .systems = .linux, .why = "it runs build scripts on macOS only", .proof = &.{"check"}, .package = .script },
    .{ .command = "build", .systems = .linux, .why = "it runs build scripts on macOS only", .proof = &.{"build"}, .package = .script },
    .{ .command = "run", .why = "it confines the program to its own package, without a network", .proof = &.{"run"}, .package = .writes },
    .{ .command = "test", .why = "it confines the tests to their own package, without a network", .proof = &.{"test"}, .package = .writes },
    .{ .command = "ci", .why = absent, .proof = &.{"ci"} },
    .{ .command = "inspect", .why = absent, .proof = &.{ "inspect", "src/main.rs" } },
    .{ .command = "why", .why = absent, .proof = &.{ "why", "src/main.rs" } },
    .{ .command = "explain", .why = absent, .proof = &.{ "explain", "E0308" } },
    .{ .command = "clean", .why = absent, .proof = &.{"clean"} },
    .{ .command = "gc", .why = absent, .proof = &.{"gc"} },
    .{ .command = "completions", .why = absent, .proof = &.{ "completions", "zsh" } },
    .{ .command = "man", .why = absent, .proof = &.{"man"} },
    .{ .command = "prof", .why = absent, .proof = &.{ "prof", "--help" } },
    .{ .command = "query", .why = absent, .proof = &.{ "query", "--help" } },
    .{ .command = "codemod", .why = absent, .proof = &.{ "codemod", "--help" } },
    .{ .command = "rpc", .why = absent, .proof = &.{ "rpc", "--help" } },
    .{ .command = "peer", .why = absent, .proof = &.{ "peer", "--help" } },
    .{ .command = "warm-toolchain", .why = absent, .proof = &.{"warm-toolchain"} },
    // The installer at https://ix.dev/blaze runs it and expects success.
    .{ .command = "toolchain", .why = "it needs a word after it", .proof = &.{"toolchain"} },
};

/// The row that gives `command` to the older compiler on this system.
pub fn row(command: S) ?Row {
    for (rows) |r| if (r.here() and std.mem.eql(u8, r.command, command)) return r;
    return null;
}

test "older: a command has one row, and check is this compiler's on macOS" {
    const t = std.testing;
    for (rows, 0..) |r, i| {
        try t.expect(r.proof.len != 0 and std.mem.eql(u8, r.proof[0], r.command));
        for (rows[0..i]) |other| try t.expect(!std.mem.eql(u8, r.command, other.command));
    }
    if (builtin.os.tag == .macos) try t.expectEqual(null, row("check"));
    try t.expectEqual(null, row("--version"));
}
