//! The text of rewrite rules, in the files of `learned/`. A line is a key and `LEFT => RIGHT`, with ` if CONDITION`
//! behind it where the rule does not always hold, and `#` starts a remark. A side is a name, a number, `W` for the
//! width of a word, or `(head argument..)`. `rules.zig` and `vector_rules.zig` say what the names are. Lean reads the
//! same text (`packages/proofs/BlazeIr/Table.lean`).
const std = @import("std");

/// `inverse` is a form of `(not x)`, and `wrong` a mistake that the tests and Lean must find.
pub const Key = enum { rule, inverse, wrong };

/// `text` is all that stands behind the key.
pub const Line = struct { text: []const u8, lhs: []const u8, rhs: []const u8, when: ?[]const u8 };

/// The lines of a file with this key, in their order.
pub fn lines(comptime file: []const u8, comptime key: Key) []const Line {
    comptime {
        @setEvalBranchQuota(100_000);
        var out: []const Line = &.{};
        var rest = std.mem.splitScalar(u8, file, '\n');
        while (rest.next()) |line| {
            if (line.len == 0 or line[0] == '#') continue;
            const space = std.mem.findScalar(u8, line, ' ') orelse @compileError("a line has a key and a rule: " ++ line);
            if (@field(Key, line[0..space]) != key) continue;
            const text = line[space + 1 ..];
            const arrow = std.mem.find(u8, text, " => ") orelse @compileError("no => in " ++ line);
            const right = text[arrow + 4 ..];
            const behind = std.mem.find(u8, right, " if ");
            out = out ++ .{Line{ .text = text, .lhs = text[0..arrow], .rhs = right[0 .. behind orelse right.len], .when = if (behind) |at| right[at + 4 ..] else null }};
        }
        if (out.len == 0) @compileError("no line starts with " ++ @tagName(key));
        return out;
    }
}

/// `Head` has `parse`, from its name, and `arity`.
pub fn Text(comptime Leaf: type, comptime Head: type) type {
    return struct {
        pub const Term = union(enum) { leaf: Leaf, word: u64, width, node: struct { head: Head, args: []const Term } };

        pub fn parse(comptime text: []const u8) Term {
            comptime {
                @setEvalBranchQuota(10_000);
                var at: usize = 0;
                const term = parseAt(text, &at);
                if (at != text.len) @compileError("trailing text: " ++ text);
                return term;
            }
        }

        fn parseAt(comptime text: []const u8, comptime at: *usize) Term {
            comptime {
                const nested = text[at.*] == '(';
                if (nested) at.* += 1;
                const start = at.*;
                while (at.* < text.len and text[at.*] != ' ' and text[at.*] != ')') at.* += 1;
                const word = text[start..at.*];
                if (!nested) {
                    if (@hasField(Leaf, word)) return .{ .leaf = @field(Leaf, word) };
                    return if (std.mem.eql(u8, word, "W")) .width else .{ .word = std.fmt.parseInt(u64, word, 0) catch @compileError("no name and no number: " ++ word) };
                }
                const head = Head.parse(word);
                var args: [head.arity()]Term = undefined;
                for (&args) |*arg| {
                    if (text[at.*] != ' ') @compileError("missing argument: " ++ text);
                    at.* += 1;
                    arg.* = parseAt(text, at);
                }
                if (text[at.*] != ')') @compileError("expected ): " ++ text);
                at.* += 1;
                const fixed = args;
                return .{ .node = .{ .head = head, .args = &fixed } };
            }
        }

        pub fn uses(comptime t: Term, comptime leaf: Leaf) bool {
            return switch (t) {
                .leaf => |l| l == leaf,
                .word, .width => false,
                .node => |node| for (node.args) |arg| {
                    if (uses(arg, leaf)) break true;
                } else false,
            };
        }
    };
}
