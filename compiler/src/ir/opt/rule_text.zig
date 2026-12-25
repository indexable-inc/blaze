//! The text of rewrite rules, in the files of `learned/`. A line is a key and `LEFT => RIGHT`, with ` if CONDITION`
//! behind it where the rule does not always hold, and `#` starts a remark. A side is a name, a number, `W` for the
//! width of a word, or `(head argument..)`. `rules.zig` and `vector_rules.zig` say what the names are. Lean reads the
//! same text (`packages/proofs/BlazeIr/Table.lean`).
//! What is known about a rule stands below it, two spaces in. The compiler needs none of it.
const std = @import("std");
const mem = std.mem;
const testing = std.testing;

/// `inverse` is a form of `(not x)`, and `wrong` a mistake that the tests and Lean must find.
pub const Key = enum { rule, inverse, wrong };

/// `proof THEOREM`: the theorem in `BlazeIr` that proves it, where the tactic `rule` does not.
/// `saves ROW PERCENT ..`: executed instructions that it saved in these programs of the race when it came in.
/// `seen all`: no program was held back when it was found, so what it saves there does not show that it is general.
const Fact = enum { proof, saves, seen };

/// `text` is all that stands behind the key.
pub const Line = struct { text: []const u8, lhs: []const u8, rhs: []const u8, when: ?[]const u8 };

/// The lines of a file with this key, in their order.
pub fn lines(comptime file: []const u8, comptime key: Key) []const Line {
    comptime {
        @setEvalBranchQuota(100_000);
        var out: []const Line = &.{};
        var above = false;
        var rest = mem.splitScalar(u8, file, '\n');
        while (rest.next()) |line| {
            if (line.len == 0 or line[0] == '#') continue;
            if (mem.startsWith(u8, line, "  ")) {
                const words = line[2..];
                if (!above) @compileError("no rule stands above " ++ line);
                _ = @field(
                    Fact,
                    words[0 .. mem.findScalar(u8, words, ' ') orelse
                        @compileError("a fact has a key and a value: " ++ line)],
                );
                continue;
            }
            above = true;
            const space = mem.findScalar(u8, line, ' ') orelse @compileError("a line has a key and a rule: " ++ line);
            if (@field(Key, line[0..space]) != key) continue;
            const text = line[space + 1 ..];
            const arrow = mem.find(u8, text, " => ") orelse @compileError("no => in " ++ line);
            const right = text[arrow + 4 ..];
            const behind = mem.find(u8, right, " if ");
            out = out ++
                .{Line{
                    .text = text,
                    .lhs = text[0..arrow],
                    .rhs = right[0 .. behind orelse right.len],
                    .when = if (behind) |at| right[at + 4 ..] else null,
                }};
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
                    return if (mem.eql(u8, word, "W"))
                        .width
                    else
                        .{ .word = std.fmt.parseInt(u64, word, 0) catch
                            @compileError("no name and no number: " ++ word) };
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

test "what is known about a rule stands below it and is no rule" {
    const text =
        "# a remark\nrule (add x 0) => x\n  saves time 0.10 toml 2\n  seen all\nwrong (sub x y) => x if (cmp_ne A 0)\n\nrule (sub x 0) => x\n  proof sub_zero\n";
    const rules = comptime lines(text, .rule);
    try testing.expectEqual(2, rules.len);
    try testing.expectEqualStrings("(add x 0) => x", rules[0].text);
    try testing.expectEqualStrings("(sub x 0)", rules[1].lhs);
    const wrong = comptime lines(text, .wrong);
    try testing.expectEqualStrings("(cmp_ne A 0)", wrong[0].when.?);
}
