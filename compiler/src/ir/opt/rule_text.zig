//! The text of a side of a rewrite rule: a name, or `(head argument..)`. `rules.zig` and `vector_rules.zig` say what
//! the names are. Lean reads the same text (`packages/proofs/BlazeIr/Table.lean`).

/// `Head` has `parse`, from its name, and `arity`.
pub fn Text(comptime Leaf: type, comptime Head: type) type {
    return struct {
        pub const Term = union(enum) { leaf: Leaf, node: struct { head: Head, args: []const Term } };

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
                if (!nested) return .{ .leaf = @field(Leaf, word) };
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
                .node => |node| for (node.args) |arg| {
                    if (uses(arg, leaf)) break true;
                } else false,
            };
        }
    };
}
