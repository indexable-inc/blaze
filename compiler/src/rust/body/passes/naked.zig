//! `#[naked]`: the body is one `naked_asm!` and nothing else, since no code sets up a frame for it.
const std = @import("std");
const hir = @import("../hir.zig");
const Fault = @import("../typed.zig").Fault;
const data = @import("../../items/data.zig");

/// What does not change the code around the text.
const allowed: []const []const u8 = &.{
    "naked",     "cfg",         "cfg_attr",        "test", "ignore",                    "should_panic",
    "bench",     "allow",       "warn",            "deny", "forbid",                    "deprecated",
    "must_use",  "cold",        "export_name",     "repr", "linkage",                   "link_section",
    "no_mangle", "rustc_align", "instruction_set", "doc",  "rustc_std_internal_symbol",
};

pub fn check(q: anytype, b: *const hir.Body) !?Fault {
    const kind = q.kind(b.owner);
    const naked = (kind == .fn_ or kind == .assoc_fn) and data.hasAttribute(q, b.owner, .naked);
    const only = if (naked) text(b) else null;
    for (b.exprs, 0..) |n, i| {
        if (n != .asm_ or n.asm_.kind == .global) continue;
        // `asm!` relies on the frame that a naked function does not have, and `naked_asm!` on the caller's.
        if ((n.asm_.kind == .naked) != naked) return .{ .code = .misplaced_assembly, .origin = b.expr_origins[i] };
    }
    if (!naked) return null;
    for (b.params) |p| switch (b.pats[@backingInt(p)]) {
        .wild => {},
        .bind => |x| if (x.sub != .none or x.mode != @TypeOf(x.mode){})
            return .{ .code = .naked_parameter, .origin = b.pat_origins[@backingInt(p)] },
        else => return .{ .code = .naked_parameter, .origin = b.pat_origins[@backingInt(p)] },
    };
    if (only == null) return .{ .code = .naked_body, .origin = b.expr_origins[@backingInt(b.value)] };
    if (data.attributeOutside(q, b.owner, allowed)) |name| {
        if (std.mem.eql(u8, name, "target_feature")) return error.GapNakedTargetFeature;
        return .{ .code = .naked_attribute, .origin = b.expr_origins[@backingInt(b.value)] };
    }
    // The text would rely on a convention that is not written down. rustc wants a feature for it.
    if (q.types.field((try q.signature(b.owner)).sig, .sig, .abi) == .empty) return error.GapNakedRustAbi;
    return null;
}

/// The one block of assembly, if there is nothing beside it.
fn text(b: *const hir.Body) ?hir.Expr {
    var e = b.value;
    while (true) switch (b.exprs[@backingInt(e)]) {
        .asm_ => return e,
        .block => |x| {
            if (x.labelled or x.with) return null;
            var found = x.tail.unwrap();
            for (b.list(x.stmts)) |s| switch (s) {
                .item => {},
                .let => return null,
                .expr => |v| {
                    if (found != null) return null;
                    found = v.value;
                },
            };
            e = found orelse return null;
        },
        else => return null,
    };
}
