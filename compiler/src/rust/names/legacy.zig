//! `#[rustc_legacy_const_generics(1)]`: a call from another crate may write const arguments among the values,
//! as in `vget_lane_u64(v, 0)`. Names and body lowering both ask here, so that they agree on each argument.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const Crate = @import("crate.zig").Crate;

pub const Legacy = struct {
    target: ids.Def,
    /// The places of the const arguments, first parameter first.
    positions: []const u8,

    pub fn has(l: Legacy, i: usize) bool {
        return i <= std.math.maxInt(u8) and std.mem.findScalar(u8, l.positions, @intCast(i)) != null;
    }

    /// The const parameter that argument `i` gives.
    pub fn param(l: Legacy, c: *const Crate, i: usize) ?ids.Def {
        var left = std.mem.findScalar(u8, l.positions, std.math.cast(u8, i) orelse return null) orelse return null;
        for (c.children(l.target)) |d| {
            if (c.column(d, .kind) == .param_const) {
                if (left == 0) return d;
                left -= 1;
            }
        }
        return null;
    }
};

/// What a call with this callee may write so. Explicit generic arguments mean the ordinary form.
pub fn of(c: *const Crate, callee: defs.Place, buf: *[16]u8) error{InvalidLegacyConsts}!?Legacy {
    const t = c.ast(callee.buffer);
    if (t.tag(callee.node) != .expr_path) return null;
    const path = t.as(.expr_path, callee.node).path;
    const r = c.path(.{ .buffer = callee.buffer, .node = path }) orelse return null;
    if (r.unresolved != 0 or r.res != .def) return null;
    const target = r.res.def;
    if (target.owner() == c.options.id or c.column(target, .kind) != .fn_) return null;
    const at = @import("stability.zig").attribute(c, target, "rustc_legacy_const_generics") orelse return null;
    const segments = t.list(t.as(.path, path).segments);
    if (t.as(.segment, segments[segments.len - 1]).args != .none) return null;
    const h = c.home(target);
    const args = h.ast(at.buffer).as(.attr, at.node).args;
    const tokens = h.view(at.buffer).tokens;
    var n: usize = 0;
    for (@backingInt(args.start)..@backingInt(args.end)) |i| {
        if (tokens.tags[i] != .int_lit and tokens.tags[i] != .float_lit) continue;
        if (n == buf.len) return error.InvalidLegacyConsts;
        buf[n] = @import("../syntax/scale.zig").unsigned(u8, h.text(tokens.text.at(i)), 10) catch
            return error.InvalidLegacyConsts;
        n += 1;
    }
    return .{ .target = target, .positions = buf[0..n] };
}
