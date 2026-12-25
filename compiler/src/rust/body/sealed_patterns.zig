//! A pattern takes a field only where a binding takes it. For example,
//! copying one number out of a pair need not move the pair.
const hir = @import("hir.zig");
const typed = @import("typed.zig");
const sealed = @import("sealed.zig");
const Def = @import("../ids.zig").Def;
const nesting = @import("../nesting.zig");

fn takes(c: anytype, t: *const typed.Typed, p: hir.Pat, depth: usize) anyerror!bool {
    if (depth == nesting.limit) return error.PatternDepth;
    const i = @backingInt(p);
    switch (c.b.pats[i]) {
        .wild, .rest, .never, .value, .path, .range => {},
        .bind => |b| {
            switch (t.pat_mode[i]) {
                .ref => |m| if (m == .mut) return true,
                .move => if (!try sealed.copied(c, t.pat_ty[i])) return true,
            }
            if (b.sub.unwrap()) |sub| return takes(c, t, sub, depth + 1);
        },
        .ref => |r| return takes(c, t, r.pat, depth + 1),
        .guard => |g| return takes(c, t, g.pat, depth + 1),
        .tuple, .slice, .or_ => |r| for (c.b.list(r)) |child| {
            if (try takes(c, t, child, depth + 1)) return true;
        },
        .tuple_struct => |x| for (c.b.list(x.elems)) |child| {
            if (try takes(c, t, child, depth + 1)) return true;
        },
        .struct_ => |x| for (c.b.list(x.fields)) |f| {
            if (try takes(c, t, f.pat, depth + 1)) return true;
        },
        .box, .deref, .err => return error.InvalidPattern,
    }
    return false;
}

pub fn useOf(c: anytype, t: *const typed.Typed, p: hir.Pat) !sealed.Use {
    const i = @backingInt(p);
    if (c.b.pats[i] == .bind and c.b.pats[i].bind.sub.unwrap() == null and t.pat_mode[i] == .move) return .value;
    return if (try takes(c, t, p, 0)) .write else .read;
}

fn field(c: anytype, t: *const typed.Typed, owner: Def, f: Def, p: hir.Pat) !?typed.Fault {
    const i = @backingInt(p);
    // Freeze applies before any implicit dereference of the field.
    const ty = if (t.pat_derefs[i].len != 0) t.pat_derefs[i][0] else t.pat_ty[i];
    return sealed.access(c, owner, f, ty, try useOf(c, t, p), c.b.pat_origins[i]);
}

pub fn check(c: anytype, t: *const typed.Typed) !?typed.Fault {
    for (c.b.pats, 0..) |node, i| {
        if (node != .struct_ and node != .tuple_struct) continue;
        if (t.pat_resolution[i] != .variant) continue;
        const owner = c.ts.field(t.pat_ty[i], .adt, .def);
        const adt = try c.q.adt(owner);
        if (!adt.sealed or !try sealed.outside(c, owner)) continue;
        const fields = adt.variants[0].fields;
        if (node == .struct_) {
            for (c.b.list(node.struct_.fields)) |f| {
                const j = try @import("check/mod.zig").fieldIndex(c, owner, fields, f.name) orelse
                    return error.UnknownPatternField;
                if (try field(c, t, owner, fields[j], f.pat)) |fault| return fault;
            }
        } else {
            // Rust checks the constructor even if a rest skips every field.
            if (!sealed.blaze(c) and fields.len != 0) {
                return .{ .origin = c.b.pat_origins[i], .code = .private_constructor };
            }
            const children = c.b.list(node.tuple_struct.elems);
            var j: usize = 0;
            for (children) |child| {
                if (c.b.pats[@backingInt(child)] == .rest) {
                    j += fields.len + 1 - children.len;
                    continue;
                }
                if (try field(c, t, owner, fields[j], child)) |fault| return fault;
                j += 1;
            }
        }
    }
    return null;
}
