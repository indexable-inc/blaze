//! Whether memory filled with one byte may be read as a type, for `mem::zeroed` and `mem::uninitialized`.
//! The answers are rustc's, which stay lax on purpose: programs run that hold such arrays, unions and payloads.
const std = @import("std");
const ty = @import("../types/ty.zig");
const layouts = @import("mod.zig");

/// `uninitialized` fills memory with ones, so that bools and most pointers still pass.
pub const Fill = enum { zero, one };

pub fn allows(cache: anytype, t: ty.Ty, fill: Fill) anyerror!bool {
    const ts = cache.types;
    const l = try cache.get(t);
    if (l.uninhabited) return false;
    const kind = ts.get(t);
    const tagged = kind == .adt and (l.tag == .direct or l.tag == .niche);
    // An aggregate only repeats the free values of a field, which may be an array's.
    if ((l.class != .aggregate or tagged) and !holds(l.niche, fill)) return false;
    switch (kind) {
        .prim, .fn_ptr, .fn_def, .array, .pattern => return true,
        // A vtable is an object too.
        .ptr => |p| return try cache.metadata(p.ty) != .vtable,
        .ref => |r| return try cache.metadata(r.ty) != .vtable and try dereferences(cache, r.ty),
        .via => |x| return allows(cache, x.ty, fill),
        .tuple => |x| {
            for (ts.items(x.elems)) |e| if (!try allows(cache, e.term(), fill)) return false;
            return true;
        },
        .closure, .coroutine_closure => {
            for (try cache.captures(t)) |x| if (!try allows(cache, x, fill)) return false;
            return true;
        },
        // The rest of a frame is storage, which may hold anything.
        .coroutine => return true,
        .adt => |x| {
            const def = try cache.items.adt(x.def);
            if (def.kind == .union_ or tagged or l.class == .vector) return true;
            if (def.flags.owned_box and !try dereferences(cache, ts.items(x.args)[0].term())) return false;
            const variant = if (def.kind != .enum_) 0 else if (l.tag == .single) l.tag.single else return true;
            for (def.variants[variant].fields) |f| if (!try allows(cache, try cache.fieldType(f, x.args), fill)) return false;
            return true;
        },
        else => return error.GapInitialValue,
    }
}

/// Neither fill is the address of an object, or aligned to more than a byte.
fn dereferences(cache: anytype, pointee: ty.Ty) anyerror!bool {
    const l = try cache.get(pointee);
    return l.size == 0 and l.alignment == 1;
}

fn holds(n: layouts.Niche, fill: Fill) bool {
    if (n.width == 0) return true;
    const ones: u128 = 0x01010101010101010101010101010101;
    const v = if (fill == .zero) 0 else ones & layouts.mask(n.width);
    return if (n.start <= n.end) n.start <= v and v <= n.end else v >= n.start or v <= n.end;
}
