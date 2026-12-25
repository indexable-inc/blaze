//! Which constants have a value without being evaluated: most are a literal, or a few put together.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");

/// Straight code that cannot fail. False says nothing.
pub fn sure(q: anytype, b: *const g.Body) bool {
    var at: g.Block = @fromBackingInt(0);
    for (0..b.blocks.len) |_| {
        const block = b.blocks[@backingInt(at)];
        for (b.statements[block.statements.start..][0..block.statements.len]) |s| if (!statement(q, b, s)) return false;
        switch (block.terminator) {
            .return_ => return true,
            .goto => |to| at = to,
            .switch_int,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            .drop,
            .call,
            .tail_call,
            .assert,
            .yield,
            .false_edge,
            .false_unwind,
            => return false,
        }
    }
    return false;
}

fn statement(q: anytype, b: *const g.Body, s: g.Statement) bool {
    return switch (s) {
        .storage_live, .storage_dead, .fake_read, .ascribe, .mention => true,
        .set_discriminant, .assume, .copy_nonoverlapping => false,
        .assign => |x| place(b, x.place) and switch (x.value) {
            .use => |v| operand(q, b, v),
            .ref => |v| named(q, b, v.place),
            .raw_ref => |v| named(q, b, v.place),
            .cast => |v| switch (v.kind) {
                .int_to_int,
                .float_to_int,
                .int_to_float,
                .float_to_float,
                .ptr_to_ptr,
                .fn_ptr_to_ptr,
                .reify_fn,
                .unsafe_fn,
                .closure_fn,
                .unsize,
                .member,
                => operand(q, b, v.value),
                .expose_address, .with_exposed_provenance, .transmute, .dyn_star => false,
            },
            .binary => |v| v.op != .offset and operand(q, b, v.lhs) and operand(q, b, v.rhs),
            .checked => |v| operand(q, b, v.lhs) and operand(q, b, v.rhs),
            .unary => |v| operand(q, b, v.value),
            .aggregate => |v| for (b.operands[v.fields.start..][0..v.fields.len]) |o| {
                if (!operand(q, b, o)) break false;
            } else true,
            .repeat, .thread_local, .unchecked, .discriminant, .size_of, .align_of, .runtime_check => false,
        },
    };
}

/// A place that is not read. What a reference points to is there, because nothing sure makes one from an address.
fn named(q: anytype, b: *const g.Body, p: g.Place) bool {
    const path = b.projection(p);
    if (path.len == 1 and path[0] == .deref) return q.types.tag(b.locals[@backingInt(p.local)].ty) == .ref;
    return place(b, p);
}

fn place(b: *const g.Body, p: g.Place) bool {
    for (b.projection(p)) |x| switch (x) {
        .field, .downcast => {},
        .deref, .index, .constant_index, .subslice => return false,
    };
    return true;
}

/// Whether what is read was written as what it is read as. A field of a union may hold less, or a pointer.
fn whole(q: anytype, b: *const g.Body, p: g.Place) bool {
    var t = b.locals[@backingInt(p.local)].ty;
    for (b.projection(p)) |x| {
        if (x == .field and
            q.types.tag(t) == .adt and
            (q.adt(q.types.get(t).adt.def) catch return false).kind == .union_)
        {
            return false;
        }
        t = g.stepType(q.types, t, x) catch return false;
    }
    return true;
}

fn operand(q: anytype, b: *const g.Body, o: g.Operand) bool {
    const c = switch (o) {
        .copy, .move => |p| return place(b, p) and whole(q, b, p),
        .constant => |c| c,
    };
    return switch (c.value) {
        .zero_sized, .term, .bytes => true,
        // The check of a constant's value looks behind a reference to a static. That of a static's does not.
        .static => q.kind(b.owner) == .static,
        .item => |x| if (x.promoted) |i|
            i < b.promoted.len and x.def == b.owner and sure(q, b.promoted[i])
        else
            // Defer only to a strictly smaller name, so at least one edge of a cycle is checked.
            // Names survive a move that reuses this proof. Definition numbers do not.
            q.kind(x.def) == .const_ and x.args == ty.Term.no_args and
                std.mem.lessThan(u8, q.text(q.name(x.def)), q.text(q.name(b.owner))),
        .assembly => false,
    };
}
