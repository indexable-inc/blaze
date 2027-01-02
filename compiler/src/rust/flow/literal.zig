//! The same closed call for early evaluation and the promoted codegen operand.
const A = @import("std").mem.Allocator;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const hir = @import("../body/hir.zig");
const g = @import("graph.zig");
const T = ty.Term;
const Literal = @import("../types/query.zig").Literal;

pub fn scalar(ts: ty.Types, input: T, value: Literal) !g.Operand {
    return .{ .constant = .{ .ty = input, .value = switch (value) {
        .text => |text| .{ .bytes = .{ .text = text, .kind = .str } },
        .number => |bits| .{ .term = try numbers.integerTerm(ts, input, bits) },
    } } };
}

pub const Call = struct {
    function: T,
    input: T,
    output: T,

    pub fn init(ts: ty.Types, q: anytype, function: T) !Call {
        const f = ts.get(function).fn_def;
        const sig = try @import("../types/fold.zig").substErase(ts, (try q.signature(f.def)).sig, f.args);
        const terms = ts.items(ts.field(sig, .sig, .tys));
        if (terms.len != 2) return error.InvalidLiteralSignature;
        return .{ .function = function, .input = terms[0].term(), .output = terms[1].term() };
    }

    pub fn body(call: Call, a: A, ts: ty.Types, owner: ids.Def, result: T, value: Literal, origin: hir.Origin) !g.Body {
        const borrow = result != call.output;
        if (borrow and (ts.tag(result) != .ref or ts.get(result).ref.ty != call.output)) {
            return error.InvalidLiteralResult;
        }
        const dest = g.Place.of(if (borrow) @fromBackingInt(1) else .ret);
        const locals = try a.alloc(g.LocalInfo, if (borrow) 2 else 1);
        locals[0] = .{ .ty = result, .mutable = true, .origin = origin };
        if (borrow) locals[1] = .{ .ty = call.output, .mutable = false, .origin = origin };
        const blocks = try a.alloc(g.BlockInfo, 2);
        blocks[0] = .{ .origin = origin, .statements = .{}, .terminator = .{ .call = .{
            .callee = .{ .constant = .{ .ty = call.function, .value = .zero_sized } },
            .args = .{ .len = 1 },
            .dest = dest,
            .target = @fromBackingInt(1),
            .unwind = .unreachable_,
        } } };
        blocks[1] = .{ .origin = origin, .statements = .{ .len = @intFromBool(borrow) }, .terminator = .return_ };
        return .{
            .phase = .lowered,
            .owner = owner,
            .args = 0,
            .locals = locals,
            .blocks = blocks,
            .operands = try a.dupe(g.Operand, &.{try scalar(ts, call.input, value)}),
            .statements = if (borrow)
                try a.dupe(
                    g.Statement,
                    &.{.{ .assign = .{
                        .place = .of(.ret),
                        .value = .{ .ref = .{ .place = dest, .region = .erased, .kind = .shared } },
                    } }},
                )
            else
                &.{},
            .statement_origins = if (borrow) try a.dupe(hir.Origin, &.{origin}) else &.{},
            .projections = &.{},
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
    }
};
