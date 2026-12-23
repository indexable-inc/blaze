//! The two continuations of a returned value. Read their payload types from
//! the instantiated branch result, so the carrier can be a user's type.
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");

pub const Try = struct {
    branch: ty.Ty,
    flow: ty.Ty,
    success: ty.Ty,
    residual: ty.Ty,
    from_output: ty.Ty,
    from_residual: ty.Ty,
    proceed: u32,
    stop: u32,
};

pub fn collect(solver: anytype, output: ty.Ty) !?Try {
    const q = solver.q;
    const ts = solver.ts;
    const tr = q.lang(.Try) orelse return null;
    const branch = q.lang(.branch) orelse return null;
    const args = try ts.list(&.{.of(.ty, output)});
    if (try solver.selectImpl(tr, args) == null) return null;
    const from = q.lang(.from_output) orelse return error.GapOperatorSignature;
    const convert = q.lang(.from_residual) orelse return error.GapOperatorSignature;
    if (q.parent(branch) != tr or q.parent(from) != tr) return error.GapOperatorSignature;

    const sig = try fold.substErase(ts, (try q.signature(branch)).sig, args);
    const terms = ts.items(ts.field(sig, .sig, .tys));
    if (terms.len != 2) return error.GapOperatorSignature;
    var flow = terms[1].term();
    switch ((try solver.normalize(&flow)).status) {
        .yes => {},
        .no, .ambiguous => return error.GapOperatorSignature,
        .overflow => return error.SolverOverflow,
    }
    const carrier = ts.get(flow);
    if (carrier != .adt) return error.GapOperatorSignature;
    const variants = (try q.adt(carrier.adt.def)).variants;
    if (variants.len != 2) return error.GapOperatorSignature;
    var proceed: ?u32 = null;
    var stop: ?u32 = null;
    for (variants, 0..) |variant, i| {
        if (variant.fields.len != 1) return error.GapOperatorSignature;
        const lang = q.langOf(variant.def) orelse return error.GapOperatorSignature;
        if (lang == .Continue) proceed = @intCast(i);
        if (lang == .Break) stop = @intCast(i);
    }
    const yes = proceed orelse return error.GapOperatorSignature;
    const no = stop orelse return error.GapOperatorSignature;
    const success = try fold.substErase(ts, try q.typeOf(variants[yes].fields[0]), carrier.adt.args);
    const residual = try fold.substErase(ts, try q.typeOf(variants[no].fields[0]), carrier.adt.args);
    const conversion = try ts.list(&.{ .of(.ty, output), .of(.ty, residual) });
    return .{
        .branch = try ts.make(.{ .fn_def = .{ .def = branch, .args = args } }),
        .flow = flow,
        .success = success,
        .residual = residual,
        .from_output = try ts.make(.{ .fn_def = .{ .def = from, .args = args } }),
        .from_residual = try ts.make(.{ .fn_def = .{ .def = convert, .args = conversion } }),
        .proceed = yes,
        .stop = no,
    };
}
