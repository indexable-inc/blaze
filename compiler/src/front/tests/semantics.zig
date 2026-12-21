const std = @import("std");
const testing = std.testing;
const parser = @import("../parser/mod.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
const resolve = @import("../../sema/resolve/mod.zig");
const typeck = @import("../../sema/typeck.zig");

pub fn negativeImpl() !void {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe", "trait Send {} struct T; impl !Send for T {}");
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    const ast = &ws.files.items(.ast)[0];
    try testing.expectEqual(3, ast.rootItems().len);
    const node = ast.rootItems()[2];
    try testing.expect(ast.isNegativeImpl(node));
    const info = ast.implInfo(node);
    try testing.expect(info.is_negative);
    try testing.expect(info.negated_trait_ty != parser.null_node);
    try testing.expectEqual(parser.null_node, info.trait_ty);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expect(!out.hasTraitImpl(ws.interner.lookup("T").?, ws.interner.lookup("Send").?));
}

pub fn unionLayout() !void {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe",
        \\union U { a: u8, b: u64, c: [u8; 12] }
        \\enum E { Big(u128), Small(u8) }
        \\fn probe(u: U, e: E, r: Result<u128, u8>) {}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    const item = out.lookupFn(ws.interner.lookup("probe").?).?;
    const params = tc.fnSigParams(tc.fn_sigs.get(item).?);
    try testing.expectEqual(3, params.len);
    for ([_][]const u8{ "a", "b", "c" }) |name| {
        const field = tc.lookupStructField(params[0].ty, ws.interner.lookup(name).?) orelse return error.MissingField;
        try testing.expectEqual(0, field.offset);
    }
    try testing.expectEqual(8, tc.layoutOf(params[0].ty).@"align");
    try testing.expectEqual(16, tc.layoutOf(params[0].ty).size);
    try testing.expectEqual(.enum_ty, tc.types.items(.tag)[params[1].ty]);
    try testing.expectEqual(.result_ty, tc.types.items(.tag)[params[2].ty]);
    for (params[1..]) |param| {
        try testing.expectEqual(16, tc.layoutOf(param.ty).@"align");
        try testing.expectEqual(32, tc.layoutOf(param.ty).size);
    }
}

pub fn genericKeys() !void {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe",
        \\struct Big<A, B, C, D, E, F> { a: A, b: B, c: C, d: D, e: E, f: F }
        \\fn probe<'a>(
        \\    base: Big<u8, u8, u8, u8, u8, u8>,
        \\    fifth: Big<u8, u8, u8, u8, u16, u8>,
        \\    sixth: Big<u8, u8, u8, u8, u8, u16>,
        \\    bytes: Cow<'a, [u8]>, byte: Cow<'a, u8>, text: Cow<'a, str>,
        \\    reader: std::io::Take<u64>, iter: std::iter::Take<std::vec::IntoIter<u64>>
        \\) {}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    const item = out.lookupFn(ws.interner.lookup("probe").?).?;
    const params = tc.fnSigParams(tc.fn_sigs.get(item).?);
    try testing.expectEqual(8, params.len);
    const tags = tc.types.items(.tag);
    for (params[0..3]) |param| try testing.expectEqual(.struct_ty, tags[param.ty]);
    try testing.expect(params[0].ty != params[1].ty and params[0].ty != params[2].ty and params[1].ty != params[2].ty);
    for (params[3..6]) |param| try testing.expectEqual(.cow_ty, tags[param.ty]);
    const slice = params[3].ty;
    const scalar = params[4].ty;
    const str = params[5].ty;
    try testing.expect(slice != scalar and slice != str and scalar != str);
    try testing.expect(!tc.unify(slice, scalar));
    try testing.expectEqual(.struct_ty, tags[params[6].ty]);
    try testing.expect(std.mem.endsWith(u8, ws.interner.get(tc.structNameSym(params[6].ty).?), "::io::Take"));
    try testing.expectEqual(.vec_ty, tags[params[7].ty]);
}

pub fn occursCheck() !void {
    const gpa = testing.allocator;
    var tc = try typeck.TypeContext.init(gpa);
    defer tc.deinit(gpa);
    const v = try tc.freshVar(gpa);
    const opt = try tc.internOption(gpa, v);
    const ref_v = try tc.internRef(gpa, v, false);
    try testing.expect(!tc.unify(v, opt));
    try testing.expect(!tc.unify(ref_v, v));
    try testing.expectEqual(v, tc.resolveType(v));
    try testing.expect(tc.unify(v, typeck.TY_U8));
}
