const std = @import("std");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const TypeId = types_mod.TypeId;
const TY_U8 = types_mod.TY_U8;
const TY_U16 = types_mod.TY_U16;
const TypeTag = types_mod.TypeTag;
const Diagnostic = types_mod.Diagnostic;
const writeJsonDiagnostic = types_mod.writeJsonDiagnostic;
const check_mod = @import("check.zig");
const checkWorkspace = check_mod.checkWorkspace;

test "generic field layout waits for a later struct's fields" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\struct Wrapper<T> { value: T }
        \\struct Container { inner: Wrapper<Payload> }
        \\struct Payload { bytes: [u8; 256] }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);

    const payload = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Payload").?).?).?;
    const container = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Container").?).?).?;
    const wrapper = ctx.lookupStructFieldByIndex(container, 0).?.ty;
    try std.testing.expectEqual(payload, ctx.lookupStructFieldByIndex(wrapper, 0).?.ty);
    try std.testing.expectEqual(256, ctx.layoutOf(payload).size);
    try std.testing.expectEqual(256, ctx.layoutOf(wrapper).size);
}

test "generic field layout sees enum payload after publication" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\enum Payload { Empty, Value(u64) }
        \\struct Wrapper<T> { value: T }
        \\struct Container { inner: Wrapper<Payload> }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);

    const payload = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Payload").?).?).?;
    const container = ctx.item_to_type.get(res.lookupType(ws.interner.lookup("Container").?).?).?;
    const wrapper = ctx.lookupStructFieldByIndex(container, 0).?.ty;
    try std.testing.expectEqual(payload, ctx.lookupStructFieldByIndex(wrapper, 0).?.ty);
    for ([_]TypeId{ payload, wrapper, container }) |ty| {
        try std.testing.expectEqual(16, ctx.layoutOf(ty).size);
        try std.testing.expectEqual(8, ctx.layoutOf(ty).@"align");
    }
}

test "anyhow Result signatures agree with and without the crate" {
    const gpa = std.testing.allocator;
    const signatures =
        \\fn check(a: anyhow::Result<u8>, b: anyhow::Result<u8, u16>, c: Same<u8>) {}
        \\type Same<T, U = T, V = Option<U>> = core::result::Result<T, V>;
    ;
    const declarations =
        \\pub struct Error;
        \\pub type Result<T, E = Error> = core::result::Result<T, E>;
    ;
    inline for (.{ false, true }) |loaded| {
        var ws = try workspace.Workspace.loadFromSource(gpa, if (loaded) "anyhow" else "example", if (loaded) declarations ++ "\n" ++ signatures else signatures);
        defer ws.deinit(gpa);
        try std.testing.expectEqual(0, ws.totalParseErrors());
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var ctx = try checkWorkspace(gpa, &ws, &res);
        defer ctx.deinit(gpa);
        try std.testing.expectEqual(3, ctx.fn_params.items.len);
        const default_err = try ctx.internAnyhowError(gpa, &ws);
        const dependent = try ctx.internOption(gpa, TY_U8);
        for (ctx.fn_params.items, [_]TypeId{ default_err, TY_U16, dependent }) |param, err_ty| {
            try std.testing.expectEqual(try ctx.internResult(gpa, TY_U8, err_ty), param.ty);
        }
    }
}

test "error signatures preserve default error identity and principal trait" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\fn report(e: Box<dyn std::error::Error + Send + Sync + 'static>, io: std::io::Error) -> anyhow::Result<u8> { Ok(0) }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(2, ctx.fn_params.items.len);
    const boxed = ctx.fn_params.items[0].ty;
    try std.testing.expectEqual(TypeTag.box_ty, ctx.types.items(.tag)[boxed]);
    try std.testing.expectEqual(ws.interner.lookup("Error"), ctx.dynTraitSym(boxed));
    try std.testing.expectEqual(@as(u32, 16), ctx.layoutOf(boxed).size);
    const borrowed = try ctx.internRef(gpa, boxed, true);
    try std.testing.expectEqual(ws.interner.lookup("Error"), ctx.dynTraitSym(borrowed));
    try std.testing.expectEqual(@as(u32, 8), ctx.layoutOf(borrowed).size);
    const io_error = try ctx.internIoError(gpa);
    try std.testing.expectEqual(io_error, ctx.fn_params.items[1].ty);
    const anyhow_error = try ctx.internAnyhowError(gpa, &ws);
    const result = try ctx.internResult(gpa, TY_U8, anyhow_error);
    for (ctx.fn_sigs.rows) |row| {
        if (row) |sig| return std.testing.expectEqual(result, sig.ret_ty);
    }
    return error.MissingSignature;
}

test "scoped filesystem types stay distinct from standard paths and imports" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\use std::fs::DirEntry as FsEntry;
        \\use std::io::Error as IoError;
        \\struct DirEntry { local: bool }
        \\struct Error { code: u32 }
        \\mod walkdir { pub struct DirEntry { depth: usize } }
        \\fn check(a: DirEntry, b: walkdir::DirEntry, c: fs::DirEntry, d: std::fs::DirEntry,
        \\         e: FsEntry, f: Error, g: io::Error, h: IoError) {}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    const params = ctx.fn_params.items;
    try std.testing.expectEqual(8, params.len);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[0].ty]);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[1].ty]);
    try std.testing.expect(params[0].ty != params[1].ty);
    const entry = try ctx.internDirEntry(gpa);
    for (params[2..5]) |param| try std.testing.expectEqual(entry, param.ty);
    try std.testing.expectEqual(TypeTag.struct_ty, ctx.types.items(.tag)[params[5].ty]);
    const io_error = try ctx.internIoError(gpa);
    for (params[6..]) |param| try std.testing.expectEqual(io_error, param.ty);
}

test "array length diagnostic survives source teardown and emits JSONL" {
    const gpa = std.testing.allocator;
    var ctx = blk: {
        var ws = try workspace.Workspace.loadFromSource(gpa, "example", "\nfn bad(x: [u8; 4294967296]) {}");
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        break :blk try checkWorkspace(gpa, &ws, &res);
    };
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(1, ctx.error_count);
    const diag = ctx.diagnostics.items[0];
    try std.testing.expectEqualStrings("bad", diag.fn_name);
    try std.testing.expectEqualStrings("4294967296", diag.symbol);
    try std.testing.expectEqual(2, diag.line);
    try std.testing.expectEqual(16, diag.col);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try writeJsonDiagnostic(&out.writer, diag);
    try std.testing.expect(std.mem.endsWith(u8, out.written(), "}\n"));
    const parsed = try std.json.parseFromSlice(Diagnostic, gpa, out.written(), .{});
    defer parsed.deinit();
    try std.testing.expectEqualDeep(diag, parsed.value);
}

test "Of12 widening keeps all impl bindings, tuple elements and const arguments" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\enum Of12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> { V0(T0), V1(T1), V2(T2), V3(T3), V4(T4), V5(T5), V6(T6), V7(T7), V8(T8), V9(T9), V10(T10), V11(T11) }
        \\struct Bits<const A: usize, const B: usize, const C: usize, const D: usize, const E: usize> { bytes: [u8; E] }
        \\impl<U, T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11> Of12<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11> {
        \\    fn widen(x: (T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11), last: P11, a: Bits<1,2,3,4,5>, b: Bits<1,2,3,4,6>) -> Of12<u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u16> { loop {} }
        \\}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(4, ctx.fn_params.items.len);
    const params = ctx.fn_params.items;
    const last = try ctx.internGenericParam(gpa, ws.interner.lookup("P11").?);
    try std.testing.expectEqual(last, params[1].ty);
    try std.testing.expect(params[2].ty != params[3].ty);
    for (params[2..], 5..) |param, value| {
        const bindings = ctx.nominalSubst(param.ty).?;
        try std.testing.expectEqual(5, bindings.const_len);
        try std.testing.expectEqual(value, bindings.lookupConst(ws.interner.lookup("E").?).?);
    }
    for (ctx.fn_sigs.rows) |row| {
        const sig = row orelse continue;
        const bindings = ctx.nominalSubst(sig.ret_ty).?.*;
        try std.testing.expectEqual(12, bindings.len);
        const concrete = try ctx.substituteType(gpa, params[0].ty, &bindings);
        var expected: [12]TypeId = @splat(TY_U8);
        expected[11] = TY_U16;
        try std.testing.expectEqual(TypeTag.tuple, ctx.types.items(.tag)[concrete]);
        try std.testing.expectEqual(12, ctx.types.items(.b)[concrete]);
        try std.testing.expect(ctx.unify(concrete, try ctx.internTuple(gpa, &expected)));

        const wide = try ctx.internTuple(gpa, &@as([17]TypeId, @splat(last)));
        var subst: types_mod.TypeSubst = .{};
        subst.add(ws.interner.lookup("P11").?, TY_U16);
        const replaced = try ctx.substituteType(gpa, wide, &subst);
        try std.testing.expectEqual(try ctx.internTuple(gpa, &@as([17]TypeId, @splat(TY_U16))), replaced);
        return;
    }
    return error.MissingSignature;
}

test "ordinary parameters and anonymous input generics have separate limits" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\trait Marker {}
        \\fn ordinary(a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, a8: u8, a9: u8, a10: u8, a11: u8, a12: u8, a13: u8, a14: u8, a15: u8, a16: u8, a17: u8, a18: u8, a19: u8) {}
        \\fn combined<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15>(a0: impl Marker, a1: impl Marker, a2: impl Marker, a3: impl Marker, a4: impl Marker, a5: impl Marker, a6: impl Marker, a7: impl Marker, a8: impl Marker, a9: impl Marker, a10: impl Marker, a11: impl Marker, a12: impl Marker, a13: impl Marker, a14: impl Marker, a15: impl Marker) {}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    var seen: usize = 0;
    for (ctx.fn_sigs.rows) |row| {
        const sig = row orelse continue;
        seen += 1;
        const params = ctx.fnSigParams(sig);
        if (params.len == 20) {
            try std.testing.expectEqual(0, sig.inputs.len);
            for (params) |param| try std.testing.expectEqual(TY_U8, param.ty);
            continue;
        }
        try std.testing.expectEqual(16, params.len);
        try std.testing.expectEqual(16, sig.inputs.len);
        const generics = @import("generics.zig");
        var declared = try generics.extractFnGenericParams(gpa, &ws, res.items.items(.file_id)[sig.item_id], res.items.items(.ast_node)[sig.item_id]);
        const all = try sig.withInputs(declared);
        try std.testing.expectEqual(32, all.len);
        for (params, all.syms[16..32]) |param, sym| {
            try std.testing.expectEqual(try ctx.internGenericParam(gpa, sym), param.ty);
        }
        declared.len += 1;
        try std.testing.expectError(error.TooManyParams, sig.withInputs(declared));
    }
    try std.testing.expectEqual(2, seen);
}

test "33 anonymous inputs or impl type parameters fail during signature collection" {
    const gpa = std.testing.allocator;
    for ([_][]const u8{
        "trait Marker {} fn overflow(a0: impl Marker, a1: impl Marker, a2: impl Marker, a3: impl Marker, a4: impl Marker, a5: impl Marker, a6: impl Marker, a7: impl Marker, a8: impl Marker, a9: impl Marker, a10: impl Marker, a11: impl Marker, a12: impl Marker, a13: impl Marker, a14: impl Marker, a15: impl Marker, a16: impl Marker, a17: impl Marker, a18: impl Marker, a19: impl Marker, a20: impl Marker, a21: impl Marker, a22: impl Marker, a23: impl Marker, a24: impl Marker, a25: impl Marker, a26: impl Marker, a27: impl Marker, a28: impl Marker, a29: impl Marker, a30: impl Marker, a31: impl Marker, a32: impl Marker) {}",
        "struct S {} impl<T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, T30, T31, T32> S { fn overflow() {} }",
    }) |source| {
        var ws = try workspace.Workspace.loadFromSource(gpa, "example", source);
        defer ws.deinit(gpa);
        try std.testing.expectEqual(0, ws.totalParseErrors());
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        try std.testing.expectError(error.TooManyParams, checkWorkspace(gpa, &ws, &res));
    }
}

test "full substitutions and independently assembled generic keys preserve high arguments" {
    const gpa = std.testing.allocator;
    const Key = types_mod.GenericTypeKey;
    var map: std.AutoHashMapUnmanaged(Key, TypeId) = .empty;
    defer map.deinit(gpa);
    var subst: types_mod.TypeSubst = .{};
    var key = Key{ .item_id = 1 };
    for (0..32) |i| {
        const ty: TypeId = @intCast(i + 1);
        subst.add(@fromBackingInt(ty), ty);
        key.setTypeArg(i, ty);
    }
    for (0..8) |i| {
        subst.addConst(@fromBackingInt(@intCast(i + 33)), i + 100);
        key.setConstArg(i, i + 100);
    }
    try std.testing.expectEqual(32, subst.len);
    try std.testing.expectEqual(8, subst.const_len);
    var rebuilt = Key{ .item_id = 1 };
    for (0..32) |offset| {
        const i = 31 - offset;
        const ty = subst.lookup(@fromBackingInt(@intCast(i + 1))).?;
        try std.testing.expectEqual(i + 1, ty);
        try std.testing.expectEqual(ty, key.getTypeArg(i));
        rebuilt.setTypeArg(i, ty);
    }
    for (0..8) |offset| {
        const i = 7 - offset;
        const val = subst.lookupConst(@fromBackingInt(@intCast(i + 33))).?;
        try std.testing.expectEqual(i + 100, val);
        try std.testing.expectEqual(val, key.getConstArg(i));
        rebuilt.setConstArg(i, val);
    }
    try map.put(gpa, key, TY_U8);
    var other_type = rebuilt;
    other_type.setTypeArg(24, 99);
    var other_const = rebuilt;
    other_const.setConstArg(6, 999);
    try map.put(gpa, other_type, TY_U16);
    try map.put(gpa, other_const, types_mod.TY_U32);
    try std.testing.expectEqual(3, map.count());
    try std.testing.expectEqual(TY_U8, map.get(rebuilt).?);
    try std.testing.expectEqual(TY_U16, map.get(other_type).?);
    try std.testing.expectEqual(types_mod.TY_U32, map.get(other_const).?);
}

test "typeck impl Iterator keeps array item before trailing bounds" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\fn fixed() -> Result<impl Iterator<Item = [u8; 4]> + 'static, u8> { loop {} }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(0, ctx.error_count);
    const item = try ctx.internArray(gpa, TY_U8, 4);
    const result = try ctx.internResult(gpa, try ctx.internVecIter(gpa, item), TY_U8);
    for (ctx.fn_sigs.rows) |row| {
        if (row) |sig| return std.testing.expectEqual(result, sig.ret_ty);
    }
    return error.MissingSignature;
}

test "enum discriminant uses the qualified module constant" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\const FLAG: u32 = 7;
        \\mod c { mod raw { pub const FLAG: i32 = 0x00200000; } const fn convert(n: i32) -> u32 { n.cast_unsigned() } pub const FLAG: u32 = convert(raw::FLAG); }
        \\#[repr(u32)] enum ReparsePoint { Follow = 0, Open = c::FLAG }
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(0, ctx.error_count);
    try std.testing.expectEqualSlices(u64, &.{ 0, 0x00200000 }, ctx.enum_variants.items(.discr));
}

test "enum discriminant uses a renamed module imported through grouped self" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\pub mod bindings {
        \\    pub mod KeyAction { pub const PRESS: i32 = 1; pub const RELEASE: i32 = 2; }
        \\}
        \\pub use bindings as ffi;
        \\mod key {
        \\    use crate::{ffi::{self, KeyAction}};
        \\    #[repr(i32)] enum Action { Press = ffi::KeyAction::PRESS, Release = KeyAction::RELEASE }
        \\}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(0, ctx.error_count);
    try std.testing.expectEqualSlices(u64, &.{ 1, 2 }, ctx.enum_variants.items(.discr));
}

test "slice parameter array length uses the enclosing module constant" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\const KEY: usize = 32;
        \\mod rows {
        \\    const KEY: usize = 16;
        \\    fn rows_of(keys: &[[u8; KEY]]) {}
        \\}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(0, ctx.error_count);
    for (ctx.fn_sigs.rows) |row| {
        const sig = row orelse continue;
        const keys = ctx.fnSigParams(sig)[0].ty;
        try std.testing.expectEqual(try ctx.internArray(gpa, TY_U8, 16), ctx.sliceElemType(keys).?);
        return;
    }
    return error.MissingSignature;
}

test "generic type parameter resolves an associated constant through a blanket impl" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "example",
        \\const LAYOUT: usize = 99;
        \\trait Properties { const LAYOUT: usize; }
        \\impl<U> Properties for U { const LAYOUT: usize = 16; }
        \\fn layout<T: Properties>(bytes: [u8; T::LAYOUT]) {}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    try std.testing.expectEqual(0, ctx.error_count);
    for (ctx.fn_sigs.rows) |row| {
        const sig = row orelse continue;
        try std.testing.expectEqual(try ctx.internArray(gpa, TY_U8, 16), ctx.fnSigParams(sig)[0].ty);
        return;
    }
    return error.MissingSignature;
}

test "signature cache respects generic shadowing after transitive glob imports" {
    const gpa = std.testing.allocator;
    var src: std.Io.Writer.Allocating = .init(gpa);
    defer src.deinit();
    try src.writer.writeAll(
        \\use middle::*;
        \\mod middle { pub use crate::origin::*; }
        \\mod origin { pub struct Token; }
        \\fn before(_: Token) {}
        \\fn shadow<Token>(_: Token) {}
        \\fn after(_: Token) {}
    );
    // Reach the large-workspace signature cache threshold.
    for (0..253) |i| try src.writer.print("\nfn pad{d}() {{}}", .{i});
    var ws = try workspace.Workspace.loadFromSource(gpa, "example", src.written());
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    const token = ws.interner.lookup("Token").?;
    const item = res.scopedType(res.file_scopes.items[0], token) orelse return error.MissingGlobImport;
    var ctx = try checkWorkspace(gpa, &ws, &res);
    defer ctx.deinit(gpa);
    const concrete = ctx.item_to_type.get(item).?;
    const generic = try ctx.internGenericParam(gpa, token);
    try std.testing.expect(generic != concrete);
    try std.testing.expectEqual(3, ctx.fn_params.items.len);
    for (ctx.fn_params.items, [_]TypeId{ concrete, generic, concrete }) |param, expected|
        try std.testing.expectEqual(expected, param.ty);
}

test "parallel resolveWorkspace preserves serial item IDs and scope bindings" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\mod a; mod b; mod c; mod d; mod e; mod f; mod g; mod h;
        \\use a::nested::{Value as First, make};
        \\use h::nested::Value as Last;
        \\use middle::*;
        \\mod middle { pub use crate::origin::*; }
        \\mod origin { pub use std::io::Error as IoError; pub enum Choice { A } pub use Choice::*; }
    });
    inline for (.{ "a", "b", "c", "d", "e", "f", "g", "h" }) |name| {
        try tmp.dir.writeFile(io, .{
            .sub_path = name ++ ".rs",
            .data = "pub mod nested { pub struct Value; pub fn make() -> Value { Value } } pub fn " ++ name ++ "() {}",
        });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var reference = try workspace.Workspace.loadFromPath(gpa, io, path);
    defer reference.deinit(gpa);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    try std.testing.expectEqual(9, ws.files.len);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var serial = try resolve.resolveWorkspaceSerial(gpa, &reference);
    defer serial.deinit(gpa);
    var parallel = try resolve.resolveWorkspace(gpa, &ws);
    defer parallel.deinit(gpa);

    const root = parallel.file_scopes.items[ws.crates.items(.root_file)[0]];
    const first = parallel.lookupInScope(root, ws.interner.lookup("First").?).?;
    const last = parallel.lookupInScope(root, ws.interner.lookup("Last").?).?;
    try std.testing.expect(first != last);
    const alias = ws.interner.lookup("IoError") orelse return error.MissingAlias;
    const builtin = parallel.lookupBuiltinAlias(root, alias) orelse return error.MissingBuiltin;
    try std.testing.expectEqualStrings("Error", ws.interner.get(builtin.name));
    try std.testing.expectEqualDeep(serial.lookupBuiltinAlias(root, alias), parallel.lookupBuiltinAlias(root, alias));
    try std.testing.expectEqual(1, parallel.enumGlobsInScope(root).len);
    try std.testing.expectEqualSlices(resolve.ItemId, serial.enumGlobsInScope(root), parallel.enumGlobsInScope(root));
    try std.testing.expectEqual(serial.items.len, parallel.items.len);
    for (0..serial.items.len) |id| {
        try std.testing.expectEqualDeep(serial.items.get(id), parallel.items.get(id));
    }
    try std.testing.expectEqual(serial.scope_count, parallel.scope_count);
    try std.testing.expectEqualSlices(resolve.ScopeId, serial.file_scopes.items, parallel.file_scopes.items);
    try std.testing.expectEqualDeep(serial.scope_tail.items, parallel.scope_tail.items);
    for (0..serial.scope_count) |i| {
        const scope: resolve.ScopeId = @intCast(i);
        try std.testing.expectEqual(serial.scope_parent.get(scope), parallel.scope_parent.get(scope));
    }
    try std.testing.expectEqual(serial.scope_entries.len, parallel.scope_entries.len);
    for (0..serial.scope_entries.len) |i| {
        const entry = serial.scope_entries.get(i);
        try std.testing.expectEqualDeep(entry, parallel.scope_entries.get(i));
        try std.testing.expectEqual(entry.item, parallel.lookupInScope(entry.scope, entry.name).?);
    }
}

fn expectAnalysis(src: []const u8, kind: ?[]const u8) !void {
    const a = std.testing.allocator;
    errdefer std.debug.print("while checking {s}\n", .{src});
    var ws = try workspace.Workspace.loadFromSource(a, "example", src);
    defer ws.deinit(a);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var ctx = try checkWorkspace(a, &ws, &res);
    defer ctx.deinit(a);
    if (kind) |expected| {
        try std.testing.expect(ctx.error_count > 0);
        for (ctx.diagnostics.items) |diag| {
            if (std.mem.eql(u8, diag.kind, expected)) {
                try std.testing.expect(diag.message.len != 0);
                return;
            }
        }
        std.debug.print("expected {s}, got {any}\n", .{ expected, ctx.diagnostics.items });
        return error.TestUnexpectedResult;
    }
    try std.testing.expectEqual(0, ctx.error_count);
}

test "borrowck loans end at last use and overlap only along a place prefix" {
    const pair = "struct Pair { a: i32, b: i32 } ";
    try expectAnalysis("fn f(mut x:i32){ let r=&x; drop(r); let w=&mut x; drop(w); }", null);
    try expectAnalysis("fn f(mut x:i32){ let r=&x; let w=&mut x; drop(r); }", "borrow_conflict");
    try expectAnalysis("fn f(mut x:i32){ let w=&mut x; let r=&x; drop(w); }", "borrow_conflict");
    try expectAnalysis(pair ++ "fn f(mut s:Pair){ let l=&mut s.a; let r=&mut s.b; drop(l); drop(r); }", null);
    try expectAnalysis(pair ++ "fn f(mut s:Pair){ let l=&mut s.a; let r=&mut s.a; drop(l); }", "borrow_conflict");
    try expectAnalysis(pair ++ "fn f(mut s:Pair){ let l=&mut s; let r=&s.a; drop(l); }", "borrow_conflict");
    try expectAnalysis("fn f(mut v:Vec<usize>){ v.push(v.len()); }", null);
}

test "borrowck moves depend on ownership, live loans and control flow" {
    try expectAnalysis("fn f(x:i32, y:&i32){ let a=x; let b=y; drop(x); drop(y); }", null);
    try expectAnalysis("struct S { n:i32 } fn f(){ let x=S{n:1}; let y=x; drop(x); }", "use_after_move");
    try expectAnalysis("fn f(){ let x=String::new(); let y=x; drop(x); }", "use_after_move");
    try expectAnalysis("fn f(x:String){ let r=&x; drop(x); drop(r); }", "move_while_borrowed");
    try expectAnalysis("fn f(x:String,b:bool){ if b { drop(x); } drop(x); }", "use_after_move");
    try expectAnalysis("fn f(x:String,b:bool){ match b { true=>drop(x), false=>() } drop(x); }", "use_after_move");
    try expectAnalysis("fn f(x:String,b:bool){ if b { drop(x); } else { drop(x); } }", null);
    try expectAnalysis("fn f(x:String){ loop { drop(x); } }", "move_in_loop");
    try expectAnalysis("fn f(x:String,b:bool){ while b { drop(x); } }", "move_in_loop");
    try expectAnalysis("fn f(x:String){ for i in 0..2 { drop(x); } }", "move_in_loop");
    try expectAnalysis("fn f(b:bool){ let x:i32; if b { x=1; } drop(x); }", "uninitialized");
    try expectAnalysis("fn f(b:bool){ let x:i32; if b { x=1; } else { x=2; } drop(x); }", null);
}

test "borrowck follows continue, panic and the end of if-let bindings" {
    try expectAnalysis("fn f(){ for i in 0..2 { let x=String::new(); if i==0 { drop(x); continue; } drop(x); } }", null);
    try expectAnalysis("fn f(x:String,b:bool){ loop { if b { drop(x); continue; } break; } }", "move_in_loop");
    try expectAnalysis("fn f(x:String,b:bool){ 'o: loop { loop { if b { drop(x); continue 'o; } break 'o; } } }", "move_in_loop");
    try expectAnalysis("fn f(b:bool){ let x:i32; while b { if b { continue; } x=1; break; } drop(x); }", "uninitialized");
    try expectAnalysis("fn f(x:String,b:bool){ if b { drop(x); panic!(\"no\"); } drop(x); }", null);
    try expectAnalysis("fn f(x:String){ panic!(\"{}\", x); }", null);
    try expectAnalysis("fn f(){ let mut c:Option<i32>=None; if let Some(c)=&mut c { drop(c); } else { c=Some(1); } }", null);
    try expectAnalysis("fn f(){ let c:Option<i32>=None; if let Some(c)=&c { drop(c); } else { c=Some(1); } }", "immutable_assignment");
}

test "enum discriminants accept byte and character literals" {
    try expectAnalysis("#[repr(u8)] enum D { A = b'(', B = b'\\'', C = 'x' as u8 } fn f(){}", null);
}

test "borrowck distinguishes binding mutability, reference mutability and unsafe scope" {
    try expectAnalysis("fn f(){ let x=0; x=1; }", "immutable_assignment");
    try expectAnalysis("fn f(){ let x=0; let r=&mut x; }", "immutable_borrow");
    try expectAnalysis("fn f(x:&i32){ *x=1; }", "shared_write");
    try expectAnalysis("fn f(x:&mut i32){ *x=1; }", null);
    try expectAnalysis("fn f()->&'static i32 { let x=1; &x }", "dangling_reference");
    try expectAnalysis("fn f()->&'static mut i32 { let mut x=1; return &mut x; }", "dangling_reference");
    try expectAnalysis("fn f(x:&i32)->&i32 { x }", null);
    try expectAnalysis("fn f(p:*const i32)->i32 { *p }", "unsafe_deref");
    try expectAnalysis("fn f(p:*mut i32){ *p=1; }", "unsafe_deref");
    try expectAnalysis("fn f(p:*const i32)->i32 { unsafe { *p } }", null);
    try expectAnalysis("unsafe fn f(p:*mut i32){ *p=1; }", null);
}

test "borrowck workspace surfaces Blaze language errors before syntax is erased" {
    const a = std.testing.allocator;
    const load = workspace.Workspace.loadFromSource;
    const handle = "#[blaze::linear] struct Handle(i64); impl Handle { fn close(self) {} } fn make()->Handle { Handle(1) } ";
    try std.testing.expectError(error.LinearNotConsumed, load(a, "example", handle ++ "fn main(){ let h=make(); }"));
    try expectAnalysis(handle ++ "fn main(){ let h=make(); h.close(); }", null);
    try std.testing.expectError(error.MissingCapability, load(a, "example", "fn need() using (fs: Fs) {} fn main(){ need(); }"));
    try expectAnalysis("fn get()->i64 using x:i64 { x } fn main()->i64 { provide x=3 { get() } }", null);
    try std.testing.expectError(error.MalformedContract, load(a, "example", "fn f(x:i64) requires(x >) {}"));
    try expectAnalysis("fn f(x:i64) requires(x > 0) {}", null);
    try std.testing.expectError(error.UnionTypeMismatch, load(a, "example", "fn f() -> A | A {}"));
    try expectAnalysis("fn requires(){} fn f(){ requires(); let s=\"#[blaze::linear]\"; }", null);
}

test "borrowck nested fields, reference aliases and temporary arguments" {
    try expectAnalysis("fn f(a:String){let b=a;use(a);}", "use_after_move");
    try expectAnalysis("fn f(mut a:i32){let r=&a;let w=&mut a;dbg!(r);}", "borrow_conflict");
    const nested = "struct Pair { a:i32, b:i32 } struct Outer { p:Pair } ";
    try expectAnalysis(nested ++ "fn f(mut x:Outer){ take(&mut x.p.a,&mut x.p.b); }", null);
    try expectAnalysis(nested ++ "fn f(mut x:Outer){ take(&mut x.p.a,&x.p); }", "borrow_conflict");
    try expectAnalysis("fn f(mut x:i32){ let a=&x; let b=a; x=2; drop(b); }", "borrow_conflict");
    try expectAnalysis("fn f(mut x:i32){ let a=&x; let a=2; x=2; drop(a); }", null);
    try expectAnalysis("fn f(mut x:String){ loop { drop(x); x=String::new(); } }", null);
    try expectAnalysis("fn f(x:String){ loop { drop(x); break; } }", null);
    try expectAnalysis("fn f(x:String){ loop { drop(x); break; } drop(x); }", "use_after_move");
    try expectAnalysis("fn f(b:bool){ let x:i32; match b { true=>x=1,false=>x=2 } drop(x); }", null);
    try expectAnalysis("#[derive(Clone,Copy)] struct S { x:i32 } fn f(s:S){ drop(s); drop(s); }", null);
    try expectAnalysis("fn f()->&'static i32 { let x=1; let r=&x; r }", "dangling_reference");
}

test "borrowck language entry point checks original Rust tokens" {
    const check = @import("../../lang/mod.zig").checkSource;
    const a = std.testing.allocator;
    try std.testing.expectError(error.MissingCapability, check(a, "fn need() using (fs) {} fn f(){ need(); }"));
    try std.testing.expectError(error.LinearNotConsumed, check(a, "#[blaze::linear] struct H(i64); fn make()->H { H(1) } fn f(){ let h=make(); }"));
    try std.testing.expectError(error.MalformedContract, check(a, "fn f(x:i64) requires(x >) {}"));
    try std.testing.expectError(error.UnionTypeMismatch, check(a, "fn f()->A | A {}"));
    try check(a, "fn requires() {} fn f(){ requires(); /* using (fs) */ let s=\"#[blaze::linear]\"; }");
}

test "borrowck branch exits only reach their targets" {
    try expectAnalysis(
        \\fn take(_: String) {}
        \\fn look(_: &str) {}
        \\fn main() {
        \\    for i in 0..3u32 {
        \\        let shown = format!("key{i}");
        \\        if i == 1 {
        \\            take(shown);
        \\            continue;
        \\        }
        \\        look(&shown);
        \\    }
        \\    println!("done");
        \\}
    , null);
    try expectAnalysis("fn f(b:bool){ 'outer: loop { let x=String::new(); loop { match b { true=>{ drop(x); continue 'outer; }, false=>break } } drop(x); } }", null);
    try expectAnalysis("fn f(x:String,b:bool){ loop { if b { match b { true=>drop(x), false=>() } break; } drop(x); return; } }", null);
    try expectAnalysis("fn f(x:String,b:bool){ if b { drop(x); return; } drop(x); }", null);
    try expectAnalysis("fn f(x:String,b:bool){ if b { drop(x); panic!(); } drop(x); }", null);
    try expectAnalysis("fn f(x:String,b:bool){ loop { if b { drop(x); break; } return; } drop(x); }", "use_after_move");
}

test "borrowck never returning call ends the arm" {
    try expectAnalysis("mod m { pub fn fail()->! { loop {} } } fn f(x:String,b:bool){ match b { true=>{ drop(x); m::fail() }, false=>() } drop(x); }", null);
    try expectAnalysis("fn stop()->! { panic!() } fn f(x:String,b:bool){ if b { drop(x); stop(); } drop(x); }", null);
}

test "borrowck unreachable reads cannot extend a loan" {
    try expectAnalysis("fn f(mut x:i32){ let r=&x; x=2; return; drop(r); }", null);
}

test "borrowed inputs need an outlives path to static" {
    try expectAnalysis("fn keep(x:&'static str)->&'static str { x }", null);
    try expectAnalysis("fn keep<'a:'static>(x:&'a str)->&'static str { x }", null);
    try expectAnalysis("struct S; impl<'a> S where 'a: 'static { fn keep(x:&'a str)->&'static str { x } }", null);
    try expectAnalysis("fn keep<'a,'b:'static>(x:&'a str)->&'static str where 'a: 'b { x }", null);
    try expectAnalysis("fn leak<'a>(x:&'a str)->&'static str { x }", "lifetime_outlives");
    try expectAnalysis("fn leak(x:&str)->&'static str { return x; }", "lifetime_outlives");
}
