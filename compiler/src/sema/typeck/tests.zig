const std = @import("std");
const workspace = @import("../workspace.zig");
const resolve = @import("../resolve.zig");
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
