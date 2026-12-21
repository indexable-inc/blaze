const root = @import("../../lower.zig");
const enter = @import("../../runtime_helpers/common.zig").enter;
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Helper = root.Helper;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const ensureValidateUtf8Fn = @import("runtime_fns.zig").ensureValidateUtf8Fn;
const interrupted_code = @import("io.zig").interrupted_code;
const mpscMethod = @import("channels.zig").mpscMethod;
const systemTimeMethod = @import("time_net.zig").systemTimeMethod;
const netMethod = @import("net.zig").netMethod;

pub const OpenField = typeck.TypeContext.OpenField;

pub fn newOpenOptions(self: *FnLowerer) !Val {
    const ty = try self.tctx.internHost(self.gpa, self.ws, .OpenOptions);
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const zero = try self.b.constU64(0);
    for (std.enums.values(OpenField)) |field|
        try self.b.store64(slot, if (field == .mode) try self.b.constU64(0o666) else zero, field.offset());
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn openFile(self: *FnLowerer, arg: NodeIndex, flags: ValueId, mode: ValueId) anyerror!Val {
    const path = try self.coerceToByteSlice(try self.lowerExpr(arg));
    const slot = try self.emitEntryAlloca(16, 8);
    _ = try self.b.call(try self.helper(.file_open), .void, &.{ slot, path.val, path.len, flags, mode });
    const file_ty = try self.tctx.internHost(self.gpa, self.ws, .File);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, file_ty, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn openOptionsMethod(self: *FnLowerer, options: Val, name: []const u8, arg: NodeIndex) anyerror!?Val {
    const ptr = options.val;
    if (std.meta.stringToEnum(OpenField, name)) |field| {
        const hint: TypeId = switch (field) {
            .read, .write, .append, .truncate, .create, .create_new => typeck.TY_BOOL,
            .mode => typeck.TY_U32,
            .custom_flags => typeck.TY_I32,
        };
        const value = try self.lowerExprWithHint(arg, hint);
        try self.b.store64(ptr, try self.toScalar(value), field.offset());
        return try self.referenceValue(options, true);
    }
    if (!std.mem.eql(u8, name, "open")) return null;

    const zero = try self.b.constU64(0);
    const read = try self.b.load64(ptr, OpenField.read.offset());
    const write = try self.b.load64(ptr, OpenField.write.offset());
    const append = try self.b.load64(ptr, OpenField.append.offset());
    const writable = try self.b.bitOr(write, append);
    const access = try self.b.select(.u64, read, try self.b.constU64(2), try self.b.constU64(1));
    var flags = try self.b.select(.u64, writable, access, zero);
    // Darwin O_APPEND, O_TRUNC, O_CREAT and O_CREAT | O_EXCL.
    inline for (.{ OpenField.append, OpenField.truncate, OpenField.create, OpenField.create_new }, .{ 0x8, 0x400, 0x200, 0xa00 }) |field, mask| {
        const enabled = if (field == .append) append else try self.b.load64(ptr, field.offset());
        flags = try self.b.bitOr(flags, try self.b.select(.u64, enabled, try self.b.constU64(mask), zero));
    }
    flags = try self.b.bitOr(flags, try self.b.load64(ptr, OpenField.custom_flags.offset()));
    return try self.openFile(arg, flags, try self.b.load64(ptr, OpenField.mode.offset()));
}

pub const FileTypeExt = enum(u32) {
    is_fifo = 0o010000,
    is_char_device = 0o020000,
    is_block_device = 0o060000,
    is_socket = 0o140000,
};

pub const FdMethod = enum { as_fd, as_raw_fd, into_raw_fd, try_clone_to_owned };

pub fn isFd(self: *FnLowerer, ty: TypeId) bool {
    return self.tctx.hostType(.OwnedFd) == ty or self.tctx.hostType(.BorrowedFd) == ty or
        self.readableFd(ty) or self.fdWriter(ty);
}

pub fn fdMethodType(self: *FnLowerer, ty: TypeId, method: FdMethod) !?TypeId {
    const owned = self.tctx.hostType(.OwnedFd) == ty;
    const borrowed = self.tctx.hostType(.BorrowedFd) == ty;
    if (!self.isFd(ty)) return null;
    return switch (method) {
        .as_fd => try self.tctx.internHost(self.gpa, self.ws, .BorrowedFd),
        .as_raw_fd => typeck.TY_I32,
        .into_raw_fd => if (owned or self.tctx.hostType(.File) == ty) typeck.TY_I32 else null,
        .try_clone_to_owned => if (borrowed)
            try self.tctx.internResult(self.gpa, try self.tctx.internHost(self.gpa, self.ws, .OwnedFd), try self.tctx.internIoError(self.gpa))
        else
            null,
    };
}

pub fn wrapFd(self: *FnLowerer, ty: TypeId, fd: ValueId) !Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (self.tctx.hostType(.File) == ty) {
        try self.b.store64(slot, try self.signExtendFromType(fd, typeck.TY_I32), 0);
    } else {
        try self.b.store32(slot, fd, 0);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const PathMutation = enum { create_dir, create_dir_all, remove_file, rename };

pub fn mutatePaths(self: *FnLowerer, op: PathMutation, paths: []const Val) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const done = try b.createBlock();
    const rc = self.allocVarId();
    var buffers: [2]ValueId = undefined;
    // Validate both rename operands before invoking the kernel. In particular
    // an embedded NUL must never turn an unlink into deletion of a prefix.
    for (paths, 0..) |path, index| {
        const buf = try self.emitEntryAlloca(1024, 8);
        buffers[index] = buf;
        const init = try b.createBlock();
        const head = try b.createBlock();
        const copy = try b.createBlock();
        const ready = try b.createBlock();
        try b.writeVar(rc, b.current_block, try b.sub(zero, try b.constU64(63))); // ENAMETOOLONG
        try b.branch(try b.cmp(.cmp_ult, path.len, try b.constU64(1024)), init, done);
        try enter(b, init);
        const cursor = try self.iteratorCounter();
        try b.writeVar(rc, init, try b.sub(zero, try b.constU64(22))); // EINVAL
        const nul = try b.memchr(path.val, zero, path.len);
        try b.branch(try b.cmp(.cmp_ult, nul, path.len), done, head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        const dst = try b.gep(buf, i, 1);
        try b.branch(try b.cmp(.cmp_ult, i, path.len), copy, ready);
        try enter(b, copy);
        try b.store8(dst, try b.load8(try b.gep(path.val, i, 1), 0), 0);
        try b.writeVar(cursor, copy, try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
        try enter(b, ready);
        try b.store8(dst, zero, 0);
    }
    const path = buffers[0];
    if (op == .create_dir_all) {
        const slash = try b.constU64('/');
        const head = try b.createBlock();
        const mkdir = try b.createBlock();
        const advance = try b.createBlock();
        const cursor = self.allocVarId();
        try b.writeVar(cursor, b.current_block, one);
        try b.writeVar(rc, b.current_block, zero);
        try b.branch(try b.cmp(.cmp_eq, paths[0].len, zero), done, head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        const ptr = try b.gep(path, i, 1);
        const ch = try b.load8(ptr, 0);
        const end = try b.cmp(.cmp_eq, ch, zero);
        try b.branch(try b.bitOr(end, try b.cmp(.cmp_eq, ch, slash)), mkdir, advance);
        try enter(b, mkdir);
        try b.store8(ptr, zero, 0);
        const n = try b.syscall(136, &.{ path, try b.constU64(0o777) });
        try b.store8(ptr, ch, 0);
        const exists = try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(17)));
        const status = try b.select(.u64, exists, zero, n);
        try b.writeVar(rc, mkdir, status);
        try b.branch(try b.bitOr(end, try b.cmp(.cmp_lt, status, zero)), done, advance);
        try enter(b, advance);
        try b.writeVar(cursor, advance, try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
    } else {
        const n = switch (op) {
            .create_dir => try b.syscall(136, &.{ path, try b.constU64(0o777) }),
            .remove_file => try b.syscall(10, &.{path}),
            .rename => try b.syscall(128, &.{ path, buffers[1] }),
            .create_dir_all => unreachable,
        };
        try b.writeVar(rc, b.current_block, n);
        try b.jump(done);
    }
    try enter(b, done);
    const result = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(result, try b.readVar(rc, done));
}

const SeekOrigin = enum(u64) { Start = 0, Current = 1, End = 2 };
const SeekPosition = struct { offset: ValueId, whence: ValueId };

fn seekPosition(self: *FnLowerer, node: NodeIndex) anyerror!SeekPosition {
    const a = self.ast();
    const b = &self.b;
    if (a.nodes.items(.tag)[node] == .expr_call) {
        const callee = a.nodes.items(.lhs)[node];
        const args = a.callArgs(node);
        if (args.len == 1 and a.nodes.items(.tag)[callee] == .expr_path) {
            const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
            if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "SeekFrom")) {
                const origin = std.meta.stringToEnum(SeekOrigin, self.tokSlice(path.toks[path.len - 1])) orelse return error.UnsupportedConstruct;
                const offset = try self.lowerExprWithHint(args[0], if (origin == .Start) typeck.TY_U64 else typeck.TY_I64);
                return .{ .offset = try self.toScalar(offset), .whence = try b.constU64(@backingInt(origin)) };
            }
        }
    }
    const pos = try self.loadThroughRefs(try self.lowerExpr(node));
    const ctx = self.tctx;
    if (pos.kind != .agg_ptr or ctx.types.items(.tag)[pos.ty] != .enum_ty) return error.UnsupportedConstruct;
    const record = ctx.enums.get(ctx.types.items(.a)[pos.ty]);
    const discr = try b.load64(pos.val, 0);
    // Rust discriminants can differ from Darwin's SEEK_* constants.
    var whence = try b.constU64(0);
    for (record.variant_start..record.variant_start + record.variant_count) |i| {
        const variant = ctx.enum_variants.get(i);
        const origin = std.meta.stringToEnum(SeekOrigin, self.ws.interner.get(variant.name)) orelse return error.UnsupportedConstruct;
        if (variant.payload_len != 1) return error.UnsupportedConstruct;
        if (origin == .Start) continue;
        const matches = try b.cmp(.cmp_eq, discr, try b.constU64(variant.discr));
        whence = try b.select(.u64, matches, try b.constU64(@backingInt(origin)), whence);
    }
    return .{ .offset = try b.load64(pos.val, 8), .whence = whence };
}

pub fn fsMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const operation = @import("../call/registry.zig").operation(name);
    if (try mpscMethod(self, recv, self.tctx.derefAll(recv.ty), operation, args, typeck.TY_ERROR, parser.null_node)) |v| return v;
    if (try netMethod(self, recv, name, args)) |v| return v;
    if (try systemTimeMethod(self, recv, name, args)) |v| return v;
    const ty = self.tctx.derefAll(recv.ty);
    if (ty >= self.tctx.types.len) return null;
    if (self.tctx.hostType(.OpenOptions) == ty and args.len == 1)
        return self.openOptionsMethod(try self.loadThroughRefs(recv), name, args[0]);
    if (ty == self.tctx.path_component and args.len == 0 and std.mem.eql(u8, name, "as_os_str")) {
        const item = try self.loadThroughRefs(recv);
        return try self.emitLoadTyped(item.val, 8, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
    }
    const tag = self.tctx.types.items(.tag)[ty];
    if (self.tctx.hostType(.File) == ty and args.len == 1 and std.mem.eql(u8, name, "seek")) {
        const pos = try seekPosition(self, args[0]);
        const fd = try self.b.load64((try self.loadThroughRefs(recv)).val, 0);
        const rc = try self.b.syscall(199, &.{ fd, pos.offset, pos.whence });
        const result = try self.tctx.internResult(self.gpa, typeck.TY_U64, try self.tctx.internIoError(self.gpa));
        return try self.fdSyscallResult(result, rc);
    }
    const dir = std.mem.eql(u8, name, "is_dir");
    const file = std.mem.eql(u8, name, "is_file");
    if (args.len == 0) {
        if (std.meta.stringToEnum(FdMethod, name)) |method| {
            const result = try self.fdMethodType(ty, method) orelse return null;
            const handle = try self.loadThroughRefs(recv);
            const raw = try self.emitLoadTyped(handle.val, 0, typeck.TY_I32);
            switch (method) {
                .as_raw_fd, .into_raw_fd => return raw,
                .as_fd => return try self.wrapFd(result, raw.val),
                .try_clone_to_owned => return try self.fdSyscallResult(result, try runtime_helpers.cloneFd(&self.b, raw.val)),
            }
        }
        if (tag == .read_dir_ty and operation == .next) return try self.readDirNext(recv);
        if (self.tctx.hostType(.File) == ty) {
            if (std.mem.eql(u8, name, "metadata"))
                return try self.fsQuery(try self.loadThroughRefs(recv), .file_metadata);
            const FileOp = enum { lock, lock_shared, try_lock, try_lock_shared, unlock, sync_data, sync_all, try_clone };
            const op = std.meta.stringToEnum(FileOp, name) orelse return null;
            const b = &self.b;
            const fd = try b.load64((try self.loadThroughRefs(recv)).val, 0);
            const result = try self.tctx.internResult(self.gpa, if (op == .try_clone) ty else typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
            // Darwin flock flags. A cloned fd occupies the complete File payload.
            const flags: u64 = switch (op) {
                .try_clone => return try self.fdSyscallResult(result, try runtime_helpers.cloneFd(b, fd)),
                .sync_data => return try self.fdSyscallResult(result, try b.syscall(187, &.{fd})),
                .sync_all => return try self.fdSyscallResult(result, try b.syscall(95, &.{fd})),
                .lock_shared => 1,
                .lock => 2,
                .try_lock_shared => 1 | 4,
                .try_lock => 2 | 4,
                .unlock => 8,
            };
            const attempt = try b.createBlock();
            const done = try b.createBlock();
            try b.jump(attempt);
            b.switchToBlock(attempt);
            const rc = try b.syscall(131, &.{ fd, try b.constU64(flags) });
            const eintr = try b.sub(try b.constU64(0), try b.constU64(interrupted_code));
            try b.branch(try b.cmp(.cmp_eq, rc, eintr), attempt, done);
            try b.sealBlock(attempt);
            try enter(b, done);
            return try self.fdSyscallResult(result, rc);
        }
        if (tag == .metadata_ty) {
            const metadata = try self.loadThroughRefs(recv);
            if (std.mem.eql(u8, name, "file_attributes") and std.mem.eql(u8, self.ast().cfg_env.target_os, "windows")) return try self.emitLoadTyped(metadata.val, 4, typeck.TY_U32);
            const symlink = std.mem.eql(u8, name, "is_symlink");
            if (dir or file or symlink) return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.pathMode(try self.b.load64(metadata.val, 0), if (symlink) 0o120000 else if (dir) 0o040000 else 0o100000) };
            if (self.tctx.types.items(.a)[ty] != 0) {
                const kind = std.meta.stringToEnum(FileTypeExt, name) orelse return null;
                return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.pathMode(try self.b.load64(metadata.val, 0), @backingInt(kind)) };
            }
            if (std.meta.stringToEnum(typeck.MetadataField, name)) |field|
                return try self.emitLoadTyped(metadata.val, @backingInt(field), field.ty());
            if (std.mem.eql(u8, name, "file_type")) return try self.emitLoadTyped(metadata.val, 0, try self.tctx.internFileType(self.gpa));
            if (std.mem.eql(u8, name, "len")) return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(metadata.val, 8) };
            if (std.meta.stringToEnum(runtime_helpers.MetadataTime, name)) |field| {
                const time_ty = try self.tctx.internSystemTime(self.gpa);
                const time = try self.emitLoadTyped(metadata.val, @backingInt(field), time_ty);
                return try self.emitResultOk(time, try self.tctx.internResult(self.gpa, time_ty, try self.tctx.internIoError(self.gpa)));
            }
        }
        if (tag == .dir_entry_ty) {
            const entry = try self.loadThroughRefs(recv);
            if (std.mem.eql(u8, name, "ino")) return try self.emitLoadTyped(entry.val, 40, typeck.TY_U64);
            const string = try self.pathBufType();
            var path = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = string, .val = entry.val });
            if (std.mem.eql(u8, name, "metadata")) return try self.fsQuery(path, .fs_symlink_metadata);
            if (std.mem.eql(u8, name, "path")) return try self.copyBuffer(string, path);
            if (std.mem.eql(u8, name, "file_name")) {
                const start = try self.b.load64(entry.val, 24);
                path.val = try self.b.gep(path.val, start, 1);
                path.len = try self.b.sub(path.len, start);
                const os = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
                return try self.copyBuffer(os, path);
            }
            if (std.mem.eql(u8, name, "file_type")) {
                const meta = try self.tctx.internFileType(self.gpa);
                const slot = try self.emitEntryAlloca(8, 8);
                const dtype = try self.b.load64(entry.val, 32);
                try self.b.store64(slot, try self.b.shl(dtype, try self.b.constU64(12)), 0);
                return try self.emitResultOk(.{ .kind = .agg_ptr, .ty = meta, .val = slot }, try self.tctx.internResult(self.gpa, meta, try self.tctx.internIoError(self.gpa)));
            }
        }
    }
    if (tag != .string_ty and ty != typeck.TY_STR) return null;
    if (try self.pathSequence(recv, name, args)) |result| return result;
    const eq = std.mem.eql;
    const owned = tag == .string_ty and ty == try self.pathBufType();
    if (args.len == 0 and eq(u8, name, "ancestors") and (owned or self.tctx.isPathRef(recv.ty))) {
        const path = try self.borrowedPath(recv);
        // A relative path yields the empty path before exhaustion.
        const has_more = self.allocVarId();
        const length = self.allocVarId();
        try self.b.writeVar(has_more, self.b.current_block, try self.b.constU64(1));
        try self.b.writeVar(length, self.b.current_block, path.len);
        return try self.iteratorHandle(.{ .source = path, .builtin = .path_ancestors, .index = has_more, .end = length });
    }
    if (owned and args.len == 1 and eq(u8, name, "push")) {
        try self.pathPush(.{ .kind = .agg_ptr, .ty = ty, .val = recv.val }, try self.lowerExpr(args[0]));
        return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const change_ext = eq(u8, name, "with_extension");
    if (args.len == 1 and (eq(u8, name, "with_file_name") or change_ext)) {
        const arg = try self.borrowedPath(try self.lowerExpr(args[0]));
        const dest = try self.copyBuffer(try self.pathBufType(), recv);
        try self.replacePathPart(dest, arg, change_ext);
        return dest;
    }
    if (args.len == 1 and eq(u8, name, "join")) {
        const dest = try self.copyBuffer(try self.pathBufType(), recv);
        try self.pathPush(dest, try self.lowerExpr(args[0]));
        return dest;
    }
    if (args.len != 0) return null;
    const exists = std.mem.eql(u8, name, "exists");
    if (eq(u8, name, "to_path_buf")) return try self.copyBuffer(try self.pathBufType(), recv);
    const move_path = eq(u8, name, "into_os_string");
    if (move_path or eq(u8, name, "to_os_string")) {
        const os = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
        if (move_path and owned and recv.ty == ty) return Val{ .kind = .agg_ptr, .ty = os, .val = recv.val };
        return try self.copyBuffer(os, recv);
    }
    const relative = eq(u8, name, "is_relative");
    if (relative or eq(u8, name, "has_root") or eq(u8, name, "is_absolute")) {
        const bytes = try self.borrowedPath(recv);
        const first = try self.b.memchr(bytes.val, try self.b.constU64('/'), bytes.len);
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (relative) .cmp_ne else .cmp_eq, first, try self.b.constU64(0)) };
    }
    if (eq(u8, name, "try_exists")) {
        const result = try self.fsQuery(try self.borrowedPath(recv), .fs_metadata);
        const b = &self.b;
        const zero = try b.constU64(0);
        const ok = try b.cmp(.cmp_eq, try b.load64(result.val, 0), zero);
        const code = try b.load64(result.val, 8);
        const missing = try b.bitOr(try b.cmp(.cmp_eq, code, try b.constU64(2)), try b.cmp(.cmp_eq, code, try b.constU64(20)));
        // Reuse the larger metadata result slot, preserving other errors.
        const failed = try b.cmp(.cmp_eq, try b.bitOr(ok, missing), zero);
        try b.store64(result.val, failed, 0);
        try b.store64(result.val, try b.select(.u64, failed, code, ok), 8);
        const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_BOOL, try self.tctx.internIoError(self.gpa));
        return Val{ .kind = .agg_ptr, .ty = result_ty, .val = result.val };
    }
    if (eq(u8, name, "as_path")) return try self.borrowedPath(recv);
    if (eq(u8, name, "metadata")) return try self.fsQuery(try self.borrowedPath(recv), .fs_metadata);
    if (eq(u8, name, "symlink_metadata")) return try self.fsQuery(try self.borrowedPath(recv), .fs_symlink_metadata);
    if (eq(u8, name, "canonicalize")) return try self.fsQuery(try self.borrowedPath(recv), .fs_canonicalize);
    const extension = std.mem.eql(u8, name, "extension");
    const component = extension or eq(u8, name, "file_stem") or eq(u8, name, "parent") or (owned and eq(u8, name, "pop")) or std.mem.eql(u8, name, "file_name");
    const to_str = std.mem.eql(u8, name, "to_str");
    if (!(dir or file or exists or component or to_str or eq(u8, name, "as_os_str") or
        std.mem.eql(u8, name, "display") or std.mem.eql(u8, name, "to_string_lossy"))) return null;
    var path = try self.coerceToByteSlice(recv);
    path.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    if (component) {
        if (eq(u8, name, "parent")) path.ty = try self.tctx.internPathRef(self.gpa, false);
        return try self.pathComponent(path, name, recv.val);
    }
    if (std.mem.eql(u8, name, "to_string_lossy")) return try self.lossyUtf8(path);
    if (to_str) {
        const opt = try self.emitOptionSome(path, typeck.TY_ERROR);
        const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ path.val, path.len });
        try self.b.store64(opt.val, valid, 0);
        return opt;
    }
    if (dir or file or exists) {
        const result = try self.fsQuery(path, .fs_metadata);
        const ok = try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0));
        const yes = if (exists) ok else try self.b.bitAnd(ok, try self.pathMode(try self.b.load64(result.val, 8), if (dir) 0o040000 else 0o100000));
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = yes };
    }
    return path;
}

pub fn fsQuery(self: *FnLowerer, input: Val, operation: Helper) !Val {
    const payload = switch (operation) {
        .fs_read_dir => try self.tctx.internReadDir(self.gpa),
        .fs_canonicalize => try self.pathBufType(),
        .fs_metadata, .fs_symlink_metadata, .file_metadata => try self.tctx.internMetadata(self.gpa),
        else => return error.UnsupportedConstruct,
    };
    const ty = try self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa));
    if ((operation == .fs_metadata or operation == .fs_symlink_metadata or operation == .file_metadata) and std.mem.eql(u8, self.ast().cfg_env.target_os, "windows")) return windowsMetadata(self, input, operation, ty);
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const helper_id = try self.helper(operation);
    if (operation == .file_metadata) {
        _ = try self.b.call(helper_id, .void, &.{ slot, try self.b.load64(input.val, 0) });
    } else {
        _ = try self.b.call(helper_id, .void, &.{ slot, input.val, input.len });
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn readDirNext(self: *FnLowerer, receiver: Val) anyerror!Val {
    const recv = try self.loadThroughRefs(receiver);
    const entry = try self.tctx.internDirEntry(self.gpa);
    const result = try self.tctx.internResult(self.gpa, entry, try self.tctx.internIoError(self.gpa));
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, result));
    const idx = try self.b.load64(recv.val, 24);
    const has = try self.b.cmp(.cmp_ult, idx, try self.b.load64(recv.val, 8));
    const some = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(has, some, done);
    try enter(&self.b, some);
    const ptr = try self.b.gep(try self.b.load64(recv.val, 0), idx, self.tctx.layoutOf(entry).size);
    const one = try self.b.constU64(1);
    try self.b.store64(opt.val, one, 0);
    // emitOptionNone zeroed the nested Result tag (Ok).
    try self.emitStoreTyped(opt.val, 16, entry, .{ .kind = .agg_ptr, .ty = entry, .val = ptr });
    try self.b.store64(recv.val, try self.b.add(idx, one), 24);
    try self.b.jump(done);
    try enter(&self.b, done);
    return opt;
}

pub fn pathMode(self: *FnLowerer, mode: ValueId, expected: u64) !ValueId {
    const kind = try self.b.bitAnd(mode, try self.b.constU64(0o170000));
    return self.b.cmp(.cmp_eq, kind, try self.b.constU64(expected));
}

// Both Win32 records start with attributes and three FILETIMEs. Keep the
// attributes next to the normalized mode so a hidden file stays distinct
// from a writable one.
fn windowsMetadata(self: *FnLowerer, input: Val, operation: Helper, ty: TypeId) anyerror!Val {
    const b = &self.b;
    const slot = try self.zeroedSlot(ty);
    const info = try self.emitEntryAlloca(52, 8);
    const zero = try b.constU64(0);
    const fd = operation == .file_metadata;
    var path: ?Val = null;
    const rc = if (fd) blk: {
        const sym = try self.out.module.internExternSym(self.gpa, "GetFileInformationByHandle");
        break :blk try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.load64(input.val, 0), info });
    } else blk: {
        const wide = try @import("../methods/string_vec.zig").wideBuffer(self, input);
        try self.pushVec(wide, .{ .kind = .scalar, .val = zero, .ty = typeck.TY_U16 });
        path = wide;
        const sym = try self.out.module.internExternSym(self.gpa, "GetFileAttributesExW");
        break :blk try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.load64(wide.val, 0), zero, info });
    };
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, rc, zero), fail, ok);
    try enter(b, fail);
    const last = try self.out.module.internExternSym(self.gpa, "GetLastError");
    const code = try b.callIndirect(try b.externAddr(last), .u64, &.{});
    try b.store64(slot, try b.constU64(1), 0);
    try b.store64(slot, code, 8);
    try b.jump(done);
    try enter(b, ok);
    const attrs = try b.load32(info, 0);
    try b.store32(slot, attrs, 12);
    var mode = try b.select(.u64, try b.bitAnd(attrs, try b.constU64(16)), try b.constU64(0o040000), try b.constU64(0o100000));
    if (operation == .fs_symlink_metadata) mode = try b.select(.u64, try b.bitAnd(attrs, try b.constU64(1024)), try b.constU64(0o120000), mode);
    try b.store32(slot, mode, 8);
    const size_off: u32 = if (fd) 32 else 28;
    const high = try b.shl(try b.load32(info, size_off), try b.constU64(32));
    try b.store64(slot, try b.bitOr(high, try b.load32(info, size_off + 4)), 16);
    const hz = try b.constU64(10_000_000);
    inline for (.{ runtime_helpers.MetadataTime.created, runtime_helpers.MetadataTime.accessed, runtime_helpers.MetadataTime.modified }, 0..) |field, i| {
        const ticks = try b.load64(info, 4 + i * 8);
        const dst = 8 + @backingInt(field);
        try b.store64(slot, try b.sub(try b.udiv(ticks, hz), try b.constU64(11_644_473_600)), dst);
        try b.store64(slot, try b.mul(try b.urem(ticks, hz), try b.constU64(100)), dst + 8);
    }
    try b.jump(done);
    try enter(b, done);
    if (path) |wide| try self.dropValue(wide);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}
