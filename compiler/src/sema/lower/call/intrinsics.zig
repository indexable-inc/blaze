const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const ValueId = root.ValueId;
const Val = root.Val;
const emitExit = root.emitExit;
const FnLowerer = root.FnLowerer;
const FdMethod = FnLowerer.FdMethod;
const standard_streams = FnLowerer.standard_streams;
const ReadOp = FnLowerer.ReadOp;
const ReaderAdapterOp = FnLowerer.ReaderAdapterOp;
const primitiveFromName = root.primitiveFromName;
const CallSite = @import("dispatch.zig").CallSite;
const lowerArgument = @import("construct.zig").lowerArgument;
const unknownFunction = @import("construct.zig").unknownFunction;
const removeDirAll = @import("filesystem_net.zig").removeDirAll;

pub fn lowerIntrinsics(self: *FnLowerer, site: *const CallSite, path_tags: []const lexer.TokenTag, path_turbofish: ?[2]u32) anyerror!?Val {
    if (try @import("simd.zig").lower(self, site)) |value| return value;
    if (try lowerNeon(self, site, path_turbofish)) |value| return value;
    const args = site.args;
    const call_node = site.call_node;
    const hint_ty = site.hint_ty;
    const path_end = site.path_end;
    const segs = site.segs;
    const last_str = site.last_str;
    const scoped_owner = site.scoped_owner;

    if (segs.len >= 2) {
        const ns = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (scoped_owner == null and args.len == 2 and std.mem.eql(u8, ns, "char") and std.mem.eql(u8, last_str, "from_digit")) {
            const num = try self.toScalar(try lowerArgument(self, args[0], typeck.TY_U32) orelse return try self.poisonVal());
            const radix = try self.toScalar(try lowerArgument(self, args[1], typeck.TY_U32) orelse return try self.poisonVal());
            try self.emitBoundsCheck(try self.scalarRange(radix, 2, 36));
            const valid = try self.b.cmp(.cmp_ult, num, radix);
            const decimal = try self.b.cmp(.cmp_ult, num, try self.b.constU64(10));
            const offset = try self.b.select(.u64, decimal, try self.b.constU64('0'), try self.b.constU64('a' - 10));
            return try self.scalarOption(typeck.TY_CHAR, try self.b.add(num, offset), valid);
        }
        const layout_array = args.len == 1 and std.mem.eql(u8, last_str, "array");
        const unchecked = std.mem.eql(u8, last_str, "from_size_align_unchecked");
        if (scoped_owner == null and std.mem.eql(u8, ns, "Layout") and args.len == 2 and (unchecked or std.mem.eql(u8, last_str, "from_size_align"))) {
            const bytes = try self.toScalar(try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal());
            const alignment = try self.toScalar(try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return try self.poisonVal());
            const layout_ty = try self.tctx.internAllocLayout(self.gpa, self.ws);
            const ty = if (unchecked) layout_ty else try self.tctx.internResult(self.gpa, layout_ty, typeck.TY_VOID);
            const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
            if (unchecked) {
                try self.b.store64(slot, bytes, 0);
                try self.b.store64(slot, alignment, 8);
                return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
            }
            // For a nonzero power of two, padded size fits isize iff size <= MAX - (align - 1).
            const mask = try self.b.sub(alignment, try self.b.constU64(1));
            const max = try self.b.constU64(std.math.maxInt(i64));
            const bad_mask = try self.b.cmp(.cmp_ne, try self.b.bitAnd(alignment, mask), try self.b.constU64(0));
            const invalid = try self.b.bitOr(bad_mask, try self.b.cmp(.cmp_ult, max, mask));
            const overflow = try self.b.cmp(.cmp_ult, try self.b.sub(max, mask), bytes);
            try self.b.store64(slot, try self.b.bitOr(invalid, overflow), 0);
            try self.b.store64(slot, bytes, 8);
            try self.b.store64(slot, alignment, 16);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (scoped_owner == null and std.mem.eql(u8, ns, "Layout") and
            (layout_array or (args.len == 0 and std.mem.eql(u8, last_str, "new"))))
        {
            const span = path_turbofish orelse return error.UnsupportedConstruct;
            const elem = try self.resolveTypeSpan(span[0], if (path_tags[span[1]] == .shr) path_end else span[1]);
            if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(elem);
            const stride = try self.b.constU64(layout.size);
            const alloc_layout = try self.tctx.internAllocLayout(self.gpa, self.ws);
            const ty = if (layout_array) try self.tctx.internResult(self.gpa, alloc_layout, typeck.TY_VOID) else alloc_layout;
            const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
            const off: u32 = if (layout_array) 8 else 0;
            var bytes = stride;
            if (layout_array) {
                const count = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal()));
                // Rust limits the padded allocation to isize::MAX. ZST counts are unrestricted.
                const limit: u64 = if (layout.size == 0) std.math.maxInt(u64) else @as(u64, std.math.maxInt(i64)) / layout.size;
                try self.b.store64(slot, try self.b.cmp(.cmp_ult, try self.b.constU64(limit), count), 0);
                bytes = try self.b.mul(count, stride);
            }
            try self.b.store64(slot, bytes, off);
            try self.b.store64(slot, try self.b.constU64(layout.@"align"), off + 8);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        const alloc_ns = scoped_owner == null and std.mem.eql(u8, ns, "alloc") and (segs.len == 2 or
            (segs.len == 3 and (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") or
                std.mem.eql(u8, self.tokSlice(segs.toks[0]), "alloc"))));
        const dealloc = args.len == 2 and std.mem.eql(u8, last_str, "dealloc");
        if (alloc_ns and (dealloc or (args.len == 1 and
            (std.mem.eql(u8, last_str, "alloc") or std.mem.eql(u8, last_str, "alloc_zeroed")))))
        {
            const ptr = if (dealloc) try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())) else undefined;
            const layout = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return try self.poisonVal());
            if (layout.kind != .agg_ptr or layout.ty != self.tctx.alloc_layout)
                return error.UnsupportedConstruct;
            const bytes = try self.b.load64(layout.val, 0);
            const alignment = try self.b.load64(layout.val, 8);
            const small_align = try self.b.cmp(.cmp_ule, alignment, try self.b.constU64(16));
            // Slab and large allocations both start on a 16-byte boundary.
            // For stronger alignments reserve one alignment unit and record
            // the original pointer in the last word before the aligned payload.
            const zero = try self.b.constU64(0);
            const word = try self.b.constU64(8);
            const aligned = try self.b.createBlock();
            const done = try self.b.createBlock();
            const result = self.allocVarId();
            const base = if (dealloc) ptr else blk: {
                const padded = try self.b.add(bytes, alignment);
                const size = try self.b.select(.u64, small_align, bytes, padded);
                break :blk try self.b.call(try self.helper(.box_alloc), .ptr, &.{size});
            };
            try self.b.writeVar(result, self.b.current_block, base);
            try self.b.branch(small_align, done, aligned);
            self.b.switchToBlock(aligned);
            try self.b.sealBlock(aligned);
            if (dealloc) {
                try self.b.writeVar(result, aligned, try self.b.load64(try self.b.sub(base, word), 0));
            } else {
                const mask = try self.b.sub(zero, alignment);
                const payload = try self.b.bitAnd(try self.b.add(base, alignment), mask);
                try self.b.store64(try self.b.sub(payload, word), base, 0);
                try self.b.writeVar(result, aligned, payload);
            }
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            const data = try self.b.readVar(result, done);
            if (dealloc) {
                _ = try self.b.call(try self.helper(.box_free), .void, &.{data});
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, typeck.TY_U8, true), .val = data };
        }
        if (alloc_ns and args.len == 1 and std.mem.eql(u8, last_str, "handle_alloc_error")) {
            _ = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, ns, "process") and std.mem.eql(u8, last_str, "exit")) {
            const status = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return try self.poisonVal());
            try emitExit(&self.b, self.opts, self.abi.ssa_ret_type, status.val);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, last_str, "lock")) {
            inline for (standard_streams) |stream| {
                if (std.mem.eql(u8, ns, @tagName(stream.handle))) {
                    const input = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                    if (self.tctx.hostType(stream.handle) != self.tctx.derefAll(input.ty)) return error.UnsupportedConstruct;
                    return try self.lockStream(input, stream.guard);
                }
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, ns, "BufReader") or std.mem.eql(u8, ns, "BufWriter")) and
            ((args.len == 1 and std.mem.eql(u8, last_str, "new")) or (args.len == 2 and std.mem.eql(u8, last_str, "with_capacity"))))
        {
            if (std.mem.eql(u8, ns, "BufReader")) return try self.newBufReader(args);
            const capacity = if (args.len == 2) (try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal()).val else try self.b.constU64(8192);
            const inner = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return try self.poisonVal());
            const ty = try self.tctx.internBufWriter(self.gpa, self.ws, inner.ty);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, try self.b.call(try self.helper(.box_alloc), .ptr, &.{capacity}), 0);
            try self.b.store64(slot, try self.b.constU64(0), 8);
            try self.b.store64(slot, capacity, 16);
            try self.emitStoreTyped(slot, 24, inner.ty, inner);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len > 0 and (std.mem.eql(u8, ns, "Read") or std.mem.eql(u8, ns, "BufRead") or std.mem.eql(u8, ns, "BufReader") or std.mem.eql(u8, ns, "Take")) and
            (std.meta.stringToEnum(ReadOp, last_str) != null or std.meta.stringToEnum(ReaderAdapterOp, last_str) != null or
                std.mem.eql(u8, last_str, "lines") or std.mem.eql(u8, last_str, "get_ref") or std.mem.eql(u8, last_str, "get_mut") or std.mem.eql(u8, last_str, "into_inner")))
        {
            const reader = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            if (try self.readerMethod(reader, null, last_str, args[1..])) |value| return value;
            if (args.len == 2 and (std.mem.eql(u8, last_str, "read") or std.mem.eql(u8, last_str, "read_to_end")))
                return try self.lowerFdRead(reader, args[1], std.mem.eql(u8, last_str, "read_to_end"));
            return error.UnsupportedConstruct;
        }
        if (scoped_owner == null and args.len == 1) {
            const file = std.mem.eql(u8, ns, "File");
            const owned = std.mem.eql(u8, ns, "OwnedFd");
            const from_raw = std.mem.eql(u8, ns, "FromRawFd");
            if ((file or std.mem.eql(u8, ns, "FromRawHandle")) and std.mem.eql(u8, last_str, "from_raw_handle")) {
                const handle = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                const ty = try self.tctx.internHost(self.gpa, self.ws, .File);
                const slot = try self.emitEntryAlloca(8, 8);
                try self.b.store64(slot, try self.toScalar(handle), 0);
                return Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
            }
            if ((file or owned or from_raw) and std.mem.eql(u8, last_str, "from_raw_fd")) {
                const descriptor = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return try self.poisonVal());
                const kind: resolve.HostType = if (owned or (from_raw and self.tctx.hostType(.OwnedFd) == hint_ty)) .OwnedFd else .File;
                return try self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, kind), try self.toScalar(descriptor));
            }
            if (file and std.mem.eql(u8, last_str, "from")) {
                const source = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                if (self.tctx.hostType(.OwnedFd) != source.ty) return error.UnsupportedConstruct;
                return try self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, .File), try self.b.load32(source.val, 0));
            }
            if (std.meta.stringToEnum(FdMethod, last_str)) |method| {
                const trait: []const u8 = switch (method) {
                    .as_fd => "AsFd",
                    .as_raw_fd => "AsRawFd",
                    .into_raw_fd => "IntoRawFd",
                    .try_clone_to_owned => "BorrowedFd",
                };
                if (std.mem.eql(u8, ns, trait) or file or owned or std.mem.eql(u8, ns, "BorrowedFd")) {
                    if (try self.fsMethod((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()), last_str, &.{})) |value| return value;
                    return error.UnsupportedConstruct;
                }
            }
        }
        if (scoped_owner == null and args.len == 0 and
            ((std.mem.eql(u8, ns, "OpenOptions") and std.mem.eql(u8, last_str, "new")) or
                (std.mem.eql(u8, ns, "File") and std.mem.eql(u8, last_str, "options"))))
            return try self.newOpenOptions();
        if (scoped_owner == null and args.len == 1 and std.mem.eql(u8, ns, "File")) {
            if (std.mem.eql(u8, last_str, "create_new"))
                return try self.openFile(args[0], try self.b.constU64(0xa02), try self.b.constU64(0o666));
            const create = std.mem.eql(u8, last_str, "create");
            if (create or std.mem.eql(u8, last_str, "open"))
                return try self.openFile(args[0], try self.b.constU64(if (create) 0x601 else 0), try self.b.constU64(0o666));
        }
        if (args.len == 1 and (std.mem.eql(u8, ns, "Metadata") or std.mem.eql(u8, ns, "MetadataExt") or
            (scoped_owner == null and std.mem.eql(u8, ns, "File") and std.mem.eql(u8, last_str, "metadata"))))
        {
            if (try self.fsMethod((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()), last_str, &.{})) |value| return value;
            return unknownFunction(self, call_node, segs);
        }
        if (args.len == 0 and std.mem.eql(u8, ns, "process") and std.mem.eql(u8, last_str, "id"))
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.syscall(20, &.{}) };
        if (std.mem.eql(u8, ns, "fs")) {
            const fs = @import("../stdlib.zig");
            if (args.len == 1 and std.mem.eql(u8, last_str, "remove_dir_all")) {
                const path = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
                return try removeDirAll(self, try self.coerceToByteSlice(path));
            }
            if (std.meta.stringToEnum(fs.PathMutation, last_str)) |op| {
                if (args.len != @as(usize, if (op == .rename) 2 else 1)) return unknownFunction(self, call_node, segs);
                var paths: [2]Val = undefined;
                for (args, 0..) |arg, i| paths[i] = try self.coerceToByteSlice(try lowerArgument(self, arg, typeck.TY_ERROR) orelse return try self.poisonVal());
                return try fs.mutatePaths(self, op, paths[0..args.len]);
            }
            const directory = std.mem.eql(u8, last_str, "read_dir");
            const link = std.mem.eql(u8, last_str, "symlink_metadata");
            const canonical = std.mem.eql(u8, last_str, "canonicalize");
            if (args.len == 1 and (directory or link or canonical or std.mem.eql(u8, last_str, "metadata"))) {
                return try self.fsQuery(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())), if (directory) .fs_read_dir else if (link) .fs_symlink_metadata else if (canonical) .fs_canonicalize else .fs_metadata);
            }
            const as_string = std.mem.eql(u8, last_str, "read_to_string");
            if (args.len == 1 and (as_string or std.mem.eql(u8, last_str, "read"))) {
                return try self.lowerFsRead(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())), as_string);
            }
            if (args.len == 2 and std.mem.eql(u8, last_str, "write")) {
                const path = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
                return try self.lowerWrite(path, try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal())));
            }
        }
        if (std.mem.eql(u8, ns, "io")) {
            if (args.len == 1 and std.mem.eql(u8, last_str, "read_to_string"))
                return try self.readString((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
            if (args.len == 2 and std.mem.eql(u8, last_str, "copy")) {
                const reader = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                return try self.transferBytes(reader, .{ .writer = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()) });
            }
        }
        if (std.mem.eql(u8, ns, "io") and args.len == 1 and std.mem.eql(u8, last_str, "repeat")) {
            const byte = (try lowerArgument(self, args[0], typeck.TY_U8) orelse return try self.poisonVal());
            const ty = try self.tctx.internIoAdapter(self.gpa, self.ws, .Repeat);
            const slot = try self.emitEntryAlloca(1, 1);
            try self.emitStoreTyped(slot, 0, typeck.TY_U8, byte);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len == 0 and std.mem.eql(u8, ns, "io")) {
            if (std.mem.eql(u8, last_str, "empty"))
                return try self.literalBytes("", try self.tctx.internIoAdapter(self.gpa, self.ws, .Empty));
            if (std.mem.eql(u8, last_str, "sink"))
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internIoAdapter(self.gpa, self.ws, .Sink), .val = try self.emitEntryAlloca(1, 1) };

            inline for (standard_streams) |stream| {
                if (std.mem.eql(u8, last_str, stream.name)) {
                    const slot = try self.emitEntryAlloca(8, 8);
                    try self.b.store64(slot, try self.b.constU64(stream.fd), 0);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, stream.handle), .val = slot };
                }
            }
        }
        if (std.mem.eql(u8, ns, "env")) {
            if (args.len == 0 and std.mem.eql(u8, last_str, "home_dir")) return try self.envDir(.home);
            if (args.len == 0 and std.mem.eql(u8, last_str, "temp_dir")) return try self.envDir(.temp);
            if (args.len == 1 and std.mem.eql(u8, last_str, "split_paths")) {
                var paths = try self.coerceToByteSlice(try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())));
                paths.ty = typeck.TY_SLICE_U8;
                var spec = (try self.iteratorSource(paths, false)) orelse return error.UnsupportedConstruct;
                spec.mode = .{ .split = .{
                    .pred = try self.iterCallable(parser.null_node),
                    .delimiter = try self.b.constU64(':'),
                    .done = try self.iteratorCounter(),
                    .kind = .plain,
                    .yield_path_buf = true,
                } };
                return try self.iteratorHandle(spec);
            }
            const os = std.mem.eql(u8, last_str, "var_os");
            if (args.len == 1 and (os or std.mem.eql(u8, last_str, "var")))
                return try self.envVar(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())), os);
            if (args.len == 0 and std.mem.eql(u8, last_str, "current_dir"))
                return try self.fsQuery(try self.literalBytes(".", typeck.TY_SLICE_U8), .fs_canonicalize);
            if (args.len == 0 and std.mem.eql(u8, last_str, "current_exe")) {
                const g = try self.b.globalAddr(0);
                const argc = try self.b.load64(g, 0);
                const argv = try self.b.load64(g, 8);
                const iter = try self.ioObject(&self.out.args_iter_ty, "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
                const opt = try self.emitEntryAlloca(32, 8);
                _ = try self.b.call(try self.helper(.args_next), .void, &.{ opt, iter.val });
                const has = try self.b.load64(opt, 0);
                const zero = try self.b.constU64(0);
                const ptr = try self.b.select(.u64, has, try self.b.load64(opt, 8), zero);
                const len = try self.b.select(.u64, has, try self.b.load64(opt, 16), zero);
                return try self.fsQuery(.{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len }, .fs_canonicalize);
            }
        }
        const os_args = std.mem.eql(u8, last_str, "args_os");
        if (args.len == 0 and std.mem.eql(u8, ns, "env") and (os_args or std.mem.eql(u8, last_str, "args"))) {
            const g = try self.b.globalAddr(0);
            const argc = try self.b.load64(g, 0);
            const argv = try self.b.load64(g, 8);
            return try self.ioObject(if (os_args) &self.out.args_os_iter_ty else &self.out.args_iter_ty, if (os_args) "__ArgsOs" else "__Args", &.{ "argc", "argv", "idx" }, &.{ argc, argv, try self.b.constU64(0) });
        }
    }

    const scans = @import("../stdlib.zig");
    if (std.meta.stringToEnum(scans.ByteScan, last_str)) |op| scan: {
        if (args.len != op.arity() or try self.resolveFreeFnItem(segs) != null) break :scan;
        const ns = if (segs.len > 1) self.tokSlice(segs.toks[segs.len - 2]) else "";
        switch (op) {
            .likely, .unlikely => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "intrinsics") and !std.mem.eql(u8, ns, "hint")) break :scan;
                return try lowerArgument(self, args[0], typeck.TY_BOOL) orelse return try self.poisonVal();
            },
            .fast_utf8_valid_up_to, .ascii_valid_impl, .ascii_to_ascii_impl, .ascii_to_basic_latin_impl, .basic_latin_to_ascii_impl => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "ascii") and !std.mem.eql(u8, ns, "utf_8")) break :scan;
                const input = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
                if (op == .fast_utf8_valid_up_to) {
                    const bytes = try self.coerceToByteSlice(input);
                    const slot = try self.emitEntryAlloca(16, 8);
                    const validate = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    const short = try self.b.cmp(.cmp_ult, bytes.len, try self.b.constU64(64));
                    try self.b.store64(slot, try self.b.constU64(0), 0);
                    try self.b.branch(short, done, validate);
                    self.b.switchToBlock(validate);
                    try self.b.sealBlock(validate);
                    const detail = try self.b.call(try self.helper(.utf8_error), .u64, &.{ bytes.val, bytes.len });
                    const valid = try self.b.cmp(.cmp_eq, detail, try self.b.constU64(std.math.maxInt(u64)));
                    const prefix = try self.b.lsr(detail, try self.b.constU64(2));
                    try self.b.store64(slot, try self.b.constU64(1), 0);
                    try self.b.store64(slot, try self.b.select(.u64, valid, bytes.len, prefix), 8);
                    try self.b.jump(done);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
                }
                const src = try self.coerceToByteSlice(input);
                const dst = if (args.len == 2) try self.coerceToByteSlice(try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()) else null;
                return try scans.scanBytes(self, op, src, dst, &.{});
            },
            .memchr, .memchr_iter, .memchr2, .memchr3, .memrchr, .memrchr2, .memrchr3 => {
                if (segs.len > 1 and !std.mem.eql(u8, ns, "memchr")) break :scan;
                var needles: [3]ValueId = undefined;
                const count = args.len - 1;
                for (args[0..count], 0..) |arg, i| needles[i] = try self.toScalar(try lowerArgument(self, arg, typeck.TY_U8) orelse return try self.poisonVal());
                const hay = try self.coerceToByteSlice(try lowerArgument(self, args[count], typeck.TY_ERROR) orelse return try self.poisonVal());
                if (op == .memchr_iter) return try self.ioObject(&self.out.byte_matches_ty, "__ByteMatches", &.{ "ptr", "needle", "len" }, &.{ hay.val, needles[0], hay.len });
                if (count == 1) return try self.bytePosition(hay, needles[0], op == .memrchr);
                return try scans.scanBytes(self, op, hay, null, needles[0..count]);
            },
        }
    }

    // 6. Built-in SFI 4 GiB `uxtw` memory intrinsics
    if (std.mem.eql(u8, last_str, "sfi_load8") and args.len == 1) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.sfiLoad8(idx) };
    }
    if (std.mem.eql(u8, last_str, "sfi_store8") and args.len == 2) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        const val = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()));
        try self.b.sfiStore8(idx, val);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (std.mem.eql(u8, last_str, "sfi_load64") and args.len == 1) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.sfiLoad64(idx) };
    }
    if (std.mem.eql(u8, last_str, "sfi_store64") and args.len == 2) {
        const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        const val = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()));
        try self.b.sfiStore64(idx, val);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (std.mem.eql(u8, last_str, "blaze_syscall") and args.len >= 1) {
        const num_txt = self.tokSlice(self.ast().nodes.items(.main_tok)[args[0]]);
        const sys_num: u32 = @intCast(typeck.parseRustInt(num_txt) orelse 1);
        var sargs: [6]ValueId = undefined;
        const n_sargs = @min(args.len - 1, 6);
        for (0..n_sargs) |si| {
            sargs[si] = try self.toScalar((try lowerArgument(self, args[si + 1], typeck.TY_ERROR) orelse return try self.poisonVal()));
        }
        const rv = try self.b.syscall(sys_num, sargs[0..n_sargs]);
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = rv };
    }

    if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "from_str_radix")) {
        if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
            if (self.tctx.isInt(pty) and !self.tctx.isInt128(pty)) {
                const input = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
                return try self.parseInteger(pty, input, try self.toScalar((try lowerArgument(self, args[1], typeck.TY_U32) orelse return try self.poisonVal())));
            }
        }
    }

    // Share method lowering for integer byte conversions and binary i128/u128 calls.
    if (segs.len >= 2 and (args.len == 2 or (args.len == 1 and
        (std.mem.eql(u8, last_str, "to_le_bytes") or std.mem.eql(u8, last_str, "to_be_bytes") or std.mem.eql(u8, last_str, "to_ne_bytes")))))
    {
        if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |pty| {
            if (self.tctx.isInt128(pty) or (args.len == 1 and self.tctx.isInt(pty))) {
                const lhs = try self.widen((try lowerArgument(self, args[0], pty) orelse return try self.poisonVal()), pty);
                return (try self.integerMethod(lhs, last_str, args[1..])) orelse error.UnsupportedConstruct;
            }
        }
    }

    return null;
}

const NeonCall = union(enum) {
    op: root.ssa.Neon,
    halfwords,
    doublewords,
    bits,
    lane,
    lane_q,
};

const neon_names = std.StaticStringMap(NeonCall).initComptime(.{
    .{ "vld1q_u8", NeonCall{ .op = .load } },
    .{ "vdupq_n_u8", NeonCall{ .op = .splat } },
    .{ "vceqq_u8", NeonCall{ .op = .eq } },
    .{ "vandq_u8", NeonCall{ .op = .and_ } },
    .{ "vorrq_u8", NeonCall{ .op = .or_ } },
    .{ "veorq_u8", NeonCall{ .op = .xor } },
    .{ "vmaxvq_u8", NeonCall{ .op = .max } },
    .{ "vminvq_u8", NeonCall{ .op = .min } },
    .{ "vaddvq_u8", NeonCall{ .op = .sum } },
    .{ "vshrn_n_u16", NeonCall{ .op = .shrn } },
    .{ "vqtbl1q_u8", NeonCall{ .op = .tbl } },
    .{ "vpmaxq_u8", NeonCall{ .op = .pmax } },
    .{ "vrev16q_u8", NeonCall{ .op = .rev16 } },
    .{ "vreinterpretq_u16_u8", NeonCall.halfwords },
    .{ "vreinterpretq_u64_u8", NeonCall.doublewords },
    .{ "vreinterpret_u64_u8", NeonCall.bits },
    .{ "vget_lane_u64", NeonCall.lane },
    .{ "vgetq_lane_u64", NeonCall.lane_q },
});

pub fn lowerNeon(self: *FnLowerer, site: *const CallSite, generic: ?[2]u32) anyerror!?Val {
    const name = if (site.imported_fn) |alias| self.ws.interner.get(alias.name) else site.last_str;
    const call = neon_names.get(name) orelse return null;
    const path = site.segs;
    if (site.imported_fn) |alias| {
        if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "aarch64")) return null;
    } else if (path.len > 1 and site.scoped_owner == null) {
        const owner = if (self.importedOwner(path)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(path.toks[path.len - 2]);
        if (!std.mem.eql(u8, owner, "aarch64")) return null;
    } else return null;

    const args = site.args;
    const immediate = call == .lane or call == .lane_q or (call == .op and call.op == .shrn);
    const binary = call == .op and call.op.binary();
    const arity: usize = if (binary or (immediate and generic == null)) 2 else 1;
    if (args.len != arity) return error.UnsupportedConstruct;
    // stdarch accepts both the legacy trailing argument and const generics.
    const imm = if (!immediate) 0 else if (generic) |span|
        self.evalConstArg(span[0], span[1]) orelse return error.UnsupportedConstruct
    else
        typeck.evalConstInAst(site.a, self.ws, self.res, self.tctx, self.file_id, args[1], &self.subst, 0) orelse return error.UnsupportedConstruct;
    const bytes = try self.neonVector("u8", true);
    const hint = switch (call) {
        .bits => try self.neonVector("u8", false),
        .lane, .lane_q => try self.neonVector("u64", call == .lane_q),
        .halfwords, .doublewords => bytes,
        .op => |op| switch (op) {
            .load => try self.tctx.internPtr(self.gpa, typeck.TY_U8, false),
            .splat => typeck.TY_U8,
            .shrn => try self.neonVector("u16", true),
            .eq, .and_, .or_, .xor, .tbl, .pmax, .max, .min, .sum, .rev16 => bytes,
        },
    };
    const a = try lowerArgument(self, args[0], hint) orelse return try self.poisonVal();
    const scalar = call == .op and (call.op == .load or call.op == .splat);
    if (!scalar and (a.kind != .agg_ptr or self.tctx.layoutOf(a.ty).size != self.tctx.layoutOf(hint).size)) return error.UnsupportedConstruct;
    switch (call) {
        .bits, .halfwords, .doublewords => return .{ .kind = .agg_ptr, .ty = try self.neonVector(if (call == .halfwords) "u16" else "u64", call != .bits), .val = a.val },
        .lane, .lane_q => {
            if (imm > @as(u64, @intFromBool(call == .lane_q))) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(a.val, @intCast(imm * 8)) };
        },
        .op => |op| {
            const none = root.ssa.NONE;
            const rhs = if (binary) blk: {
                const b = try lowerArgument(self, args[1], bytes) orelse return try self.poisonVal();
                if (b.kind != .agg_ptr or self.tctx.layoutOf(b.ty).size != 16) return error.UnsupportedConstruct;
                break :blk b.val;
            } else if (op == .shrn) blk: {
                if (imm < 1 or imm > 8) return error.UnsupportedConstruct;
                break :blk try self.b.constU64(imm);
            } else none;
            const dest = if (op.vectorResult()) try self.emitEntryAlloca(16, 16) else none;
            const result = try self.b.neon(op, if (scalar) try self.toScalar(a) else a.val, rhs, dest);
            if (op == .shrn) {
                const narrow = try self.emitEntryAlloca(8, 8);
                try self.b.store64(narrow, result, 0);
                return .{ .kind = .agg_ptr, .ty = try self.neonVector("u8", false), .val = narrow };
            }
            if (dest == none) return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = result };
            return .{ .kind = .agg_ptr, .ty = bytes, .val = result };
        },
    }
}
