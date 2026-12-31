//! Code that a running program loads: what its entry may take and give, how each side describes that, and what its
//! code may do. `packages/live/live-code.md` says why each rule is there.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const effect = @import("../effect.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const show = @import("../types/show.zig");
const Def = @import("../ids.zig").Def;
const Queue = @import("mod.zig").Queue;
const g = @import("../flow/graph.zig");
const symbols = @import("effects/symbols.zig");
const adapters = @import("dispatch.zig");
const T = ty.Term;
const S = []const u8;
const Writer = std.Io.Writer;
const fmt = std.fmt;
const mem = std.mem;

/// What a module takes from the program that opens it: one allocator, and the program's way to panic. A panic of std
/// in the module would have thread-locals, and an image with those never leaves memory.
pub const given = [_]S{
    "panic_impl",     "__rust_alloc",        "__rust_dealloc",
    "__rust_realloc", "__rust_alloc_zeroed", "__rust_alloc_error_handler",
};

pub fn isGiven(name: S) bool {
    for (given) |x| if (mem.eql(u8, x, name)) return true;
    return false;
}

/// What a call of a given function counts as: what the same function of std counts as in a program. By name, because
/// its declaration here need not carry std's marks.
pub fn givenRow(name: S) ?effect.Row {
    if (!isGiven(name)) return null;
    if (mem.eql(u8, name, "panic_impl")) return effect.bit(.panic);
    return if (mem.eql(u8, name, "__rust_dealloc")) 0 else effect.bit(.alloc);
}

/// The entry of a module, and what its image exports once it is made.
pub const Module = struct {
    entry: Def,
    /// The first is the entry. The second gives the address of the description: its length in eight bytes, then its
    /// text.
    functions: [2]ssa.FnId = @splat(0),
};

/// Two images with the same name here have the same layouts and the same calls. The value of the description is a
/// constant that a check can already ask for, so nothing about one build counts.
fn compiler() [32]u8 {
    const sources = @import("sources");
    var h = std.crypto.hash.Blake3.init(.{});
    for ([_]S{ &sources.code, &sources.native, @import("../../store/pins.zig").library_digest }) |part| h.update(part);
    var out: [16]u8 = undefined;
    h.final(&out);
    return fmt.bytesToHex(out, .lower);
}

const Rule = struct {
    queue: *Queue,
    lines: *Writer,
    /// Where the walk is: `entry's argument 1`, then the fields down to here.
    place: std.ArrayList(u8) = .empty,
    described: std.AutoHashMapUnmanaged(T, void) = .empty,
    /// What a type is refused for depends on how the entry can use it.
    walked: std.AutoHashMapUnmanaged(struct { t: T, writable: bool }, void) = .empty,

    const Error = anyerror;

    fn refuse(r: *Rule, t: T, comptime why: S) Error {
        var text: Writer.Allocating = .init(r.queue.a);
        text.writer.print("{s} is `", .{r.place.items}) catch return error.OutOfMemory;
        show.writePaths(&text.writer, r.queue.ts, r.queue.q, t) catch return error.OutOfMemory;
        text.writer.writeAll("`, and a module cannot share that: " ++ why) catch return error.OutOfMemory;
        r.queue.out.said.fault = text.written();
        return error.ModuleType;
    }

    fn at(r: *Rule, comptime format: S, args: anytype) !usize {
        const n = r.place.items.len;
        try r.place.print(r.queue.scratch, format, args);
        return n;
    }

    /// `writable`: the module can leave a value there that the program reads later. A borrow there could point to the
    /// module's own constants, whatever its lifetime says: `fn f(x: &mut &str) { *x = "text" }`.
    fn term(r: *Rule, t: T, writable: bool) Error!void {
        const ts = r.queue.ts;
        if ((try r.walked.getOrPut(r.queue.scratch, .{ .t = t, .writable = writable })).found_existing) return;
        switch (ts.get(t)) {
            .prim, .arbitrary_int => {},
            .ref => |x| {
                if (ts.tag(x.region) != .re_bound) {
                    return r.refuse(t, "the borrow can outlive the module. Own the value instead");
                }
                if (writable) {
                    return r.refuse(
                        t,
                        "the module could leave a pointer to its own constants there. Own the value instead",
                    );
                }
                try r.term(x.ty, x.mutability == .mut);
            },
            .ptr => return r.refuse(t, "nothing says what a raw pointer points to"),
            .slice => |x| {
                const n = try r.at("[..]", .{});
                defer r.place.shrinkRetainingCapacity(n);
                try r.term(x.elem, writable);
            },
            .array => |x| {
                const n = try r.at("[..]", .{});
                defer r.place.shrinkRetainingCapacity(n);
                try r.term(x.elem, writable);
            },
            .tuple => |x| for (ts.items(x.elems), 0..) |e, i| {
                const n = try r.at(".{d}", .{i});
                defer r.place.shrinkRetainingCapacity(n);
                try r.term(e.term(), writable);
            },
            .pattern => |x| try r.term(x.ty, writable),
            .adt => |x| try r.nominal(t, x.def, ts.items(x.args), writable),
            .fn_def, .fn_ptr => return r.refuse(t, "the function goes away with the code that it is in"),
            .closure, .coroutine_closure => return r.refuse(t, "the closure's code goes away with the module"),
            .coroutine => return r.refuse(t, "the future's code goes away with the module"),
            .dynamic => return r.refuse(t, "the object's functions go away with the code that they are in"),
            .foreign => return r.refuse(t, "nobody knows what it holds"),
            .each_field,
            .alias,
            .param,
            .infer,
            .placeholder,
            .err,
            .re_infer,
            .re_static,
            .re_erased,
            .re_param,
            .re_bound,
            .re_placeholder,
            .ct_param,
            .ct_int,
            .ct_tree,
            .ct_str,
            .ct_unevaluated,
            .ct_infer,
            .list,
            .sig,
            .is_trait,
            .is_projection,
            .outlives_region,
            .outlives_ty,
            .const_has_type,
            .const_holds,
            .exists_trait,
            .exists_projection,
            .exists_auto,
            => return error.GapOpenInstance,
        }
    }

    /// The library's owners of heap memory. Their fields are raw pointers, and these are known to point to nothing but
    /// what the allocator gave. An empty `HashMap` points to a static, so it is not among them.
    const Owner = enum {
        @"alloc::vec::Vec",
        @"alloc::string::String",
        @"alloc::collections::vec_deque::VecDeque",
        @"alloc::collections::btree::map::BTreeMap",
    };

    fn owner(r: *Rule, d: Def) !?Owner {
        const global = r.queue.q.lang(.global_alloc_ty) orelse return null;
        if (global.crate != d.crate) return null;
        var text: Writer.Allocating = .init(r.queue.scratch);
        show.path(&text.writer, r.queue.q, d) catch return error.OutOfMemory;
        return std.meta.stringToEnum(Owner, text.written());
    }

    fn nominal(r: *Rule, t: T, d: Def, args: []const ty.Arg, writable: bool) Error!void {
        const ts = r.queue.ts;
        const q = r.queue.q;
        const info = try q.adt(d);
        if (info.flags.phantom_data) return;
        if (info.flags.owned_box or try r.owner(d) != null) {
            if (args.len == 0) return;
            const allocator = ts.get(args[args.len - 1].term());
            if (allocator != .adt or allocator.adt.def != q.lang(.global_alloc_ty).?) {
                return r.refuse(t, "its memory is not of the program's allocator");
            }
            const n = try r.at("[..]", .{});
            defer r.place.shrinkRetainingCapacity(n);
            for (args[0 .. args.len - 1]) |arg| if (arg.sort == .ty) try r.term(arg.term(), writable);
            return;
        }
        const plain = try fold.forCode(ts, t);
        const first = !(try r.described.getOrPut(r.queue.scratch, plain)).found_existing;
        const layout = try r.queue.layout.get(plain);
        if (first) {
            try show.writePaths(r.lines, ts, q, plain);
            try r.lines.print(": {s} of {d} bytes, aligned to {d}\n", .{ switch (info.kind) {
                .struct_ => "struct",
                .enum_ => "enum",
                .union_ => "union",
            }, layout.size, layout.alignment });
        }
        const numbers: []const i128 = if (info.kind == .enum_)
            try r.queue.layout.discriminants(r.queue.scratch, info)
        else
            &.{};
        for (info.variants, 0..) |variant, v| {
            const word = q.text(q.name(variant.def));
            if (first and info.kind == .enum_) {
                try show.writePaths(r.lines, ts, q, plain);
                try r.lines.print("::{s}: {d}, number {d}\n", .{ word, numbers[v], v });
            }
            for (variant.fields, 0..) |field, i| {
                const said_name = q.text(q.name(field));
                const name = if (said_name.len == 0) try fmt.allocPrint(r.queue.scratch, "{d}", .{i}) else said_name;
                const n = try if (info.kind == .enum_) r.at("::{s}.{s}", .{ word, name }) else r.at(".{s}", .{name});
                defer r.place.shrinkRetainingCapacity(n);
                // With its lifetimes: erased, one of the entry's own would look like any other.
                const said = try fold.subst(ts, try q.typeOf(field), try ts.list(args));
                const open = ts.flags(said);
                const inner = if (open.has_alias or open.has_unevaluated)
                    try r.queue.normalized(said, T.no_args)
                else
                    said;
                if (first) {
                    try show.writePaths(r.lines, ts, q, plain);
                    try r.lines.print("{s}{s}.{s}: ", .{
                        if (info.kind == .enum_) "::" else "", if (info.kind == .enum_) word else "",
                        name,
                    });
                    try show.writePaths(r.lines, ts, q, try fold.forCode(ts, inner));
                    try r.lines.print(" at {d}\n", .{try @import("intrinsics.zig").fieldStart(
                        ts,
                        r.queue,
                        plain,
                        @intCast(v),
                        @intCast(i),
                    )});
                }
                try r.term(inner, writable or info.flags.unsafe_cell);
            }
        }
    }
};

/// The description of the function pointer type `t`, one fact on each line as `NAME: VALUE`, or why no module can have
/// an entry of this type. Two sides whose texts are equal agree on every byte that they share.
pub fn describe(queue: *Queue, t: T, name: S) anyerror!S {
    return write(queue, t, name) catch |err| if (err == error.WriteFailed) error.OutOfMemory else err;
}

fn write(queue: *Queue, t: T, name: S) anyerror!S {
    // Nothing records the names and layouts that it reads.
    if (queue.q.reads) |r| r.touch(.faulty);
    const ts = queue.ts;
    var text: Writer.Allocating = .init(queue.a);
    const w = &text.writer;
    var r: Rule = .{ .queue = queue, .lines = w };
    _ = try r.at("{s}", .{name});
    if (ts.tag(t) != .fn_ptr) return r.refuse(t, "its type has to be that of a function, such as `fn(&mut World)`");
    const sig = ts.get(ts.get(t).fn_ptr.sig).sig;
    if (sig.flags.is_unsafe) return r.refuse(t, "a safe call needs a safe function");
    if (sig.flags.variadic or sig.abi != .empty) return r.refuse(t, "the entry follows Rust's own convention");
    try w.print("compiler: {s}\npanic: {t}\nentry: ", .{ compiler(), queue.panic });
    try show.writePaths(w, ts, queue.q, try fold.forCode(ts, t));
    try w.writeByte('\n');
    const all = ts.items(sig.tys);
    for (all, 0..) |arg, i| {
        const last = i + 1 == all.len;
        const n = try if (last) r.at("'s result", .{}) else r.at("'s argument {d}", .{i + 1});
        defer r.place.shrinkRetainingCapacity(n);
        try r.term(arg.term(), last);
    }
    return text.written();
}

/// Makes the module of `queue.out.module_entry`: its functions, then the one that shows its description.
pub fn make(queue: *Queue, m: *Module, workers: anytype) !void {
    const q = queue.q;
    const ts = queue.ts;
    const out = queue.out;
    const d = m.entry;
    const name = q.text(q.name(d));
    out.at = d;
    const why: ?S = if (queue.panic != .unwind)
        "it has `panic = \"abort\"`, and a panic in it has to come back to the program"
    else if (q.kind(d) != .fn_)
        "only a function outside of impls can be one"
    else if ((try q.generics(d)).count() != 0)
        "it is generic, and a module has one function"
    else if (try adapters.tracked(q, d))
        "`#[track_caller]` asks for a place in the program"
    else
        null;
    if (why) |x| {
        out.said.fault = try fmt.allocPrint(queue.a, "`{s}` cannot be the entry of a module: {s}", .{ name, x });
        return error.ModuleEntry;
    }
    const said = try q.signature(d);
    const open = ts.flags(said.sig);
    const sig = if (open.has_alias or open.has_unevaluated) try queue.normalized(said.sig, T.no_args) else said.sig;
    const text = try describe(queue, try ts.make(.{ .fn_ptr = .{ .regions = said.regions, .sig = sig } }), name);
    const key = try ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
    try queue.demand(key, 1);
    try queue.finish(workers);
    if (queue.sections.begins()) return error.GapLinkSection;
    m.functions[0] = try queue.ids.get(key).?.pointer();
    const bytes = try mem.concat(queue.a, u8, &.{ mem.asBytes(&mem.nativeToLittle(u64, text.len)), text });
    var b = try ssa.SsaBuilder.init(queue.a, "", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.strPtr(try out.module.addAlignedRodata(queue.a, bytes, 8), @intCast(bytes.len)));
    m.functions[1] = try out.module.addFunction(queue.a, try b.finish());
}

/// Refuses a module that could tell the outside something, or keep something for itself: the program could not take its
/// code away afterwards. `edges` are those of the effects, with foreign functions after the jobs. Every function of the
/// image counts, also one that only a pointer reaches.
pub fn closed(queue: *Queue, starts: []const usize, edges: []const u32, names: []const S) !void {
    const jobs = queue.jobs.items;
    const paths: Paths = try .init(queue, starts, edges, names);
    var nearest: ?struct { at: u32, reason: S } = null;
    for (0..names.len) |i| {
        const reason: S = if (i >= jobs.len)
            try foreign(queue, queue.foreign.items[i - jobs.len]) orelse continue
        else blk: {
            const job = jobs[i];
            const made = queue.howOf(job);
            if (made.machine) |m| if (m.vendor) continue else break :blk "is assembly, and nobody knows what that does";
            const d = queue.ts.get(job.key).fn_def.def;
            break :blk if (made.external != null) try foreign(queue, d) orelse continue else continue;
        };
        if (nearest == null or paths.far[i] < paths.far[nearest.?.at]) {
            nearest = .{ .at = @intCast(i), .reason = reason };
        }
    }
    if (nearest) |x| return paths.refused(x.at, x.reason);
    const pool = &queue.pool;
    if (queue.sections.natives.items.len != 0 or queue.out.archives.len != 0) {
        queue.out.said.fault = "a module cannot link C code, because nobody knows what that keeps";
        return error.ModuleEffect;
    }
    // One of these is a second copy of what the program has, and it would be new after each load.
    var threads = pool.threads.keyIterator();
    if (threads.next()) |d| return keeps(queue, paths, d.*, "a thread-local");
    var statics = pool.statics.iterator();
    while (statics.next()) |e| {
        if (pool.image(e.value_ptr.*).writable) return keeps(queue, paths, e.key_ptr.*, "a static that can change");
    }
}

/// Why no module may call the C function that stands for `d`.
fn foreign(queue: *Queue, d: Def) !?S {
    const name = try queue.dispatch.symbol(queue, d) orelse
        adapters.normalize(queue.out.target, try adapters.linkName(queue.q, d));
    if (isGiven(name)) return null;
    // It keeps a function to call when a thread ends.
    if (mem.eql(u8, name, "pthread_key_create")) return "keeps something for the module";
    // What std's personality asks the unwinder, about the frame that it was handed. It is in every image that can
    // unwind.
    for ([_]S{
        "_Unwind_GetGR",                   "_Unwind_SetGR",          "_Unwind_GetIP",
        "_Unwind_SetIP",                   "_Unwind_GetIPInfo",      "_Unwind_GetCFA",
        "_Unwind_GetLanguageSpecificData", "_Unwind_GetRegionStart", "_Unwind_GetTextRelBase",
        "_Unwind_GetDataRelBase",
    }) |x| {
        if (mem.eql(u8, x, name)) return null;
    }
    const known = symbols.of(name) orelse return "is not Rust, and nobody knows what it does";
    var all = known.yes;
    all.setUnion(known.perhaps);
    for ([_]symbols.Effect{ .panics, .allocates, .blocks, .abort }) |fine| all.remove(fine);
    return if (all.count() == 0)
        null
    else
        "does something that others can see. The program can do that and pass the result in";
}

fn keeps(queue: *Queue, paths: Paths, d: Def, comptime what: S) anyerror {
    for (queue.works.list.items, 0..) |work, i| {
        const body = work.body orelse continue;
        if (!takes(body, d)) continue;
        const reason = try fmt.allocPrint(
            queue.a,
            "uses `{s}`, " ++ what ++ ". A module keeps nothing: put it in what the program passes in",
            .{try pathOf(queue, d)},
        );
        return paths.refused(@intCast(i), reason);
    }
    queue.out.at = d;
    queue.out.said.fault = try fmt.allocPrint(
        queue.a,
        "the module has `{s}`, " ++ what ++ ". A module keeps nothing: put it in what the program passes in",
        .{try pathOf(queue, d)},
    );
    return error.ModuleEffect;
}

/// Whether the text of `body` takes the static `d`. A constant that points to one is not looked into: then the message
/// has no caller.
fn takes(body: *const g.Body, d: Def) bool {
    const is = struct {
        fn is(op: g.Operand, want: Def) bool {
            return op == .constant and op.constant.value == .static and std.meta.eql(op.constant.value.static, want);
        }
    }.is;
    for (body.operands) |op| if (is(op, d)) return true;
    for (body.statements) |s| switch (s) {
        .assign => |x| switch (x.value) {
            .use => |op| if (is(op, d)) return true,
            .repeat => |v| if (is(v.value, d)) return true,
            .cast => |v| if (is(v.value, d)) return true,
            .binary => |v| if (is(v.lhs, d) or is(v.rhs, d)) return true,
            .checked => |v| if (is(v.lhs, d) or is(v.rhs, d)) return true,
            .unchecked => |v| if (is(v.lhs, d) or is(v.rhs, d)) return true,
            .unary => |v| if (is(v.value, d)) return true,
            .thread_local => |at| if (std.meta.eql(at, d)) return true,
            .ref, .raw_ref, .discriminant, .aggregate, .size_of, .align_of, .runtime_check => {},
        },
        .copy_nonoverlapping => |x| if (is(x.from, d) or is(x.to, d)) return true,
        .set_discriminant, .storage_live, .storage_dead, .assume, .fake_read, .ascribe, .mention => {},
    };
    return false;
}

fn pathOf(queue: *Queue, d: Def) !S {
    var text: Writer.Allocating = .init(queue.a);
    show.path(&text.writer, queue.q, d) catch return error.OutOfMemory;
    return text.written();
}

/// How the calls of an image lead from its entry to each function.
const Paths = struct {
    queue: *Queue,
    names: []const S,
    /// The caller on a shortest path. Null where a pointer or the unwinder calls first: that function comes `far`
    /// behind all that the entry reaches.
    from: []const ?u32,
    far: []const u32,

    fn init(queue: *Queue, starts: []const usize, edges: []const u32, names: []const S) !Paths {
        const a = queue.scratch;
        const n = names.len;
        const from = try a.alloc(?u32, n);
        @memset(from, null);
        const far = try a.alloc(u32, n);
        @memset(far, 0);
        const met = try a.alloc(bool, n);
        @memset(met, false);
        const called = try a.alloc(bool, n);
        @memset(called, false);
        for (0..n) |i| {
            for (edges[starts[i]..starts[i + 1]]) |to| {
                called[to] = called[to] or to != i;
            }
        }
        const order = try a.alloc(u32, n);
        var count: usize = 0;
        var i: usize = 0;
        const entry = queue.ids.get(try queue.ts.make(.{ .fn_def = .{
            .def = queue.out.loads.?.entry,
            .args = T.no_args,
        } })).?.id;
        // The entry, then what nobody calls, then the rest: circles that only a pointer enters.
        for ([_]enum { entry, first, rest }{ .entry, .first, .rest }) |round| {
            for (0..n) |k| {
                if (met[k]) continue;
                switch (round) {
                    .entry => if (k != entry) continue,
                    .first => if (called[k]) continue,
                    .rest => {},
                }
                met[k] = true;
                far[k] = if (count == 0) 0 else far[order[count - 1]] + 1;
                order[count] = @intCast(k);
                count += 1;
                while (i < count) : (i += 1) {
                    const at = order[i];
                    for (edges[starts[at]..starts[at + 1]]) |to| {
                        if (!met[to]) {
                            met[to] = true;
                            from[to] = at;
                            far[to] = far[at] + 1;
                            order[count] = to;
                            count += 1;
                        }
                    }
                }
            }
        }
        return .{ .queue = queue, .names = names, .from = from, .far = far };
    }

    /// `at` breaks the rule. The message has the calls that lead there. Of those in the library only the first and the
    /// last count for who reads it, and the place is that of the last call in other code.
    fn refused(p: Paths, at: u32, reason: S) anyerror {
        const queue = p.queue;
        const jobs = queue.jobs.items;
        var library: u32 = 0;
        if (queue.root) |root| {
            for (root.options.libraries) |x| {
                library = @max(library, @backingInt(x.options.id) + 1);
            }
        }
        var path: std.ArrayList(u32) = .empty;
        var next: ?u32 = at;
        while (next) |v| : (next = p.from[v]) try path.append(queue.scratch, v);
        mem.reverse(u32, path.items);
        var text: std.ArrayList(u8) = .empty;
        var inside: usize = 0;
        queue.out.at = Def.none;
        for (path.items, 0..) |v, k| {
            const d = if (v < jobs.len) queue.ts.get(jobs[v].key).fn_def.def else queue.foreign.items[v - jobs.len];
            const own = !d.isMade() and d.crate >= library;
            if (own or queue.out.at == Def.none) queue.out.at = d;
            inside = if (own) 0 else inside + 1;
            const last = k + 1 == path.items.len;
            if (inside == 2 and !last) try text.appendSlice(queue.a, " -> ..");
            if (inside < 2 or last) try text.print(queue.a, "{s}{s}", .{ if (k == 0) "" else " -> ", p.names[v] });
        }
        try text.print(queue.a, ": `{s}` {s}", .{ p.names[at], reason });
        queue.out.said.fault = text.items;
        return error.ModuleEffect;
    }
};
