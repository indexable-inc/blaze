//! What each test of a program can reach: the content of every function, constant and static, whatever its number or
//! its address, and whether any of it asks something that is not in the program. Two equal keys mean that a test does
//! the same again, as long as `outside` is null and the file answers in `passed.zig` still hold.
//!
//! It goes by what code could do, never by what a run did, so what nobody here knows counts as outside. Three things
//! are left out, because no test that passes can tell: the runtime's own part of a panic and of captured output
//! (`hidden`, whose arguments still count), what the unwinder does, and where a panic says that it is
//! (`Kind.location`), as long as the test does not read that itself. An address as a number is not seen: a test that
//! depends on one is not repeatable.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const digest = ssa.digest;
const names = @import("../names/crate.zig");
const show = @import("../types/show.zig");
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Blake3 = std.crypto.hash.Blake3;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const math = std.math;
const mem = std.mem;

pub const Key = [16]u8;
/// `outside`: why it has to run every time. Tests of one `group` share memory that one of them can write to, so each
/// may depend on what the others did: all of them pass together, or nobody knows. The key has those of the others. `unread`:
/// it was not walked, because it was not to run. Nothing here says anything about it, and the others are described as
/// they are in a run without it.
pub const Test = struct {
    path: S,
    key: Key,
    outside: ?S,
    fixed: bool = false,
    group: ?u32 = null,
    streams: bool = false,
    unread: bool = false,
};

/// Why a test that the build did not ask about has to run.
const not_read = "nobody has looked at what it uses";

pub const Span = @import("../code/constants.zig").Span;

const Role = @import("../effect.zig").Footprint;
const effects = @import("../items/effects.zig");

/// System symbols have no declaration here. Only the first row is
/// independent of outside state on a given version of the system.
const System = struct { outside: ?S = null, sets: bool = false };
const system = std.StaticStringMap(System).initComptime(blk: {
    const Row = struct { names: S, outside: ?S = null, sets: bool = false };
    const rows = [_]Row{
        .{
            .names = "malloc calloc realloc reallocf free posix_memalign aligned_alloc memcpy memmove memset memcmp bcmp memchr memrchr strlen abort " ++
                "strerror_r __xpg_strerror_r __error __errno_location " ++
                "_tlv_atexit __cxa_thread_atexit_impl _Unwind_RaiseException _Unwind_Resume _Unwind_DeleteException " ++
                "acos asin atan atan2 cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax fmin fmod hypot ldexp log log10 log1p log2 pow rint round sin sinh sqrt tan tanh tgamma trunc " ++
                "acosf asinf atanf atan2f cbrtf ceilf copysignf cosf coshf erff erfcf expf exp2f expm1f fabsf fdimf floorf fmaf fmaxf fminf fmodf hypotf ldexpf logf log10f log1pf log2f powf rintf roundf sinf sinhf sqrtf tanf tanhf tgammaf truncf",
        },
        .{ .outside = "it asks for the limits of the system", .names = "sysconf" },
        .{
            .outside = "it reads the clock",
            .names = "clock_gettime clock_gettime_nsec_np gettimeofday mach_absolute_time time",
        },
        .{ .outside = "it uses random numbers", .names = "CCRandomGenerateBytes getrandom getentropy arc4random_buf" },
        .{
            .outside = "it uses threads",
            .names = "pthread_create pthread_join dispatch_semaphore_create dispatch_semaphore_wait dispatch_semaphore_signal __ulock_wait __ulock_wake_any __ulock_wake_all os_sync_wait_on_address os_sync_wake_by_address_any pthread_self",
        },
        .{ .outside = "it reads environment variables", .names = "getenv environ _NSGetEnviron" },
        .{ .outside = "it changes the current directory", .names = "chdir fchdir" },
        .{ .outside = "it maps memory", .names = "mmap mmap64" },
        .{
            .outside = "it uses files",
            .names = "open open64 openat stat stat64 fstat fstat64 lstat statx mkdir unlink unlinkat rename opendir readdir_r readdir64 realpath getcwd read write writev close",
        },
        .{ .outside = "it uses the network", .names = "socket connect bind getaddrinfo" },
        .{ .outside = "it starts programs", .names = "fork posix_spawnp posix_spawn execvp" },
        .{ .outside = "it asks who runs it", .names = "getuid geteuid getpwuid_r gethostname" },
        .{ .outside = "it asks where the program is", .names = "_NSGetExecutablePath" },
        .{ .outside = "it changes environment variables", .sets = true, .names = "setenv unsetenv putenv clearenv" },
    };
    @setEvalBranchQuota(50_000);
    var out: []const struct { S, System } = &.{};
    for (rows) |row| {
        var it = mem.tokenizeScalar(u8, row.names, ' ');
        while (it.next()) |w| out = out ++ .{.{ w, System{ .outside = row.outside, .sets = row.sets } }};
    }
    break :blk out;
});

const Edge = struct { to: u32, distance: u32 };
/// `own` has all that it says but for what the edges lead to.
const Node = struct {
    own: Key,
    edges: []const Edge,
    /// A trusted boundary still depends on its implementation for the key.
    implementation: []const Edge = &.{},
    outside: ?S = null,
    looks: bool = false,
    does: Does = .{},
};
/// What one test does to others without memory that they share by name.
const Does = packed struct(u8) {
    /// It says what a panic does.
    hooks: bool = false,
    /// It changes the environment.
    sets: bool = false,
    /// It asks for a backtrace, which `passed.zig` allows only where the environment turns it off.
    traces: bool = false,
    native_process: bool = false,
    inode: bool = false,
    metadata: bool = false,
    streams: bool = false,
    _: u1 = 0,

    fn refusal(x: Does) ?S {
        if (x.native_process) return "it can observe a native identifier or the timing of a child";
        if (x.inode) return "it reads an inode number";
        if (x.metadata) return "it reads platform-specific file metadata";
        return null;
    }

    fn add(x: *Does, y: Does) void {
        x.* = @bitCast(@as(u8, @bitCast(x.*)) | @as(u8, @bitCast(y)));
    }
};

const Graph = struct {
    a: A,
    q: *Worker,
    m: *const ssa.Module,
    owners: []const Def,
    /// By place. Those of threads are not here but in `threads`.
    spans: []const Span,
    threads: []const Span,
    tables: []const ssa.VtableEntry,
    /// Functions, spans, threads, imports.
    nodes: []?Node,
    known: std.AutoHashMapUnmanaged(Def, Role) = .empty,
    schedules: bool = false,
    child: bool = false,
    darwin: bool = false,

    fn functions(g: *const Graph) u32 {
        return @intCast(g.m.functions.items.len);
    }

    // Only modules supply defaults. A nested function does not inherit a
    // promise made about its enclosing function.
    fn role(g: *Graph, d: Def) error{ OutOfMemory, GapEffectArguments }!Role {
        if (d == Def.none or d.isMade()) return .ordinary;
        if (g.known.get(d)) |r| return r;
        const result = try effects.footprint(g.q, d) orelse inherited: {
            var parent = g.q.parent(d);
            while (parent) |p| : (parent = g.q.parent(p)) {
                if (g.q.kind(p) != .module) continue;
                break :inherited try g.role(p);
            }
            break :inherited .ordinary;
        };
        try g.known.put(g.a, d, result);
        return result;
    }

    fn span(g: *const Graph, global: bool, at: u32) ?Edge {
        const n = std.sort.partitionPoint(
            Span,
            g.spans,
            Span{ .at = at, .len = math.maxInt(u32), .global = global, .kind = .shared },
            struct {
                fn before(x: Span, s: Span) bool {
                    return !Span.less({}, x, s);
                }
            }.before,
        );
        if (n == 0) return null;
        const s = g.spans[n - 1];
        // One past the end is still an address of it.
        if (s.global != global or at - s.at > s.len) return null;
        return .{ .to = g.functions() + @as(u32, @intCast(n - 1)), .distance = at - s.at };
    }

    fn import(g: *const Graph, sym: u32) Edge {
        return .{ .to = @intCast(g.functions() + g.spans.len + g.threads.len + sym), .distance = 0 };
    }

    fn node(g: *Graph, i: u32) !*const Node {
        const slot = &g.nodes[i];
        if (slot.* == null) slot.* = made: {
            const n = g.functions();
            if (i < n) break :made try g.function(i);
            const s = i - n;
            if (s < g.spans.len) break :made try g.data(g.spans[s]);
            const t = s - g.spans.len;
            if (t < g.threads.len) break :made try g.data(g.threads[t]);
            break :made try g.imported(@intCast(t - g.threads.len));
        };
        return &slot.*.?;
    }

    fn imported(g: *Graph, sym: u32) !Node {
        const text = g.m.extern_syms.items[sym];
        var out: Node = .{ .own = keyOf(text), .edges = &.{} };
        const bare = bareName(ssa.Import.parse(text) catch return error.InvalidSymbol);
        if (system.get(bare)) |entry| {
            out.does.sets = entry.sets;
            out.outside = entry.outside;
        } else {
            const display = mem.cutPrefix(u8, bare, "\x01") orelse bare;
            out.outside = try fmt.allocPrint(g.a, "it calls `{s}` of the system", .{display});
        }
        return out;
    }

    fn data(g: *Graph, s: Span) !Node {
        const all = if (s.global) g.m.globals.items else g.m.rodata.items;
        // The module leaves out the zeros at the end of a thread's block. `len` counts them.
        const bytes = if (s.kind == .thread)
            all[@min(s.at, all.len)..@min(s.at + s.len, all.len)]
        else
            all[s.at..][0..s.len];
        var edges: ArrayList(Edge) = .empty;
        var h: Blake3 = .init(.{});
        h.update(@tagName(s.kind));
        digest.add(&h, @as(u64, s.len));
        h.update(bytes);
        var outside: ?S = null;
        if (s.global) {
            const list = g.m.data_pointers.items;
            var i = std.sort.partitionPoint(ssa.DataPointer, list, s.at, struct {
                fn before(at: u32, p: ssa.DataPointer) bool {
                    return p.at < at;
                }
            }.before);
            while (i < list.len and list[i].at < s.at + s.len) : (i += 1) {
                digest.add(&h, list[i].at - s.at);
                const to: ?Edge = switch (list[i].target) {
                    .rodata => |at| g.span(false, at),
                    .global => |at| g.span(true, at),
                    .function => |f| .{ .to = f, .distance = 0 },
                    .external => |x| to: {
                        digest.add(&h, x.distance);
                        break :to g.import(x.sym);
                    },
                };
                if (to) |e| try edges.append(g.a, e) else outside = lost;
            }
        } else {
            var i = std.sort.partitionPoint(ssa.VtableEntry, g.tables, s.at, struct {
                fn before(at: u32, e: ssa.VtableEntry) bool {
                    return e.rodata_offset < at;
                }
            }.before);
            while (i < g.tables.len and g.tables[i].rodata_offset < s.at + s.len) : (i += 1) {
                digest.add(&h, g.tables[i].rodata_offset - s.at);
                try edges.append(g.a, .{ .to = g.tables[i].callee, .distance = 0 });
            }
        }
        return .{ .own = end(&h), .edges = edges.items, .outside = outside };
    }

    const lost = "it uses data that the compiler cannot place";

    // The number must not escape to a store, phi, return or second argument.
    fn onlyUse(f: *const ssa.Function, value: u32, allowed: ?usize) bool {
        for (f.phi_incomings.items) |p| if (p.value == value) return false;
        var found = false;
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            switch (x.op.operands()) {
                .none => {},
                .lhs => if (x.lhs == value) return false,
                .pair, .triple => {
                    if (x.rhs == value or (x.op.operands() == .triple and x.aux == value)) return false;
                    if (x.lhs == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                },
                .arguments, .indirect => {
                    if (x.op == .call_indirect and x.aux == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                    for (f.callArgsOf(i)) |arg| {
                        if (arg == value) {
                            if (allowed != i or found) return false;
                            found = true;
                        }
                    }
                },
            }
        }
        return found == (allowed != null);
    }

    fn constant(f: *const ssa.Function, v: u32) ?u64 {
        const x = f.insts.get(v);
        return if (x.op == .const_u64) x.constVal() else null;
    }

    // Darwin passes a C int sign extended to a machine word.
    fn intSource(f: *const ssa.Function, v: u32) u32 {
        const right = f.insts.get(v);
        if (right.op != .asr or constant(f, right.rhs) != 32) return v;
        const left = f.insts.get(right.lhs);
        if (left.op != .shl or constant(f, left.rhs) != 32) return v;
        return left.lhs;
    }

    fn calleeRole(g: *Graph, id: u32) !Role {
        return if (id < g.owners.len) g.role(g.owners[id]) else .ordinary;
    }

    fn importName(g: *Graph, f: *const ssa.Function, id: u32) !S {
        const x = f.insts.get(id);
        if (x.op != .extern_addr) return "";
        return bareName(try ssa.Import.parse(g.m.extern_syms.items[x.lhs]));
    }

    // File::open already recorded all bytes before it returned. Only accept
    // a direct borrow from File, never a numeric descriptor or user AsRawFd.
    fn mappedFile(g: *Graph, f: *const ssa.Function, i: usize) !bool {
        const args = f.physicalArgs(i);
        if (args.len != 6 or constant(f, intSource(f, args[2])) != 1 or constant(f, intSource(f, args[3])) != 2) {
            return false;
        }
        const source = intSource(f, args[4]);
        if (source != args[4]) {
            const shift = f.insts.get(args[4]).lhs;
            if (!onlyUse(f, source, shift) or !onlyUse(f, shift, args[4])) return false;
        }
        const fd = f.insts.get(source);
        if (fd.op != .call or !onlyUse(f, args[4], i)) return false;
        return try g.calleeRole(fd.aux) == .file_fd;
    }

    fn observedImport(g: *Graph, f: *const ssa.Function, symbol: u32) !bool {
        if (!g.child or !g.darwin) return false;
        const name = try g.importName(f, symbol);
        const eql = mem.eql;
        if (eql(u8, name, "gethostname") or eql(u8, name, "munmap")) return true;
        if (!eql(u8, name, "mmap") and !eql(u8, name, "sysconf")) return false;
        for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, i| {
            if (op != .call_indirect or callee != symbol) continue;
            if (!onlyUse(f, symbol, i)) return false;
            if (eql(u8, name, "mmap")) return g.mappedFile(f, i);
            const args = f.physicalArgs(i);
            // Darwin page size, configured and online CPUs, hostname limit.
            return args.len == 1 and switch (constant(f, intSource(f, args[0])) orelse return false) {
                29, 57, 58, 72 => true,
                else => false,
            };
        }
        return false;
    }

    fn descriptorCall(g: *Graph, f: *const ssa.Function, i: u32) !bool {
        if (!g.child or !g.schedules) return false;
        const role_ = try g.calleeRole(f.insts.get(i).aux);
        if (role_ == .release_fd) return onlyUse(f, i, null);
        if (g.darwin and role_ == .file_fd) {
            for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, j| {
                if (op != .call_indirect or !mem.eql(u8, try g.importName(f, callee), "mmap")) continue;
                if (try g.mappedFile(f, j) and intSource(f, f.physicalArgs(j)[4]) == i) return true;
            }
        }
        if (role_ == .take_fd) {
            const args = f.physicalArgs(i);
            return args.len == 1 and (constant(f, args[0]) orelse return false) <= 2;
        }
        return false;
    }

    fn function(g: *Graph, i: u32) !Node {
        const f = &g.m.functions.items[i];
        const owner = if (i < g.owners.len) g.owners[i] else Def.none;
        const is = try g.role(owner);
        var out: Node = .{
            .own = undefined,
            .edges = &.{},
            .looks = is == .location,
            .does = .{ .hooks = is == .hooks, .sets = is == .sets, .traces = is == .traces },
        };
        var boundary = false;
        out.outside = switch (is) {
            .clock => "it reads the clock",
            .environment => "it reads environment variables",
            .files => "it uses files",
            .random => "it uses random numbers",
            .thread => "it reads a native thread identifier",
            .process => "it depends on the host process",
            .file_time => "it reads a file time",
            .native_process, .inode, .other_metadata => world: {
                out.does.native_process = is == .native_process;
                out.does.inode = is == .inode;
                out.does.metadata = is == .other_metadata;
                boundary = true;
                break :world null;
            },
            .child_input, .child_stream => world: {
                out.does.streams = is == .child_stream;
                if (!g.child or !g.schedules) break :world "the harness does not supply this input";
                boundary = true;
                break :world null;
            },
            .file_fd, .take_fd, .release_fd, .descriptor => "it uses a raw file descriptor or custom open flags",
            .world_clock, .world_environment, .world_files, .world_random, .scheduled, .sets, .traces => world: {
                if (is == .scheduled and !g.schedules) break :world "it uses threads";
                boundary = true;
                break :world null;
            },
            .hidden => {
                var path: std.Io.Writer.Allocating = .init(g.a);
                defer path.deinit();
                show.path(&path.writer, g.q, owner) catch return error.OutOfMemory;
                var key: Blake3 = .init(.{});
                digest.add(&key, .{ is, path.written() });
                out.own = end(&key);
                return out;
            },
            .ordinary, .location, .instruction, .hooks, .settled, .sentinel, .compares => null,
        };
        if (f.machine) |machine| {
            out.own = keyOf(machine.code);
            out.outside = "it runs assembly or C";
            return out;
        }
        var edges: ArrayList(Edge) = .empty;
        var h: Blake3 = .init(.{});
        digest.add(&h, is);
        // The same function with every number of the module gone.
        var bare = f.*;
        bare.name = "";
        bare.insts = try f.insts.clone(g.a);
        defer bare.insts.deinit(g.a);
        const at = bare.insts.slice();
        for (at.items(.op), at.items(.lhs), at.items(.aux), 0..) |op, *lhs, *aux, index| {
            const place = lhs.*;
            const to: ?Edge = switch (op) {
                .call, .fn_ptr => to: {
                    defer aux.* = 0;
                    if (op == .call and try g.descriptorCall(f, @intCast(index))) {
                        const via = try g.calleeRole(aux.*);
                        if (via == .take_fd) out.does.streams = true;
                        digest.add(&h, via);
                        continue;
                    }
                    // The library calls its instructions by functions that the compiler makes.
                    if (is == .instruction and op == .call) {
                        if (g.m.functions.items[aux.*].machine) |machine| {
                            if (machine.refs.len == 0) {
                                digest.add(&h, machine.code);
                                continue;
                            }
                        }
                    }
                    break :to .{ .to = aux.*, .distance = 0 };
                },
                .str_ptr, .global_addr, .extern_addr, .thread_addr => to: {
                    defer lhs.* = 0;
                    if (op == .str_ptr) break :to g.span(false, place);
                    if (op == .extern_addr and try g.observedImport(f, @intCast(index))) {
                        digest.add(&h, g.m.extern_syms.items[place]);
                        continue;
                    }
                    if (op == .extern_addr) break :to g.import(place);
                    if (op == .global_addr) break :to g.span(true, place);
                    break :to if (place < g.threads.len)
                        .{ .to = @intCast(g.functions() + g.spans.len + place), .distance = 0 }
                    else
                        null;
                },
                .syscall => {
                    // The same instruction stands for vectors.
                    if (aux.* == ssa.SMULH or ssa.VectorOp.decode(aux.*) != null) continue;
                    out.outside = "it calls the system";
                    continue;
                },
                .vector,
                .v128,
                .vfma,
                .encoded,
                .load128,
                .store128,
                .const_u64,
                .param,
                .add,
                .sub,
                .mul,
                .udiv,
                .sdiv,
                .urem,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                .cmp_eq,
                .cmp_ne,
                .cmp_lt,
                .cmp_le,
                .cmp_ult,
                .cmp_ule,
                .select,
                .stack_alloc,
                .load8,
                .load32,
                .load64,
                .store8,
                .store32,
                .store64,
                .gep,
                .block,
                .jump,
                .branch,
                .phi,
                .ret,
                .memchr,
                .peek128,
                .sfi_load8,
                .sfi_store8,
                .sfi_load64,
                .sfi_store64,
                .copy,
                .nop,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
                .call_indirect,
                .fadd,
                .fsub,
                .fmul,
                .fdiv,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                .fneg,
                .fsqrt,
                .u64_to_f64,
                .i64_to_f64,
                .f64_to_u64,
                .f64_to_i64,
                .atomic_load,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                .atomic_fence,
                .load16,
                .store16,
                .float_resize,
                .reinterpret,
                .argument_area,
                .trap,
                .unwind,
                .caught,
                => continue,
            };
            // An address comparison alone does not share the sentinel's contents.
            if (to) |e| {
                if (op == .global_addr and
                    is == .compares and
                    try g.role(g.spans[e.to - g.functions()].def) == .sentinel)
                {
                    continue;
                }
            }
            if (to) |e| {
                try edges.append(g.a, e);
            } else {
                out.outside = try fmt.allocPrint(g.a, "`{s}` uses data that the compiler cannot place ({t} at {d})", .{
                    if (owner == Def.none or owner.isMade()) "made code" else g.q.text(g.q.name(owner)),
                    op,
                    place,
                });
            }
        }
        digest.add(&h, bare);
        out.own = end(&h);
        if (boundary) {
            out.implementation = edges.items;
            out.outside = null;
        } else out.edges = edges.items;
        return out;
    }

    /// Numbers what `root` reaches in the order in which it is found, which no edit elsewhere changes.
    /// Keep the shortest path to each distinct reason, in discovery order.
    fn walk(
        g: *Graph,
        root: u32,
        path: S,
        how: S,
        seen: []u32,
        round: u32,
        number: []u32,
        order: *ArrayList(u32),
    ) !struct { Key, ?S } {
        order.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, path); // Seed of the test world.
        digest.add(&h, how);
        try order.append(g.a, root);
        seen[root] = round;
        number[root] = 0;
        // By number, who led to it.
        var from: ArrayList(u32) = .empty;
        defer from.deinit(g.a);
        try from.append(g.a, root);
        var implementations: ArrayList(u32) = .empty;
        defer implementations.deinit(g.a);
        var reasons: std.StringArrayHashMapUnmanaged(S) = .empty;
        defer reasons.deinit(g.a);
        var looks = false;
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) {
            const at = order.items[i];
            if (g.kindOf(at) == .location) {
                h.update("location");
                continue;
            }
            const n = try g.node(at);
            const refusal = n.outside orelse if (g.child) n.does.refusal() else null;
            if (refusal) |why| {
                const entry = try reasons.getOrPut(g.a, why);
                if (!entry.found_existing) entry.value_ptr.* = try g.through(why, at, from.items, number);
            }
            if (n.implementation.len != 0) try implementations.append(g.a, at);
            looks = looks or n.looks;
            h.update(&n.own);
            for (n.edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(g.a, e.to);
                    try from.append(g.a, at);
                }
                digest.add(&h, .{ number[e.to], e.distance });
            }
        }
        if (reasons.count() != 0) return .{ @splat(0), try mem.join(g.a, "\n  ", reasons.values()) };
        // Finish the visible graph first. A helper reached both directly
        // and behind a boundary must still report its outside effects.
        const visible = order.items.len;
        defer order.items.len = visible;
        i = 0;
        while (i < implementations.items.len) : (i += 1) {
            const at = implementations.items[i];
            if (g.kindOf(at) == .location) continue;
            const n = try g.node(at);
            if (number[at] >= visible) h.update(&n.own);
            const edges = if (n.implementation.len != 0) n.implementation else n.edges;
            if (edges.len == 0) continue;
            digest.add(&h, .{ number[at], edges.len });
            for (edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    number[e.to] = @intCast(order.items.len);
                    try order.append(g.a, e.to);
                    try implementations.append(g.a, e.to);
                }
                digest.add(&h, .{ number[e.to], e.distance });
            }
        }
        if (looks) {
            for (order.items[0..visible]) |at| {
                if (g.kindOf(at) == .location) {
                    const n = try g.node(at);
                    h.update(&n.own);
                    // The name of the file.
                    for (n.edges) |e| h.update(&(try g.node(e.to)).own);
                }
            }
        }
        return .{ end(&h), null };
    }

    /// `why`, with the functions that lead from the test to it, the last of them first.
    fn through(g: *Graph, why: S, last: u32, from: []const u32, number: []const u32) !S {
        var out: std.Io.Writer.Allocating = .init(g.a);
        const w = &out.writer;
        w.writeAll(why) catch return error.OutOfMemory;
        var at = last;
        var n: usize = 0;
        while (number[at] != 0) : (at = from[number[at]]) {
            if (at >= g.owners.len or
                g.owners[at] == Def.none or
                g.owners[at].isMade() or
                g.q.text(g.q.name(g.owners[at])).len == 0)
            {
                continue;
            }
            if (n == 12) {
                w.writeAll(" < ..") catch return error.OutOfMemory;
                break;
            }
            w.writeAll(if (n == 0) ": " else " < ") catch return error.OutOfMemory;
            show.path(w, g.q, g.owners[at]) catch return error.OutOfMemory;
            n += 1;
        }
        return out.written();
    }

    /// Goes on where `walk` stopped, and only finds.
    fn rest(g: *Graph, seen: []u32, round: u32, order: *ArrayList(u32)) !void {
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) {
            for ((try g.node(order.items[i])).edges) |e| {
                if (seen[e.to] != round) {
                    seen[e.to] = round;
                    try order.append(g.a, e.to);
                }
            }
        }
    }

    fn kindOf(g: *const Graph, at: u32) Span.Kind {
        const n = g.functions();
        return if (at < n or at - n >= g.spans.len) .data else g.spans[at - n].kind;
    }
};

fn bareName(i: ssa.Import) S {
    return i.name[0 .. mem.findScalar(u8, i.name, '$') orelse i.name.len];
}

fn end(h: *Blake3) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn keyOf(text: S) Key {
    var h: Blake3 = .init(.{});
    h.update(text);
    return end(&h);
}

fn find(groups: []u32, i: u32) u32 {
    var at = i;
    while (groups[at] != at) {
        groups[at] = groups[groups[at]];
        at = groups[at];
    }
    return at;
}

fn join(groups: []u32, x: u32, y: u32) void {
    groups[find(groups, x)] = find(groups, y);
}

/// Gives the tests of a group what each has to know of the others.
fn together(a: A, work: A, tests: []Test, groups: []u32, through: []const S) !void {
    var all: std.array_hash_map.Auto(u32, ArrayList(u32)) = .empty;
    for (0..tests.len) |i| {
        const slot = try all.getOrPut(work, find(groups, @intCast(i)));
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(work, @intCast(i));
    }
    for (all.values(), 0..) |list, number| {
        if (list.items.len == 1) continue;
        const outside: ?u32 = for (list.items) |i| {
            if (tests[i].outside != null) break i;
        } else null;
        // The tests are in the order of their names.
        var h: Blake3 = .init(.{});
        for (list.items) |i| {
            digest.add(&h, tests[i].path);
            h.update(&tests[i].key);
        }
        const sum = end(&h);
        for (list.items) |i| {
            const t = &tests[i];
            t.group = @intCast(number);
            if (outside) |o| {
                if (t.outside == null) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it shares `{s}` with other tests, and one of them, {s}, runs every time",
                        .{ through[i], tests[o].path },
                    );
                }
                continue;
            }
            var own: Blake3 = .init(.{});
            own.update(&t.key);
            own.update(&sum);
            t.key = end(&own);
        }
    }
}

/// By test of `root`, which is built with a harness. `begins`: some code runs before `main`, and what it does is in no
/// test. `spans` and `threads` are those of `Pool.spans`. `runs`: by test, whether it is to run, or null for all. A
/// walk costs what the test reaches, so the others go without.
pub fn of(
    a: A,
    worker: *Worker,
    root: *const names.Crate,
    module: *const ssa.Module,
    owners: []const Def,
    spans: []const Span,
    threads: []const Span,
    begins: bool,
    runs: ?[]const bool,
) ![]const Test {
    var timer = @import("../../accel/platform.zig").Timer.start();
    std.debug.assert(root.tests.len == root.cases.len);
    if (runs) |r| std.debug.assert(r.len == root.tests.len);
    var arena = std.heap.ArenaAllocator.init(@import("../../fast/general.zig").general);
    defer arena.deinit();
    const work = arena.allocator();
    const placed = try work.dupe(Span, spans);
    mem.sortUnstable(Span, placed, {}, Span.less);
    const tables = try work.dupe(ssa.VtableEntry, module.vtable_entries.items);
    mem.sortUnstable(ssa.VtableEntry, tables, {}, struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
    }.less);
    const total = module.functions.items.len + placed.len + threads.len + module.extern_syms.items.len;
    const nodes = try work.alloc(?Node, total);
    @memset(nodes, null);
    var graph: Graph = .{
        .a = work,
        .q = worker,
        .m = module,
        .owners = owners,
        .spans = placed,
        .threads = threads,
        .tables = tables,
        .nodes = nodes,
    };
    if (root.options.os) |os| {
        graph.darwin = mem.eql(u8, os, "macos");
        graph.schedules = graph.darwin or mem.eql(u8, os, "linux");
    }
    var owner_index: std.AutoHashMapUnmanaged(Def, u32) = .empty;
    for (root.tests) |d| try owner_index.put(work, d, math.maxInt(u32));
    for (owners, 0..) |d, i| {
        if (owner_index.getPtr(d)) |to| {
            to.* = @intCast(i);
        }
    }
    const seen = try work.alloc(u32, total);
    @memset(seen, 0);
    const number = try work.alloc(u32, total);
    var order: ArrayList(u32) = .empty;
    if (root.harness == Def.none) {
        graph.child = true;
        // A fresh process has no shared state with the harness. Its main
        // still has to obey the same limits on unrecorded observations.
        const entry = try @import("../items/entry.zig").find(worker, root) orelse return error.MissingMain;
        const one = try a.alloc(Test, 1);
        one[0] = .{ .path = "main", .key = @splat(0), .outside = "unknown startup code" };
        if (!begins) {
            for (owners, 0..) |d, i| {
                if (d == entry) {
                    const key, const why = try graph.walk(@intCast(i), "main", "", seen, 1, number, &order);
                    if (why) |reason| {
                        one[0].outside = try a.dupe(u8, reason);
                        break;
                    }
                    one[0] = .{ .path = "main", .key = key, .fixed = true, .outside = null };
                    for (order.items) |node_index| {
                        if (graph.nodes[node_index]) |n| {
                            if (n.does.streams) {
                                one[0].streams = true;
                                break;
                            }
                        }
                    }
                    break;
                }
            }
        }
        return one;
    }
    const out = try a.alloc(Test, root.tests.len);
    // By test, another of its group, or itself.
    const groups = try work.alloc(u32, out.len);
    for (groups, 0..) |*to, i| to.* = @intCast(i);
    // By test, the name of something that it shares.
    const through = try work.alloc(S, out.len);
    @memset(through, "");
    // By span, a test that has it.
    var shared: std.AutoHashMapUnmanaged(u32, u32) = .empty;
    const does = try work.alloc(Does, out.len);
    @memset(does, .{});
    timer.lap("footprint index");
    for (out, root.tests, root.cases, 1..) |*to, d, case, round| {
        const f = owner_index.get(d).?;
        to.* = .{ .path = try a.dupe(u8, case.path), .key = @splat(0), .outside = null };
        if (runs) |r| {
            if (!r[round - 1]) {
                to.outside = not_read;
                to.unread = true;
                continue;
            }
        }
        if (f == math.maxInt(u32)) {
            to.outside = "the compiler has no code of it";
            continue;
        }
        const key, const why = try graph.walk(f, case.path, case.how, seen, @intCast(round), number, &order);
        to.key = key;
        if (case.ignored) {
            // --ignored runs it in the same world, but it cannot affect an ordinary run.
            to.fixed = why == null and !begins;
            to.outside = "it is ignored";
            continue;
        }
        if (why) |w| to.outside = try a.dupe(u8, w);
        for (order.items) |node_index| if (graph.nodes[node_index]) |n| does[round - 1].add(n.does);
        for (order.items) |node_index| {
            if (graph.kindOf(node_index) == .shared and
                try graph.role(graph.spans[node_index - graph.functions()].def) != .settled)
            {
                const first = try shared.getOrPut(work, node_index);
                if (first.found_existing) {
                    join(groups, first.value_ptr.*, @intCast(round - 1));
                    for ([_]u32{ first.value_ptr.*, @intCast(round - 1) }) |i| {
                        if (through[i].len == 0) {
                            const def = graph.spans[node_index - graph.functions()].def;
                            through[i] = if (def == Def.none) "memory" else graph.q.text(graph.q.name(def));
                        }
                    }
                } else first.value_ptr.* = @intCast(round - 1);
            }
        }
    }
    // The harness can also reach a test's shared memory through an allocator.
    // Only a settled static is exempt, regardless of its declaring crate.
    const last: u32 = @intCast(out.len + 1);
    order.clearRetainingCapacity();
    for (root.tests) |d| {
        if (owner_index.get(d).? != math.maxInt(u32)) {
            seen[owner_index.get(d).?] = last;
        }
    }
    for (owners, 0..) |d, i| {
        if (d == root.harness) {
            seen[i] = last;
            try order.append(work, @intCast(i));
        }
    }
    timer.lap("footprint walks");
    if (order.items.len == 0) return error.MissingMain;
    if (shared.count() != 0) try graph.rest(seen, last, &order);
    for (order.items) |node_index| {
        if (shared.get(node_index)) |i| {
            const def = graph.spans[node_index - graph.functions()].def;
            for (out, 0..) |*t, x| {
                if (find(groups, @intCast(x)) == find(groups, i) and t.outside == null) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it uses `{s}`, which the harness changes too",
                        .{if (def == Def.none) "memory" else graph.q.text(graph.q.name(def))},
                    );
                }
            }
        }
    }
    if (begins) {
        for (out) |*t| {
            if (t.outside == null) {
                t.outside = "some code of the program runs before `main`";
            }
        }
    }
    for (out, does) |*t, effect| {
        if (t.outside == null) t.fixed = true;
        for ([_]Does{
            .{ .metadata = effect.metadata },
            .{ .inode = effect.inode },
            .{ .native_process = effect.native_process },
        }) |part| {
            if (part.refusal()) |why| {
                t.outside = if (t.outside) |prior| try fmt.allocPrint(a, "{s}\n  {s}", .{ prior, why }) else why;
            }
        }
    }
    for (does, 0..) |x, i| {
        for (out, does) |*t, y| {
            if (t.outside == null) {
                if (x.hooks) t.outside = try fmt.allocPrint(a, "{s} says what a panic does", .{out[i].path});
                if (x.sets and !out[i].fixed and y.traces) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it asks for a backtrace, and {s} changes the environment",
                        .{out[i].path},
                    );
                }
            }
        }
    }
    try together(a, work, out, groups, through);
    timer.report("footprint groups");
    return out;
}
