//! What each test of a program can reach: the content of every function, constant and static, whatever its number or its
//! address, and whether any of it asks something that is not in the program. Two equal keys mean that a test does the
//! same again, as long as `outside` is null and the file answers in `passed.zig` still hold.
//!
//! It goes by what code could do, never by what a run did, so what nobody here knows counts as outside. Three things
//! are left out, because no test that passes can tell: the runtime's own part of a panic and of `print!` (`closed`, whose
//! arguments still count), what the unwinder does, and where a panic says that it is (`Kind.location`), as long as the
//! test does not read that itself. An address as a number is not seen: a test that depends on one is not repeatable.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const digest = @import("digest.zig");
const names = @import("../names/crate.zig");
const show = @import("../types/show.zig");
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Blake3 = std.crypto.hash.Blake3;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;

pub const Key = [16]u8;
/// `outside`: why it has to run every time. Tests of one `group` share memory that one of them can write to, so each may
/// depend on what the others did: all of them pass together, or nobody knows. The key has those of the others.
pub const Test = struct { path: S, key: Key, outside: ?S, fixed: bool = false, group: ?u32 = null };

pub const Span = @import("../code/constants.zig").Span;

/// Functions of the library that take no code of the program but by an argument, and do nothing that a passing test can see.
const closed = [_]S{
    "std::panicking::panic_with_hook",                "std::panicking::resume_unwind",                    "std::panicking::rust_panic",             "std::panicking::panicking",
    "std::panicking::panic_count::increase",          "std::panicking::panic_count::decrease",            "std::panicking::panic_count::get_count", "std::panicking::panic_count::count_is_zero",
    "std::panicking::panic_count::is_zero_slow_path", "std::panicking::panic_count::finished_panic_hook", "std::panicking::catch_unwind::cleanup",  "std::io::stdio::_print",
    "std::io::stdio::_eprint",                        "std::alloc::rust_oom",                             "std::alloc::default_alloc_error_hook",   "std::process::abort",
    "std::process::exit",
};

// Each is answered by sys::world when the whole test can run there.
const seams = [_]S{
    "std::sys::random::apple::fill_bytes",   "std::sys::random::linux::fill_bytes",
    "std::sys::random::hashmap_random_keys", "std::sys::random::linux::hashmap_random_keys",
    "std::sys::world::keys",                 "std::sys::thread::unix::sleep",
    "std::sys::thread::unix::sleep_until",   "std::sys::env::unix::getenv",
    "std::sys::env::unix::env",              "std::sys::paths::unix::getcwd",
    "std::sys::paths::unix::temp_dir",
};

/// Modules whose functions wait for another thread and change nothing else. None takes code of the program but as a `dyn`.
const quiet = [_]S{ "std::sys::sync::once::", "std::sys::sync::mutex::", "std::sys::sync::rwlock::" };

// Stop at the native boundary. spawn_unchecked still builds the trait object
// here in the graph, including the child's code and everything it reaches.
fn scheduled(module: S, name: S) bool {
    const eql = std.mem.eql;
    // Command arguments and conversions stay in the graph. At spawn the
    // world records the selected executable, or refuses the pass. Direct
    // system calls still reach `asked`.
    if (eql(u8, module, "std::sys::paths::unix")) return eql(u8, name, "current_exe");
    if (eql(u8, module, "std::process")) {
        for ([_]S{ "spawn", "output", "status", "wait", "wait_with_output", "write", "write_all", "write_vectored", "read_to_end" }) |s| if (eql(u8, name, s)) return true;
    }
    if (eql(u8, module, "std::sys::thread::unix")) {
        for ([_]S{ "new", "join", "drop", "yield_now", "available_parallelism" }) |s| if (eql(u8, name, s)) return true;
    }
    if (eql(u8, module, "std::thread::id")) return eql(u8, name, "new");
    if (eql(u8, module, "std::thread::current")) return eql(u8, name, "current") or eql(u8, name, "current_or_unnamed");
    if (eql(u8, module, "core::hint")) return eql(u8, name, "spin_loop");
    if (eql(u8, module, "std::sys::world")) return eql(u8, name, "current") or eql(u8, name, "enter");
    return eql(u8, module, "std::sys::world::schedule") or
        std.mem.startsWith(u8, module, "std::sys::pal::unix::sync::") or
        std.mem.startsWith(u8, module, "std::sys::sync::thread_parking::") or
        std.mem.startsWith(u8, module, "std::sys::sync::condvar::") or
        std.mem.startsWith(u8, module, "std::sys::thread_local::destructors::") or
        std.mem.startsWith(u8, module, "std::sys::thread_local::guard::");
}

/// C functions whose answer depends on their arguments and the memory behind them alone, on one version of the system.
const plain = std.StaticStringMap(void).initComptime(blk: {
    const words = "malloc calloc realloc reallocf free posix_memalign aligned_alloc memcpy memmove memset memcmp bcmp memchr memrchr strlen abort " ++
        "strerror_r __xpg_strerror_r __error __errno_location " ++
        "_tlv_atexit __cxa_thread_atexit_impl _Unwind_RaiseException _Unwind_Resume _Unwind_DeleteException " ++
        "acos asin atan atan2 cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax fmin fmod hypot ldexp log log10 log1p log2 pow rint round sin sinh sqrt tan tanh tgamma trunc " ++
        "acosf asinf atanf atan2f cbrtf ceilf copysignf cosf coshf erff erfcf expf exp2f expm1f fabsf fdimf floorf fmaf fmaxf fminf fmodf hypotf ldexpf logf log10f log1pf log2f powf rintf roundf sinf sinhf sqrtf tanf tanhf tgammaf truncf";
    var out: []const struct { S } = &.{};
    var it = std.mem.tokenizeScalar(u8, words, ' ');
    @setEvalBranchQuota(20_000);
    while (it.next()) |w| out = out ++ .{.{w}};
    break :blk out;
});

const Asked = struct { S, []const S };
const asked = [_]Asked{
    .{ "it reads the clock", &.{ "clock_gettime", "clock_gettime_nsec_np", "gettimeofday", "mach_absolute_time", "time" } },
    .{ "it uses random numbers", &.{ "CCRandomGenerateBytes", "getrandom", "getentropy", "arc4random_buf" } },
    .{ "it uses threads", &.{ "pthread_create", "pthread_join", "dispatch_semaphore_create", "dispatch_semaphore_wait", "dispatch_semaphore_signal", "__ulock_wait", "__ulock_wake_any", "__ulock_wake_all", "os_sync_wait_on_address", "os_sync_wake_by_address_any", "pthread_self" } },
    .{ "it reads environment variables", &.{ "getenv", "setenv", "unsetenv", "environ", "_NSGetEnviron" } },
    .{ "it changes the current directory", &.{ "chdir", "fchdir" } },
    .{ "it maps memory", &.{ "mmap", "mmap64" } },
    .{ "it uses files", &.{ "open", "open64", "openat", "stat", "stat64", "fstat", "fstat64", "lstat", "statx", "mkdir", "unlink", "unlinkat", "rename", "opendir", "readdir_r", "readdir64", "realpath", "getcwd", "read", "write", "writev", "close" } },
    .{ "it uses the network", &.{ "socket", "connect", "bind", "getaddrinfo" } },
    .{ "it starts programs", &.{ "fork", "posix_spawnp", "posix_spawn", "execvp" } },
    .{ "it asks who runs it", &.{ "getuid", "geteuid", "getpwuid_r", "gethostname" } },
    .{ "it asks where the program is", &.{"_NSGetExecutablePath"} },
};

const Edge = struct { to: u32, distance: u32 };
/// `own` has all that it says but for what the edges lead to.
const Node = struct { own: Key, edges: []const Edge, outside: ?S = null, looks: bool = false, does: Does = .{} };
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
    _: u2 = 0,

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
    /// By definition of the library.
    known: std.AutoHashMapUnmanaged(Def, Role) = .empty,
    alloc: ?u32 = null,
    std_: ?u32,
    core: ?u32,
    schedules: bool = false,
    child: bool = false,
    darwin: bool = false,

    const Role = enum { ordinary, closed, looks, instruction, hooks, traces, sets, file_time, inode, descriptor, file_fd, native_process, pre_exec, other_metadata, native_thread };

    // Only the operations recorded by sys::world. Keep walking e.g. directory
    // handles (openat), locks and new operations until we can replay them too.
    fn fileRole(module: S, name: S) Role {
        const eql = std.mem.eql;
        if (eql(u8, module, "std::sys::fs")) {
            for ([_]S{
                "read_dir",     "remove_file", "rename",    "rename_noreplace", "remove_dir",       "remove_dir_all",
                "read_link",    "symlink",     "hard_link", "metadata",         "symlink_metadata", "set_permissions",
                "canonicalize", "copy",        "exists",
            }) |s| if (eql(u8, name, s)) return .closed;
        } else if (eql(u8, module, "std::sys::fs::unix")) {
            if (eql(u8, name, "ino")) return .inode;
            for ([_]S{ "modified", "accessed", "created" }) |s| if (eql(u8, name, s)) return .file_time;
            // File::open records the file before a handle can escape.
            for ([_]S{
                "open",     "file_attr", "size",    "seek",        "tell",          "duplicate",        "mkdir", "next",     "drop",           "metadata",          "file_type",
                "read",     "read_buf",  "read_at", "read_buf_at", "read_vectored", "read_vectored_at", "write", "write_at", "write_vectored", "write_vectored_at", "flush",
                "truncate",
            }) |s| if (eql(u8, name, s)) return .closed;
            if (eql(u8, name, "as_raw_fd")) return .file_fd;
            if (eql(u8, name, "custom_flags")) return .descriptor;
        } else if (std.mem.startsWith(u8, module, "std::os::fd::")) {
            // File::from(OwnedFd) and raw conversions need not call C.
            if (eql(u8, module, "std::os::fd::owned") and eql(u8, name, "drop")) return .closed;
            return .descriptor;
        } else if (std.mem.startsWith(u8, module, "std::os::") and std.mem.endsWith(u8, module, "::fs")) {
            if (eql(u8, name, "ino") or eql(u8, name, "st_ino")) return .inode;
            if (std.mem.find(u8, name, "time") != null) return .file_time;
            if (eql(u8, name, "st_size") or eql(u8, name, "st_mode")) return .ordinary;
            if (std.mem.startsWith(u8, name, "st_") or eql(u8, name, "as_raw_stat")) return .other_metadata;
        }
        return .ordinary;
    }

    fn functions(g: *const Graph) u32 {
        return @intCast(g.m.functions.items.len);
    }
    fn role(g: *Graph, d: Def) !Role {
        if (d.isMade() or (d.crate != g.std_ and d.crate != g.core)) return .ordinary;
        const slot = try g.known.getOrPut(g.a, d);
        if (slot.found_existing) return slot.value_ptr.*;
        slot.value_ptr.* = role: {
            if (g.q.langOf(d) == .panic_impl) break :role .closed;
            var out: std.Io.Writer.Allocating = .init(g.a);
            defer out.deinit();
            show.path(&out.writer, g.q, d) catch return error.OutOfMemory;
            const text = out.written();
            // A child receives argv from the test. The harness itself gets
            // filter flags that may change between runs.
            if (g.child and std.mem.eql(u8, text, "std::sys::args::unix::args")) break :role .closed;
            for (seams) |c| if (std.mem.eql(u8, c, text)) break :role .closed;
            if (std.mem.eql(u8, text, "std::sys::env::unix::setenv") or std.mem.eql(u8, text, "std::sys::env::unix::unsetenv")) break :role .sets;
            for (closed) |c| if (std.mem.eql(u8, c, text)) break :role .closed;
            for ([_]S{ "set_hook", "take_hook", "update_hook" }) |c| if (std.mem.startsWith(u8, text, "std::panicking::") and std.mem.eql(u8, text["std::panicking::".len..], c)) break :role .hooks;
            // Also through an impl, whose own name is in the way.
            var at = d;
            while (g.q.parent(at)) |up| : (at = up) if (g.q.kind(up) == .module) {
                out.clearRetainingCapacity();
                show.path(&out.writer, g.q, up) catch return error.OutOfMemory;
                const own = g.q.text(g.q.name(d));
                // A complete read observes the input supplied at spawn. Short
                // reads can still expose how the kernel filled a pipe.
                if (g.child and g.schedules and std.mem.eql(u8, out.written(), "std::io::stdio") and
                    (std.mem.eql(u8, own, "read_to_end") or std.mem.eql(u8, own, "read_to_string"))) break :role .closed;
                if (g.schedules and scheduled(out.written(), own)) break :role .closed;
                if (g.child and g.schedules) {
                    const module = out.written();
                    const eql = std.mem.eql;
                    // IsTerminal is sealed. The parent rules out inherited streams.
                    if (eql(u8, module, "std::io::stdio") and eql(u8, own, "is_terminal")) break :role .closed;
                    if (eql(u8, module, "std::os::fd::owned")) {
                        if (eql(u8, own, "try_clone_to_owned") or eql(u8, own, "from")) break :role .closed;
                        if (eql(u8, own, "as_fd")) break :role .ordinary;
                    }
                }
                // Debug formatting exposes a descriptor number but does no I/O.
                if (g.schedules and std.mem.eql(u8, out.written(), "std::os::fd::owned") and std.mem.eql(u8, own, "fmt")) break :role .native_process;
                if ((std.mem.eql(u8, out.written(), "std::thread::thread") and std.mem.eql(u8, own, "os_id")) or
                    (std.mem.eql(u8, out.written(), "std::sys::thread::unix") and (std.mem.eql(u8, own, "id") or std.mem.eql(u8, own, "into_id")))) break :role .native_thread;
                // Native identifiers, partial pipe reads and races with
                // exit still need a scheduled world, but cannot be reused.
                if (g.schedules and std.mem.eql(u8, out.written(), "std::process")) {
                    for ([_]S{ "id", "try_wait", "kill", "read", "read_buf", "read_vectored" }) |s| if (std.mem.eql(u8, own, s)) break :role .native_process;
                }
                if (std.mem.eql(u8, out.written(), "std::os::unix::process") and std.mem.eql(u8, own, "pre_exec")) break :role .pre_exec;
                const file = fileRole(out.written(), own);
                if (file != .ordinary) break :role file;
                if (std.mem.eql(u8, out.written(), "std::sys::time::unix") and std.mem.eql(u8, own, "now")) break :role .closed;
                // What a test writes there is not what it finds out. The same module reads.
                if (std.mem.startsWith(u8, out.written(), "std::sys::stdio::") and (std.mem.startsWith(u8, own, "write") or std.mem.eql(u8, own, "flush"))) break :role .closed;
                // One instruction of the processor, but for those that give the time, random numbers or what the processor is.
                if (std.mem.startsWith(u8, out.written(), "core::core_arch::")) break :role for ([_]S{ "_rd", "__rd", "__rnd", "__cpuid", "_xgetbv" }) |x| {
                    if (std.mem.startsWith(u8, own, x)) break .ordinary;
                } else .instruction;
                if (std.mem.startsWith(u8, out.written(), "std::backtrace") and !std.mem.eql(u8, own, "force_capture")) break :role .traces;
                for (quiet) |w| if (std.mem.startsWith(u8, out.written(), w)) break :role .closed;
                if (!std.mem.eql(u8, out.written(), "core::panic::location")) break;
                break :role if (std.mem.eql(u8, own, "caller") or std.mem.eql(u8, own, "internal_constructor")) .ordinary else .looks;
            };
            break :role .ordinary;
        };
        return slot.value_ptr.*;
    }

    fn span(g: *const Graph, global: bool, at: u32) ?Edge {
        const n = std.sort.partitionPoint(Span, g.spans, Span{ .at = at, .len = std.math.maxInt(u32), .global = global, .kind = .shared }, struct {
            fn before(x: Span, s: Span) bool {
                return !Span.less({}, x, s);
            }
        }.before);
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
        out.does.sets = std.mem.eql(u8, bare, "setenv") or std.mem.eql(u8, bare, "unsetenv") or std.mem.eql(u8, bare, "putenv") or std.mem.eql(u8, bare, "clearenv");
        // `function` says when it is not.
        if (plain.has(bare) or std.mem.eql(u8, bare, "sysconf")) return out;
        for (asked) |row| for (row[1]) |x| if (std.mem.eql(u8, x, bare)) {
            out.outside = row[0];
            return out;
        };
        out.outside = try std.fmt.allocPrint(g.a, "it calls `{s}` of the system", .{bare});
        return out;
    }

    fn data(g: *Graph, s: Span) !Node {
        const all = if (s.global) g.m.globals.items else g.m.rodata.items;
        // The module leaves out the zeros at the end of a thread's block. `len` counts them.
        const bytes = if (s.kind == .thread) all[@min(s.at, all.len)..@min(s.at + s.len, all.len)] else all[s.at..][0..s.len];
        var edges: std.ArrayList(Edge) = .empty;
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
                    for (f.callArgsOf(i)) |arg| if (arg == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    };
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

    fn definition(g: *Graph, id: u32) ?Def {
        if (id >= g.owners.len) return null;
        const d = g.owners[id];
        return if (d == Def.none or d.isMade() or d.crate != g.std_) null else d;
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
        if (args.len != 6 or constant(f, intSource(f, args[2])) != 1 or constant(f, intSource(f, args[3])) != 2) return false;
        const source = intSource(f, args[4]);
        if (source != args[4]) {
            const shift = f.insts.get(args[4]).lhs;
            if (!onlyUse(f, source, shift) or !onlyUse(f, shift, args[4])) return false;
        }
        const fd = f.insts.get(source);
        if (fd.op != .call or !onlyUse(f, args[4], i)) return false;
        const d = g.definition(fd.aux) orelse return false;
        if (try g.role(d) != .descriptor or !std.mem.eql(u8, g.q.text(g.q.name(d)), "as_raw_fd")) return false;
        const borrow = &g.m.functions.items[fd.aux];
        for (borrow.insts.items(.op), borrow.insts.items(.aux)) |op, callee| {
            if (op != .call) continue;
            const inner = g.definition(callee) orelse continue;
            if (try g.role(inner) == .file_fd) return true;
        }
        return false;
    }

    fn observedImport(g: *Graph, f: *const ssa.Function, symbol: u32) !bool {
        if (!g.child or !g.darwin) return false;
        const name = try g.importName(f, symbol);
        const eql = std.mem.eql;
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

    fn descriptorCall(g: *Graph, f: *const ssa.Function, i: u32, owner: Def) !bool {
        const d = g.definition(f.insts.get(i).aux) orelse return false;
        if (try g.role(d) != .descriptor) return false;
        const name = g.q.text(g.q.name(d));
        if (!g.child or !g.schedules) return false;
        if (std.mem.eql(u8, name, "into_raw_fd")) return onlyUse(f, i, null);
        if (g.darwin and std.mem.eql(u8, name, "as_raw_fd")) {
            for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, j| {
                if (op != .call_indirect or !std.mem.eql(u8, try g.importName(f, callee), "mmap")) continue;
                if (try g.mappedFile(f, j) and intSource(f, f.physicalArgs(j)[4]) == i) return true;
            }
        }
        if (std.mem.eql(u8, name, "borrow_raw")) return owner != Def.none and !owner.isMade() and owner.crate == g.std_;
        if (std.mem.eql(u8, name, "from_raw_fd")) {
            const args = f.physicalArgs(i);
            return args.len == 1 and (constant(f, args[0]) orelse return false) <= 2;
        }
        return false;
    }

    fn function(g: *Graph, i: u32) !Node {
        const f = &g.m.functions.items[i];
        const owner = if (i < g.owners.len) g.owners[i] else Def.none;
        const is = if (owner == Def.none) .ordinary else try g.role(owner);
        if (is == .closed or is == .traces or is == .sets or is == .native_process or is == .inode or is == .other_metadata) return .{
            .own = keyOf(g.q.text(g.q.name(owner))),
            .edges = &.{},
            .does = .{ .sets = is == .sets, .traces = is == .traces, .native_process = is == .native_process, .inode = is == .inode, .metadata = is == .other_metadata },
        };
        var out: Node = .{ .own = undefined, .edges = &.{}, .looks = is == .looks, .does = .{ .hooks = is == .hooks } };
        out.outside = switch (is) {
            .file_time => "it reads a file time",
            .pre_exec => "it runs code between fork and exec",
            .descriptor, .file_fd => "it uses a raw file descriptor or custom open flags",
            .native_thread => "it reads a native thread identifier",
            .ordinary, .closed, .looks, .instruction, .hooks, .traces, .sets, .native_process, .inode, .other_metadata => null,
        };
        if (f.machine != null) {
            out.own = @splat(0);
            out.outside = "it runs assembly or C";
            return out;
        }
        var edges: std.ArrayList(Edge) = .empty;
        var h: Blake3 = .init(.{});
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
                    if (op == .call and try g.descriptorCall(f, @intCast(index), owner)) {
                        digest.add(&h, g.q.text(g.q.name(g.owners[aux.*])));
                        continue;
                    }
                    // The library calls its instructions by functions that the compiler makes.
                    if (is == .instruction and op == .call) if (g.m.functions.items[aux.*].machine) |machine| if (machine.refs.len == 0) {
                        digest.add(&h, machine.code);
                        continue;
                    };
                    break :to .{ .to = aux.*, .distance = 0 };
                },
                .str_ptr, .global_addr, .extern_addr, .thread_addr => to: {
                    defer lhs.* = 0;
                    break :to switch (op) {
                        .str_ptr => g.span(false, lhs.*),
                        .global_addr => g.span(true, lhs.*),
                        .extern_addr => ext: {
                            if (try g.observedImport(f, @intCast(index))) {
                                digest.add(&h, g.m.extern_syms.items[lhs.*]);
                                continue;
                            }
                            // `std` asks for the size of a page and the number of processors, which are in the salt of every key.
                            const own = owner != Def.none and !owner.isMade() and owner.crate == g.std_;
                            if (!own and std.mem.eql(u8, bareName(try ssa.Import.parse(g.m.extern_syms.items[lhs.*])), "sysconf")) out.outside = "it asks for the limits of the system";
                            break :ext g.import(lhs.*);
                        },
                        else => if (lhs.* < g.threads.len) .{ .to = @intCast(g.functions() + g.spans.len + lhs.*), .distance = 0 } else null,
                    };
                },
                .syscall => {
                    // The same instruction stands for vectors.
                    if (aux.* == ssa.SMULH or ssa.VectorOp.decode(aux.*) != null) continue;
                    out.outside = "it calls the system";
                    continue;
                },
                else => continue,
            };
            // Arc and Weak drop compare addresses in a debug assertion. Only
            // Default for an empty slice actually shares the reference count.
            if (to) |e| if (op == .global_addr and owner != Def.none and owner.crate == g.alloc and std.mem.eql(u8, g.q.text(g.q.name(owner)), "drop")) {
                const d = g.spans[e.to - g.functions()].def;
                if (d != Def.none and d.crate == g.alloc and std.mem.eql(u8, g.q.text(g.q.name(d)), "STATIC_INNER_SLICE")) continue;
            };
            if (to) |e| try edges.append(g.a, e) else out.outside = try std.fmt.allocPrint(g.a, "`{s}` uses data that the compiler cannot place ({t} at {d})", .{ if (owner == Def.none or owner.isMade()) "made code" else g.q.text(g.q.name(owner)), op, place });
        }
        digest.add(&h, bare);
        out.own = end(&h);
        out.edges = edges.items;
        return out;
    }

    /// Numbers what `root` reaches in the order in which it is found, which no edit elsewhere changes.
    /// `order` has them, up to the first that asks something outside.
    fn walk(g: *Graph, root: u32, path: S, how: S, seen: []u32, round: u32, number: []u32, order: *std.ArrayList(u32)) !struct { Key, ?S } {
        order.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        digest.add(&h, path); // Seed of the test world.
        digest.add(&h, how);
        try order.append(g.a, root);
        seen[root] = round;
        number[root] = 0;
        // By number, who led to it.
        var from: std.ArrayList(u32) = .empty;
        defer from.deinit(g.a);
        try from.append(g.a, root);
        var looks = false;
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) {
            const at = order.items[i];
            if (g.kindOf(at) == .location) {
                h.update("location");
                continue;
            }
            const n = try g.node(at);
            if (n.outside) |why| return .{ @splat(0), try g.through(why, at, from.items, number) };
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
        if (looks) for (order.items) |at| if (g.kindOf(at) == .location) {
            const n = try g.node(at);
            h.update(&n.own);
            // The name of the file.
            for (n.edges) |e| h.update(&(try g.node(e.to)).own);
        };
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
            if (at >= g.owners.len or g.owners[at] == Def.none or g.owners[at].isMade() or g.q.text(g.q.name(g.owners[at])).len == 0) continue;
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
    fn rest(g: *Graph, seen: []u32, round: u32, order: *std.ArrayList(u32)) !void {
        var i: usize = 0;
        while (i < order.items.len) : (i += 1) for ((try g.node(order.items[i])).edges) |e| if (seen[e.to] != round) {
            seen[e.to] = round;
            try order.append(g.a, e.to);
        };
    }
    /// The runtime installs the same error functions and caches RUST_MIN_STACK
    /// on the first spawn (the harness itself). RUST_* is in the salt.
    fn settled(g: *const Graph, at: u32) bool {
        const d = g.spans[at - g.functions()].def;
        if (d == Def.none) return false;
        const name = g.q.text(g.q.name(d));
        return (d.crate == g.core and std.mem.eql(u8, name, "OS_FUNCTIONS")) or
            (d.crate == g.std_ and std.mem.eql(u8, name, "MIN"));
    }
    fn kindOf(g: *const Graph, at: u32) Span.Kind {
        const n = g.functions();
        return if (at < n or at - n >= g.spans.len) .data else g.spans[at - n].kind;
    }
};

fn bareName(i: ssa.Import) S {
    return i.name[0 .. std.mem.findScalar(u8, i.name, '$') orelse i.name.len];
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
    var all: std.array_hash_map.Auto(u32, std.ArrayList(u32)) = .empty;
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
                if (t.outside == null) t.outside = try std.fmt.allocPrint(a, "it shares `{s}` with other tests, and one of them, {s}, runs every time", .{ through[i], tests[o].path });
                continue;
            }
            var own: Blake3 = .init(.{});
            own.update(&t.key);
            own.update(&sum);
            t.key = end(&own);
        }
    }
}

/// By test of `root`, which is built with a harness. `begins`: some code runs before `main`, and what it does is in no test. `spans` and `threads` are those of `Pool.spans`.
pub fn of(a: A, q: *Worker, root: *const names.Crate, m: *const ssa.Module, owners: []const Def, spans: []const Span, threads: []const Span, begins: bool) ![]const Test {
    std.debug.assert(root.tests.len == root.cases.len);
    var arena = std.heap.ArenaAllocator.init(@import("../../fast/general.zig").general);
    defer arena.deinit();
    const work = arena.allocator();
    const placed = try work.dupe(Span, spans);
    std.mem.sortUnstable(Span, placed, {}, Span.less);
    const tables = try work.dupe(ssa.VtableEntry, m.vtable_entries.items);
    std.mem.sortUnstable(ssa.VtableEntry, tables, {}, struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
    }.less);
    const total = m.functions.items.len + placed.len + threads.len + m.extern_syms.items.len;
    const nodes = try work.alloc(?Node, total);
    @memset(nodes, null);
    var g: Graph = .{ .a = work, .q = q, .m = m, .owners = owners, .spans = placed, .threads = threads, .tables = tables, .nodes = nodes, .std_ = null, .core = null };
    for (root.options.cfg.values) |v| if (std.mem.eql(u8, v.key, "target_os")) {
        g.darwin = std.mem.eql(u8, v.value, "macos");
        g.schedules = g.darwin or std.mem.eql(u8, v.value, "linux");
        break;
    };
    for (root.options.libraries) |l| {
        if (std.mem.eql(u8, l.options.name, "alloc")) g.alloc = @backingInt(l.options.id);
        if (std.mem.eql(u8, l.options.name, "std")) g.std_ = @backingInt(l.options.id);
        if (std.mem.eql(u8, l.options.name, "core")) g.core = @backingInt(l.options.id);
    }
    var by: std.AutoHashMapUnmanaged(Def, u32) = .empty;
    for (root.tests) |d| try by.put(work, d, std.math.maxInt(u32));
    for (owners, 0..) |d, i| if (by.getPtr(d)) |to| {
        to.* = @intCast(i);
    };
    const seen = try work.alloc(u32, total);
    @memset(seen, 0);
    const number = try work.alloc(u32, total);
    var order: std.ArrayList(u32) = .empty;
    if (root.harness == Def.none) {
        g.child = true;
        // A fresh process has no shared state with the harness. Its main
        // still has to obey the same limits on unrecorded observations.
        const entry = try @import("../items/entry.zig").find(q, root) orelse return error.MissingMain;
        const one = try a.alloc(Test, 1);
        one[0] = .{ .path = "main", .key = @splat(0), .outside = "unknown startup code" };
        if (!begins) for (owners, 0..) |d, i| if (d == entry) {
            const key, const why = try g.walk(@intCast(i), "main", "", seen, 1, number, &order);
            if (why) |reason| {
                one[0].outside = try a.dupe(u8, reason);
                break;
            }
            for (order.items) |at| {
                if (g.nodes[at]) |n| if (n.does.native_process or n.does.inode or n.does.metadata) break;
            } else {
                one[0] = .{ .path = "main", .key = key, .fixed = true, .outside = null };
            }
            break;
        };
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
    for (out, root.tests, root.cases, 1..) |*to, d, case, round| {
        const f = by.get(d).?;
        to.* = .{ .path = try a.dupe(u8, case.path), .key = @splat(0), .outside = null };
        if (f == std.math.maxInt(u32)) {
            to.outside = "the compiler has no code of it";
            continue;
        }
        const key, const why = try g.walk(f, case.path, case.how, seen, @intCast(round), number, &order);
        to.key = key;
        if (case.ignored) {
            // --ignored runs it in the same world, but it cannot affect an ordinary run.
            to.fixed = why == null and !begins;
            to.outside = "it is ignored";
            continue;
        }
        if (why) |w| to.outside = try a.dupe(u8, w);
        // One that asks something outside has to be followed to its end, for what it shares with others.
        if (why != null) try g.rest(seen, @intCast(round), &order);
        for (order.items) |at| if (g.nodes[at]) |n| does[round - 1].add(n.does);
        for (order.items) |at| if (g.kindOf(at) == .shared and !g.settled(at)) {
            const first = try shared.getOrPut(work, at);
            if (first.found_existing) {
                join(groups, first.value_ptr.*, @intCast(round - 1));
                for ([_]u32{ first.value_ptr.*, @intCast(round - 1) }) |i| if (through[i].len == 0) {
                    const def = g.spans[at - g.functions()].def;
                    through[i] = if (def == Def.none) "memory" else g.q.text(g.q.name(def));
                };
            } else first.value_ptr.* = @intCast(round - 1);
        };
    }
    // What the harness does by itself is in no test, as the calls of the program's own allocator are.
    // Only a named static outside the library can change the verdict below. Avoid walking
    // and hashing the entire harness when no test reaches one.
    var exposed: std.AutoHashMapUnmanaged(u32, u32) = .empty;
    var candidates = shared.iterator();
    while (candidates.next()) |entry| {
        const at = entry.key_ptr.*;
        const def = g.spans[at - g.functions()].def;
        if (def == Def.none) continue;
        for (root.options.libraries) |l| {
            if (@backingInt(l.options.id) == def.crate) break;
        } else try exposed.put(work, at, entry.value_ptr.*);
    }
    const last: u32 = @intCast(out.len + 1);
    order.clearRetainingCapacity();
    for (root.tests) |d| if (by.get(d).? != std.math.maxInt(u32)) {
        seen[by.get(d).?] = last;
    };
    for (owners, 0..) |d, i| if (d == root.harness) {
        seen[i] = last;
        try order.append(work, @intCast(i));
    };
    if (order.items.len == 0) return error.MissingMain;
    if (exposed.count() != 0) try g.rest(seen, last, &order);
    for (order.items) |at| if (exposed.get(at)) |i| {
        const def = g.spans[at - g.functions()].def;
        for (out, 0..) |*t, x| if (find(groups, @intCast(x)) == find(groups, i) and t.outside == null) {
            t.outside = try std.fmt.allocPrint(a, "it uses `{s}`, which the harness changes too", .{g.q.text(g.q.name(def))});
        };
    };
    if (begins) for (out) |*t| if (t.outside == null) {
        t.outside = "some code of the program runs before `main`";
    };
    for (out, does) |*t, effect| if (t.outside == null) {
        t.fixed = true;
        // Metadata does not interfere with scheduling. Even an inode read
        // on an error path must not deprive started programs of their world.
        if (effect.metadata) t.outside = "it reads platform-specific file metadata";
        if (effect.inode) t.outside = "it reads an inode number";
        if (effect.native_process) t.outside = "it can observe a native identifier or the timing of a child";
    };
    for (does, 0..) |x, i| for (out, does) |*t, y| if (t.outside == null) {
        if (x.hooks) t.outside = try std.fmt.allocPrint(a, "{s} says what a panic does", .{out[i].path});
        if (x.sets and !out[i].fixed and y.traces) t.outside = try std.fmt.allocPrint(a, "it asks for a backtrace, and {s} changes the environment", .{out[i].path});
    };
    try together(a, work, out, groups, through);
    return out;
}
