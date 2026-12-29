//! Runs one build script, macro program or C compiler, confined and within limits. The arguments and the status are
//! those of worker.c, which does this on macOS. It is alone in its process and calls the system without a libc.
const std = @import("std");
const builtin = @import("builtin");
const elf = std.elf;
const linux = std.os.linux;
const rules = @import("linux_rules.zig");
const answers = @import("linux_answers.zig");
const Tree = linux_tree.Tree;
const read = linux_tree.read;
const A = std.mem.Allocator;
const S = []const u8;
const linux_tree = @import("linux_tree.zig");
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const fs = std.fs;
const testing = std.testing;
const math = std.math;
const Z = [:0]const u8;
const Fd = linux.fd_t;

/// As in worker.c.
pub const Status = enum(u8) {
    done = 0,
    arguments = 64,
    preparation = 65,
    directory = 66,
    confinement = 67,
    variable = 68,
    image = 69,
    entry = 70,
    supervisor = 71,
    failed = 72,
    clock = 73,
    memory = 74,
    busy = 75,
    processes = 76,
    tool_killed = 77,
    processor = 78,
    file_size = 79,
};

pub const Limits = struct {
    cpu: u64,
    file: u64,
    wall: u64,
    all: u64,
    memory: u64,
    processes: u64 = linux_tree.most,
    /// Bytes that the machine has ready before the run starts, beyond what it keeps for other programs.
    ready_bytes: u64,
};

/// Only a script with tools reads these: libsodium aborts without them.
pub const random = [_]rules.Grant{
    .{ .path = "/dev/urandom", .rights = .{ .read_file = true } },
    .{ .path = "/dev/random", .rights = .{ .read_file = true } },
};

/// What to run, once everything about it is known.
pub const Job = struct {
    limits: Limits,
    grants: []const rules.Grant,
    known: []const S,
    cwd: Z,
    /// Whether it may start others.
    forks: bool,
    /// Bytes that each process of the run has from the one that it is a copy of, where that is large, as a test program
    /// is. They do not count. The worker itself is small.
    copied: u64 = 0,
    /// The pinned C compiler rather than a guest that called for it.
    tool: bool = false,
    /// Optional file inside the tool cache opened read-only as standard input.
    stdin: ?Z = null,
    /// Where requests to the driver lie, which works for the guest meanwhile.
    ask: ?Z = null,
    start: union(enum) {
        program: struct { image: Z, args: [:null]const ?[*:0]const u8, env: [:null]const ?[*:0]const u8 },
        /// For tests. It has the files that the test has.
        call: struct { context: *const anyopaque, run: *const fn (*const anyopaque) noreturn },
    },
};

pub fn main(init: std.process.Init.Minimal) u8 {
    var arena = heap.ArenaAllocator.init(heap.page_allocator);
    const a = arena.allocator();
    const args = init.args.toSlice(a) catch return @backingInt(Status.preparation);
    const job = parse(a, args) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(switch (err) {
            error.HostArguments => Status.arguments,
            error.HostVariable => .variable,
            error.HostLibrary => .entry,
            error.HostLibraryLimit, error.GapLandlock => .confinement,
            error.OutOfMemory => .preparation,
        });
    };
    return @backingInt(run(a, job) catch |err| {
        std.debug.print("{t}\n", .{err});
        return @backingInt(@as(Status, switch (err) {
            error.HostConfinement, error.NoListener => .confinement,
            error.HostBusy => .busy,
            else => .supervisor,
        }));
    });
}

const loader = if (builtin.cpu.arch == .x86_64) "/lib64/ld-linux-x86-64.so.2" else "/lib/ld-linux-aarch64.so.1";
/// Those that our programs name, and what they need. Everything else beside them stays closed, because the loader would
/// also run a file that the guest may only read.
const libraries = [_]S{ "libc.so.6", "libm.so.6", "libgcc_s.so.1", "libpthread.so.0", "libdl.so.2", "librt.so.1" };
const max_phdr_count: usize = 128;
const max_dynamic_bytes: usize = 64 * 1024;
const max_library_count: usize = 64;
const max_lookup_count: usize = 256;
const max_name_bytes: usize = 255;

comptime {
    assert(max_phdr_count > 0);
    assert(max_dynamic_bytes >= 16);
    assert(max_dynamic_bytes % 16 == 0);
    assert(max_library_count > 0);
    assert(max_library_count <= max_lookup_count);
    assert(max_name_bytes == 255);
}

const host_machine: u16 = switch (builtin.cpu.arch) {
    .x86_64 => @backingInt(elf.EM.X86_64),
    .aarch64 => @backingInt(elf.EM.AARCH64),
    else => @compileError("no programs are built here"),
};

pub fn parse(a: A, args: []const Z) !Job {
    if (args.len < 5) return error.HostArguments;
    if (!rules.supported()) return error.GapLandlock;
    var numbers: [7]u64 = undefined;
    var it = mem.splitScalar(u8, args[1], ',');
    for (&numbers) |*n| {
        n.* = fmt.parseInt(u64, it.next() orelse return error.HostArguments, 10) catch return error.HostArguments;
    }
    if (it.next() != null) return error.HostArguments;
    if (numbers[5] == 0 or numbers[5] > linux_tree.max) return error.HostArguments;
    // More would end a run for the machine that is still within its own limit.
    if (numbers[6] > numbers[4]) return error.HostArguments;
    const image, const source, const out = args[2..5].*;
    var grants: ArrayList(rules.Grant) = .empty;
    var env: ArrayList(?[*:0]const u8) = .empty;
    var rest = args[5..];
    var job: Job = .{
        .limits = .{
            .cpu = numbers[0],
            .file = numbers[1],
            .wall = numbers[2],
            .all = numbers[3],
            .memory = numbers[4],
            .processes = numbers[5],
            .ready_bytes = numbers[6],
        },
        .grants = undefined,
        .known = undefined,
        .cwd = source,
        .forks = false,
        .start = undefined,
    };
    var known: ArrayList(S) = .empty;
    try known.appendSlice(a, &.{ source, out });
    var own = rules.Rights.own;
    const runs: rules.Rights = .{ .read_file = true, .read_dir = true, .execute = true };
    try grants.appendSlice(
        a,
        &.{
            .{ .path = image, .rights = runs, .required = true },
            .{ .path = source, .rights = .read, .required = true },
        },
    );
    var tools: ?Z = null;
    var shims: ?Z = null;
    var library: ?Z = null;
    var home: ?Z = null;
    if (rest.len > 2 and is(rest[0], "+tool")) {
        job.tool = true;
        job.forks = true;
        const store = rest[1];
        job.cwd = rest[2];
        try known.appendSlice(a, &.{ store, image });
        try grants.append(a, .{ .path = store, .rights = own, .required = true });
        rest = rest[3..];
        if (rest.len > 0 and is(rest[0], "+stdin")) {
            if (rest.len < 2 or !insideStore(store, rest[1])) return error.HostArguments;
            job.stdin = rest[1];
            rest = rest[2..];
        }
        if (rest.len > 0 and rest[0].len > 0 and rest[0][0] == '+') return error.HostArguments;
    } else if (rest.len > 0 and is(rest[0], "+exec")) {
        rest = rest[1..];
        if (rest.len > 1 and is(rest[0], "+library")) {
            library = rest[1];
            try grants.append(a, .{ .path = rest[1], .rights = .{ .read_file = true }, .required = true });
            rest = rest[2..];
            if (rest.len > 0 and is(rest[0], "+tools")) return error.HostArguments;
        }
        if (rest.len > 2 and is(rest[0], "+tools")) {
            job.forks = true;
            // What the guest compiled there.
            own.execute = true;
            shims, tools = .{ rest[1], rest[2] };
            job.ask = try fmt.allocPrintSentinel(a, "{s}/ask", .{rest[2]}, 0);
            try grants.appendSlice(a, &.{
                .{ .path = rest[1], .rights = runs, .required = true },
                .{ .path = rest[2], .rights = .read, .required = true },
                .{
                    .path = job.ask.?,
                    .rights = .{
                        .read_file = true,
                        .read_dir = true,
                        .write_file = true,
                        .make_reg = true,
                        .remove_file = true,
                        .truncate = true,
                    },
                    .required = true,
                },
            });
            rest = rest[3..];
            // Immutable build-dependency directories whose programs a script with tools may start.
            while (rest.len != 0 and is(rest[0], "+exec-read")) {
                if (rest.len < 2 or rest[1].len < 2 or rest[1][0] != '/') return error.HostArguments;
                try grants.append(a, .{ .path = rest[1], .rights = runs, .required = true });
                try known.append(a, rest[1]);
                rest = rest[2..];
            }
        }
        // Per-run writable home/cache scratch directory, kept non-executable and separate from OUT_DIR.
        if (rest.len != 0 and is(rest[0], "+home")) {
            if (rest.len < 2 or !validHome(rest[1])) return error.HostArguments;
            for (known.items) |path| if (overlaps(rest[1], path)) return error.HostArguments;
            if (overlaps(rest[1], image)) return error.HostArguments;
            if (library) |lib| if (overlaps(rest[1], lib)) return error.HostArguments;
            if (shims) |path| if (overlaps(rest[1], path)) return error.HostArguments;
            if (tools) |path| if (overlaps(rest[1], path)) return error.HostArguments;
            home = rest[1];
            try grants.append(a, .{ .path = rest[1], .rights = rules.Rights.own, .required = true });
            try known.append(a, rest[1]);
            rest = rest[2..];
        }
    } else return error.HostLibrary;
    if (rest.len != 0 and (is(rest[0], "+exec") or is(rest[0], "+tools") or is(rest[0], "+library") or
        is(rest[0], "+exec-read") or is(rest[0], "+home")))
    {
        return error.HostArguments;
    }
    try grants.append(a, .{ .path = out, .rights = own, .required = true });
    // A script knows by name what it may read, as a `build-reads` path or the directory of a dependency, so the
    // directories above it are there for it: `realpath` asks of each whether it is a link.
    while (rest.len != 0 and rest[0].len != 0 and rest[0][0] == '/') : (rest = rest[1..]) {
        if (home) |dir| if (overlaps(dir, rest[0])) return error.HostArguments;
        try grants.append(a, .{ .path = rest[0], .rights = .read, .required = true });
        try known.append(a, rest[0]);
    }
    if (rest.len != 0 and (is(rest[0], "+exec-read") or is(rest[0], "+home"))) return error.HostArguments;
    try grants.append(a, .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } });
    if (job.forks) try grants.appendSlice(a, &random);
    // It is not there on a system whose programs are all static.
    if (try real(a, loader)) |path| {
        try grants.append(a, .{ .path = path, .rights = .{ .read_file = true, .execute = true } });
        try grants.append(a, .{ .path = "/etc/ld.so.cache", .rights = .{ .read_file = true } });
        const beside = fs.path.dirname(path).?;
        const places = [_]S{
            beside,
            "/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
            "/usr/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
            "/lib64",
            "/usr/lib64",
            "/lib",
            "/usr/lib",
        };
        var roots_buf: [2]Z = undefined;
        var roots_len: usize = 0;
        if (!job.tool) {
            roots_buf[0] = image;
            roots_len = 1;
            if (library) |lib| {
                roots_buf[1] = lib;
                roots_len = 2;
            }
        }
        try grantLibraries(a, &grants, path, &places, roots_buf[0..roots_len]);
    }
    while (rest.len != 0 and !(job.tool and is(rest[0], "--"))) : (rest = rest[1..]) try set(a, &env, rest[0]);
    if (!job.tool) {
        for ([_]S{ "CARGO_MANIFEST_DIR", "OUT_DIR" }, [_]Z{ source, out }) |name, value| {
            try set(a, &env, try fmt.allocPrintSentinel(a, "{s}={s}", .{ name, value }, 0));
        }
        if (home) |dir| {
            try set(a, &env, try fmt.allocPrintSentinel(a, "HOME={s}", .{dir}, 0));
            try set(a, &env, try fmt.allocPrintSentinel(a, "XDG_CACHE_HOME={s}/cache", .{dir}, 0));
        }
    }
    // After the variables of the script, of which none may be the loader's.
    if (shims) |path| {
        try env.append(a, (try fmt.allocPrintSentinel(a, "LD_PRELOAD={s}/libblaze-host-parents.so", .{path}, 0)).ptr);
    }
    if (tools) |path| try set(a, &env, try fmt.allocPrintSentinel(a, "BLAZE_TOOLS={s}", .{path}, 0));
    if (job.tool and rest.len == 0) return error.HostArguments;
    const words = try a.allocSentinel(?[*:0]const u8, @max(1, rest.len), null);
    if (job.tool) {
        for (words, rest) |*to, word| {
            to.* = word.ptr;
        }
    }
    words[0] = image.ptr;
    job.grants = grants.items;
    job.known = known.items;
    job.start = .{ .program = .{ .image = image, .args = words, .env = try env.toOwnedSliceSentinel(a, null) } };
    return job;
}

fn is(word: S, option: S) bool {
    return mem.eql(u8, word, option);
}

fn validHome(path: S) bool {
    if (path.len < 2 or path[0] != '/' or path[path.len - 1] == '/') return false;
    var parts = mem.splitScalar(u8, path[1..], '/');
    while (parts.next()) |part| {
        if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return false;
    }
    return true;
}

fn overlaps(x: S, y: S) bool {
    return mem.eql(u8, x, y) or
        (mem.startsWith(u8, x, y) and x[y.len] == '/') or
        (mem.startsWith(u8, y, x) and y[x.len] == '/');
}

fn insideStore(store: S, path: S) bool {
    if (store.len == 0 or !mem.startsWith(u8, path, store) or path.len <= store.len or path[store.len] != '/') {
        return false;
    }
    // Reject path traversal components so `+stdin` stays strictly inside the tool cache.
    var parts = mem.splitScalar(u8, path[store.len + 1 ..], '/');
    while (parts.next()) |part| {
        if (part.len == 0 or mem.eql(u8, part, ".") or mem.eql(u8, part, "..")) return false;
    }
    return true;
}

/// The last value of a name counts.
fn set(a: A, env: *ArrayList(?[*:0]const u8), pair: Z) !void {
    const end = mem.findScalar(u8, pair, '=') orelse return error.HostVariable;
    const name = pair[0 .. end + 1];
    // The loader reads these.
    if (mem.startsWith(u8, name, "LD_") or is(name, "GLIBC_TUNABLES=")) return error.HostVariable;
    for (env.items) |*old| {
        if (mem.startsWith(u8, mem.span(old.*.?), name)) {
            old.* = pair.ptr;
            return;
        }
    }
    try env.append(a, pair.ptr);
}

/// Null when there is no such file.
fn real(a: A, path: Z) error{OutOfMemory}!?Z {
    const opened = linux.open(path, .{ .PATH = true, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return null;
    defer _ = linux.close(@intCast(opened));
    return fdPath(a, @intCast(opened));
}

fn fdPath(a: A, fd: Fd) error{OutOfMemory}!?Z {
    assert(fd >= 0);
    var link: [32]u8 = undefined;
    var buffer: [4096]u8 = undefined;
    const n = linux.readlink(
        fmt.bufPrintSentinel(&link, "/proc/self/fd/{d}", .{fd}, 0) catch unreachable,
        &buffer,
        buffer.len,
    );
    if (linux.errno(n) != .SUCCESS or n == buffer.len) return null;
    return try a.dupeSentinel(u8, buffer[0..n], 0);
}

/// Accepts only plain shared-library filenames (no path separators or traversal) so an ELF binary cannot name
/// arbitrary files, directories or helper executables inside system library search paths.
fn isLibraryName(name: S) bool {
    if (name.len <= 3 or name.len > max_name_bytes) return false;
    if (name[0] == '.' or mem.findAny(u8, name, "/\x00") != null) return false;
    if (mem.endsWith(u8, name, ".so")) return true;
    const tag = mem.find(u8, name, ".so.") orelse return false;
    return tag > 0 and tag + 4 < name.len;
}

fn readInt(comptime T: type, bytes: S, at: usize) T {
    assert(at + @sizeOf(T) <= bytes.len);
    return mem.readInt(T, bytes[at..][0..@sizeOf(T)], .little);
}

fn isRegularFile(fd: Fd) bool {
    assert(fd >= 0);
    var words: answers.Stat align(8) = undefined;
    const got = linux.syscall4(.newfstatat, @intCast(fd), @intFromPtr(""), @intFromPtr(&words), linux.AT.EMPTY_PATH);
    return linux.errno(got) == .SUCCESS and
        mem.readInt(u32, words[answers.mode_at..][0..4], .native) & 0o170000 == 0o100000;
}

/// Reads up to `buf.len` bytes from `fd` at `offset`, returning the byte count read before EOF or error.
fn preadAll(fd: Fd, buf: []u8, offset: u64) usize {
    assert(fd >= 0);
    var read_bytes: usize = 0;
    var intr_count: usize = 0;
    // Ends because every successful non-EOF iteration advances `read_bytes`, and `EINTR` retries are capped.
    while (read_bytes < buf.len) {
        const at_u64 = math.add(u64, offset, read_bytes) catch break;
        const at = math.cast(linux.off_t, at_u64) orelse break;
        const n = linux.pread(fd, buf[read_bytes..].ptr, buf.len - read_bytes, at);
        const err = linux.errno(n);
        if (err == .INTR) {
            intr_count += 1;
            if (intr_count >= 16) break;
            continue;
        }
        if (err != .SUCCESS or n == 0) break;
        read_bytes += n;
    }
    assert(read_bytes <= buf.len);
    return read_bytes;
}

const MappedRange = struct { file_off: u64, remaining: u64 };
const LibraryError = error{ OutOfMemory, HostLibraryLimit };

fn mapVaddrToFile(phdrs: S, phnum: usize, vaddr: u64) ?MappedRange {
    assert(phdrs.len == phnum * 56);
    assert(phnum <= max_phdr_count);
    for (0..phnum) |i| {
        const p = i * 56;
        if (readInt(u32, phdrs, p) != @backingInt(elf.PT.LOAD)) continue;
        const seg_vaddr = readInt(u64, phdrs, p + 16);
        const seg_filesz = readInt(u64, phdrs, p + 32);
        const seg_memsz = readInt(u64, phdrs, p + 40);
        if (seg_filesz > seg_memsz or vaddr < seg_vaddr) continue;
        const delta = vaddr - seg_vaddr;
        if (delta >= seg_filesz) continue;
        const seg_off = readInt(u64, phdrs, p + 8);
        const file_off = math.add(u64, seg_off, delta) catch return null;
        return .{ .file_off = file_off, .remaining = seg_filesz - delta };
    }
    return null;
}

/// Parses ELF64 `PT_DYNAMIC` `DT_NEEDED` names from an open regular file descriptor.
/// Returns `true` when `fd` is a valid little-endian host-architecture ELF64 shared object (or executable when
/// `allow_exec` is true), appending validated library names to `out`.
fn readNeededFromFd(a: A, fd: Fd, allow_exec: bool, out: *ArrayList(S)) LibraryError!bool {
    assert(fd >= 0);
    var head: [64]u8 = undefined;
    if (preadAll(fd, &head, 0) != head.len) return false;
    // ELFCLASS64 (2), ELFDATA2LSB (1), EV_CURRENT (1).
    if (!mem.eql(u8, head[0..4], "\x7fELF") or head[4] != 2 or head[5] != 1 or head[6] != 1) return false;
    const kind = readInt(u16, &head, 16);
    const valid_kind = kind == @backingInt(elf.ET.DYN) or (allow_exec and kind == @backingInt(elf.ET.EXEC));
    if (!valid_kind or readInt(u16, &head, 18) != host_machine or readInt(u32, &head, 20) != 1) return false;
    if (readInt(u16, &head, 52) != 64 or readInt(u16, &head, 54) != 56) return false;
    const phnum: usize = readInt(u16, &head, 56);
    if (phnum == 0 or phnum > max_phdr_count) return false;
    var phdrs_buf: [max_phdr_count * 56]u8 = undefined;
    const phdrs = phdrs_buf[0 .. phnum * 56];
    if (preadAll(fd, phdrs, readInt(u64, &head, 32)) != phdrs.len) return false;
    var dyn_off: u64 = 0;
    var dyn_size: u64 = 0;
    var has_dyn = false;
    for (0..phnum) |i| {
        const p = i * 56;
        const kind_ph = readInt(u32, phdrs, p);
        const filesz = readInt(u64, phdrs, p + 32);
        const memsz = readInt(u64, phdrs, p + 40);
        if (kind_ph == @backingInt(elf.PT.LOAD)) {
            if (filesz > memsz) return false;
        } else if (kind_ph == @backingInt(elf.PT.DYNAMIC)) {
            if (filesz > memsz) return false;
            if (!has_dyn) {
                dyn_off = readInt(u64, phdrs, p + 8);
                dyn_size = filesz;
                has_dyn = true;
            }
        }
    }
    // Static executable roots have no PT_DYNAMIC; shared objects must carry a valid dynamic table.
    if (!has_dyn) return allow_exec;
    if (dyn_size < 16 or dyn_size % 16 != 0) return false;
    if (dyn_size > max_dynamic_bytes) return error.HostLibraryLimit;
    const read_len: usize = @intCast(dyn_size);
    assert(read_len <= max_dynamic_bytes);
    const dyn = try a.alloc(u8, read_len);
    defer a.free(dyn);
    if (preadAll(fd, dyn, dyn_off) != dyn.len) return false;
    return extractNeededNames(a, fd, phdrs, phnum, dyn, out);
}

fn extractNeededNames(
    a: A,
    fd: Fd,
    phdrs: S,
    phnum: usize,
    dyn: S,
    out: *ArrayList(S),
) LibraryError!bool {
    assert(fd >= 0);
    assert(dyn.len >= 16);
    assert(dyn.len % 16 == 0);
    var strtab_vaddr: ?u64 = null;
    var strsz: ?u64 = null;
    var saw_null = false;
    var needed_offsets: [max_lookup_count]u64 = undefined;
    var needed_count: usize = 0;
    var at: usize = 0;
    while (at + 16 <= dyn.len) : (at += 16) {
        const tag = readInt(u64, dyn, at);
        const val = readInt(u64, dyn, at + 8);
        if (tag == elf.DT_NULL) {
            saw_null = true;
            break;
        }
        if (tag == elf.DT_STRTAB) {
            strtab_vaddr = val;
        } else if (tag == elf.DT_STRSZ) {
            strsz = val;
        } else if (tag == elf.DT_NEEDED) {
            if (needed_count >= needed_offsets.len) return error.HostLibraryLimit;
            needed_offsets[needed_count] = val;
            needed_count += 1;
        }
    }
    if (!saw_null) return false;
    const mapped = mapVaddrToFile(phdrs, phnum, strtab_vaddr orelse return false) orelse return false;
    const table_len = strsz orelse return false;
    if (table_len > mapped.remaining) return false;
    if (needed_count == 0) return true;
    for (needed_offsets[0..needed_count]) |name_off| {
        if (name_off >= table_len) continue;
        const file_off = math.add(u64, mapped.file_off, name_off) catch continue;
        const avail: usize = @intCast(@min(@as(u64, max_name_bytes + 1), table_len - name_off));
        var text: [max_name_bytes + 1]u8 = undefined;
        const n = preadAll(fd, text[0..avail], file_off);
        const nul = mem.findScalar(u8, text[0..n], 0) orelse continue;
        const name = text[0..nul];
        if (!isLibraryName(name)) continue;
        try out.append(a, try a.dupe(u8, name));
    }
    return true;
}

const SeenSet = std.StringHashMapUnmanaged(void);

fn grantLibraries(
    a: A,
    grants: *ArrayList(rules.Grant),
    loader_path: Z,
    places: []const S,
    roots: []const Z,
) LibraryError!void {
    assert(loader_path.len > 0);
    assert(places.len > 0);
    var granted_paths: SeenSet = .empty;
    defer granted_paths.deinit(a);
    var scanned_paths: SeenSet = .empty;
    defer scanned_paths.deinit(a);
    try granted_paths.put(a, loader_path, {});
    try scanned_paths.put(a, loader_path, {});
    for (libraries) |name| {
        for (places) |place| {
            const candidate = try fs.path.joinZ(a, &.{ place, name });
            defer a.free(candidate);
            const file = try real(a, candidate) orelse continue;
            const gop = try granted_paths.getOrPut(a, file);
            if (!gop.found_existing) {
                try grants.append(a, .{ .path = file, .rights = .{ .read_file = true } });
            }
        }
    }
    if (roots.len != 0) try collectNeededLibraries(a, grants, &granted_paths, &scanned_paths, places, roots);
}

fn collectNeededLibraries(
    a: A,
    grants: *ArrayList(rules.Grant),
    granted_paths: *SeenSet,
    scanned_paths: *SeenSet,
    places: []const S,
    roots: []const Z,
) LibraryError!void {
    assert(places.len > 0);
    assert(roots.len > 0);
    var seen_names: SeenSet = .empty;
    defer seen_names.deinit(a);
    var queue: ArrayList(S) = .empty;
    defer queue.deinit(a);
    for (roots) |root| {
        try enqueueNeededFromPath(a, root, &queue, &seen_names);
    }
    var discovered: usize = 0;
    var head: usize = 0;
    // Ends because `head` advances by 1 each iteration and `queue.items.len <= max_lookup_count`.
    while (head < queue.items.len) : (head += 1) {
        assert(queue.items.len <= max_lookup_count);
        assert(discovered <= max_library_count);
        const name = queue.items[head];
        assert(isLibraryName(name));
        for (places) |place| {
            try resolveAndGrantLibrary(
                a,
                grants,
                granted_paths,
                scanned_paths,
                &queue,
                &seen_names,
                &discovered,
                place,
                name,
            );
        }
    }
}

fn enqueueNeededNames(
    a: A,
    names: []const S,
    queue: *ArrayList(S),
    seen_names: *SeenSet,
) LibraryError!void {
    assert(queue.items.len <= max_lookup_count);
    for (names) |name| {
        assert(isLibraryName(name));
        if (seen_names.contains(name)) continue;
        if (queue.items.len >= max_lookup_count) return error.HostLibraryLimit;
        try seen_names.put(a, name, {});
        try queue.append(a, name);
    }
}

fn enqueueNeededFromPath(
    a: A,
    path: Z,
    queue: *ArrayList(S),
    seen_names: *SeenSet,
) LibraryError!void {
    assert(queue.items.len <= max_lookup_count);
    const opened = linux.open(path, .{ .CLOEXEC = true, .NONBLOCK = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return;
    const fd: Fd = @intCast(opened);
    defer _ = linux.close(fd);
    if (!isRegularFile(fd)) return;
    var needed: ArrayList(S) = .empty;
    defer needed.deinit(a);
    if (!try readNeededFromFd(a, fd, true, &needed)) return;
    try enqueueNeededNames(a, needed.items, queue, seen_names);
}

fn resolveAndGrantLibrary(
    a: A,
    grants: *ArrayList(rules.Grant),
    granted_paths: *SeenSet,
    scanned_paths: *SeenSet,
    queue: *ArrayList(S),
    seen_names: *SeenSet,
    discovered: *usize,
    place: S,
    name: S,
) LibraryError!void {
    assert(isLibraryName(name));
    assert(queue.items.len <= max_lookup_count);
    assert(discovered.* <= max_library_count);
    const candidate = try fs.path.joinZ(a, &.{ place, name });
    defer a.free(candidate);
    const opened = linux.open(candidate, .{ .CLOEXEC = true, .NONBLOCK = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return;
    const fd: Fd = @intCast(opened);
    defer _ = linux.close(fd);
    if (!isRegularFile(fd)) return;
    const file = try fdPath(a, fd) orelse return;
    if (scanned_paths.contains(file)) return;
    var extra: ArrayList(S) = .empty;
    defer extra.deinit(a);
    if (!try readNeededFromFd(a, fd, false, &extra)) return;
    try scanned_paths.put(a, file, {});
    if (!granted_paths.contains(file)) {
        if (discovered.* >= max_library_count) return error.HostLibraryLimit;
        try granted_paths.put(a, file, {});
        try grants.append(a, .{ .path = file, .rights = .{ .read_file = true } });
        discovered.* += 1;
    }
    try enqueueNeededNames(a, extra.items, queue, seen_names);
}

var stopped: std.atomic.Value(bool) = .init(false);

fn stop(_: linux.SIG) callconv(.c) void {
    stopped.store(true, .monotonic);
}

/// Nothing of the run is left when this returns.
pub fn run(a: A, job: Job) !Status {
    assert(job.limits.processes > 0);
    assert(job.limits.processes <= linux_tree.max);
    const parent = linux.getppid();
    const share = try room(job.limits);
    const subreaper = 36;
    if (linux.errno(linux.prctl(subreaper, 1, 0, 0, 0)) != .SUCCESS) return error.HostConfinement;
    const act: linux.Sigaction = .{ .handler = .{ .handler = stop }, .mask = linux.sigemptyset(), .flags = 0 };
    for ([_]linux.SIG{ .TERM, .INT, .HUP }) |signal| {
        if (linux.errno(linux.sigaction(signal, &act, null)) != .SUCCESS) return error.HostSignals;
    }
    const program = try rules.guest(a, job.forks);
    const up = try pipe();
    defer _ = linux.close(up[0]);
    const down = try pipe();
    defer _ = linux.close(down[1]);
    const forked = linux.fork();
    if (forked == 0) child(job, program, .{ .tell = up[1], .hear = down[0] });
    _ = linux.close(up[1]);
    _ = linux.close(down[0]);
    if (linux.errno(forked) != .SUCCESS) return error.HostBusy;
    var tree: Tree = .of(a, @intCast(job.limits.processes));
    const pid: linux.pid_t = @intCast(forked);
    const listener = switch (answers.take(pid, up[0], down[1]) catch |err| {
        try tree.clear();
        return err;
    }) {
        .listener => |fd| fd,
        .failed => |why| {
            try tree.clear();
            return @fromBackingInt(@as(u8, @intCast(why)));
        },
    };
    const result = watch(
        job,
        share,
        .{ .grants = job.grants, .known = job.known, .listener = listener, .tree = &tree },
        pid,
        parent,
    );
    // A guest that still waits for an answer waits no longer.
    _ = linux.close(listener);
    try tree.clear();
    // Empty when it became its program.
    var why: u32 = undefined;
    if (linux.read(up[0], @ptrCast(&why), 4) == 4) return @fromBackingInt(@as(u8, @intCast(why & ~answers.failed)));
    return result;
}

/// The bytes that a run may take on a machine that has `all` bytes of memory, `free` of them ready. Null when it has to
/// wait. So one run alone is ended before it takes what is kept for other programs, however far its limit goes.
fn shareOf(l: Limits, all: u64, free: u64) ?u64 {
    assert(l.ready_bytes <= l.memory);
    // What the person's own programs keep, at most.
    const spare = @min(4 << 30, all / 4);
    if (free < l.ready_bytes + spare) return null;
    const share = @min(l.memory, free - spare);
    assert(share >= l.ready_bytes);
    return share;
}

/// Waits until a new run has room, as the system estimates it, and says how much. Every guest counts with what it holds
/// now, whoever started it. Tools that start together do not see what the others will take, so together they can take
/// more.
fn room(l: Limits) !u64 {
    for (0..600) |_| {
        var text: [4096]u8 = undefined;
        const said = read("/proc/meminfo", &text) orelse return error.HostMemoryUnknown;
        const all = number(said, "MemTotal:") orelse return error.HostMemoryUnknown;
        const free = number(said, "MemAvailable:") orelse return error.HostMemoryUnknown;
        if (shareOf(l, all, free)) |share| return share;
        const pause = linux.timespec{ .sec = 0, .nsec = 100 * std.time.ns_per_ms };
        _ = linux.nanosleep(&pause, null);
    }
    return error.HostBusy;
}

/// Bytes of this process that are in memory.
pub fn resident() !u64 {
    var text: [256]u8 = undefined;
    var words = mem.tokenizeScalar(u8, read("/proc/self/statm", &text) orelse return error.HostMemoryUnknown, ' ');
    _ = words.next();
    return try fmt.parseInt(u64, words.next() orelse return error.HostMemoryUnknown, 10) * heap.pageSize();
}

fn number(text: S, name: S) ?u64 {
    const at = mem.find(u8, text, name) orelse return null;
    var words = mem.tokenizeAny(u8, text[at + name.len ..], " \n");
    return (fmt.parseInt(u64, words.next() orelse return null, 10) catch return null) * 1024;
}

pub fn pipe() error{HostPipe}![2]Fd {
    var ends: [2]Fd = undefined;
    return if (linux.errno(linux.pipe2(&ends, .{ .CLOEXEC = true })) == .SUCCESS) ends else error.HostPipe;
}

/// After a fork, so only system calls.
fn child(job: Job, program: []const rules.Filter, ends: answers.Ends) noreturn {
    const fail = struct {
        fn now(tell: Fd, why: Status) noreturn {
            const word: u32 = answers.failed | @as(u32, @backingInt(why));
            _ = linux.write(tell, @ptrCast(&word), 4);
            linux.exit_group(1);
        }
    }.now;
    const ok = struct {
        fn ok(result: usize) bool {
            return linux.errno(result) == .SUCCESS;
        }
    }.ok;
    // A supervisor that ended lets nothing run on.
    if (!ok(linux.prctl(@backingInt(linux.PR.SET_PDEATHSIG), @backingInt(linux.SIG.KILL), 0, 0, 0)) or
        !ok(linux.syscall0(.setsid)))
    {
        fail(ends.tell, .preparation);
    }
    const files: u64 = if (job.tool) 1024 else 64;
    // The supervisor counts the time of all of them, and names the limit. It reads whole ticks, so one that the kernel
    // ended at the limit itself would stay just below it and look like a run that waits. The kernel's own limit is
    // therefore a second later.
    for ([_]linux.rlimit_resource{
        .CORE,
        .CPU,
        .FSIZE,
        .NOFILE,
    }, [_]u64{ 0, job.limits.cpu + 1, job.limits.file, files }) |kind, most| {
        if (!ok(linux.setrlimit(kind, &.{ .cur = most, .max = most }))) fail(ends.tell, .preparation);
    }
    const input = linux.open(job.stdin orelse "/dev/null", .{ .CLOEXEC = true, .NOFOLLOW = job.stdin != null }, 0);
    if (!ok(input)) fail(ends.tell, .preparation);
    if (input != 0) {
        if (!ok(linux.dup2(@intCast(input), 0))) fail(ends.tell, .preparation);
    } else if (!ok(linux.fcntl(0, linux.F.SETFD, 0))) {
        fail(ends.tell, .preparation);
    }
    // The program itself gets none of the driver's files.
    if (!ok(linux.close_range(3, math.maxInt(Fd), .{ .UNSHARE = false, .CLOEXEC = true }))) {
        fail(ends.tell, .preparation);
    }
    if (!ok(linux.chdir(job.cwd))) fail(ends.tell, .directory);
    if (answers.enter(job.grants, program, ends) != null) fail(ends.tell, .confinement);
    switch (job.start) {
        .program => |p| {
            _ = linux.execve(p.image, p.args.ptr, p.env.ptr);
            fail(ends.tell, .image);
        },
        .call => |c| {
            _ = linux.close(ends.tell);
            c.run(c.context);
        },
    }
}

fn now() u64 {
    var t: linux.timespec = undefined;
    _ = linux.clock_gettime(.MONOTONIC, &t);
    return @as(u64, @intCast(t.sec)) * std.time.ns_per_s + @as(u64, @intCast(t.nsec));
}

/// How a run ends that holds this many bytes. Only its own limit is one to report: with a smaller share, the machine
/// had no room for the rest.
fn tooMuch(l: Limits, share: u64, held: u64) ?Status {
    assert(share <= l.memory);
    if (held > l.memory) return .memory;
    return if (held > share) .busy else null;
}

/// Until the first process ended, or a limit is met. Never relies on what the guest controls.
fn watch(job: Job, share: u64, s: answers.Supervisor, pid: linux.pid_t, parent: linux.pid_t) !Status {
    const l = job.limits;
    assert(s.tree.?.most == l.processes);
    const ended = linux.pidfd_open(pid, 0);
    if (linux.errno(ended) != .SUCCESS) return error.HostSupervisor;
    defer _ = linux.close(@intCast(ended));
    const start = now();
    // A second in which the guest used less than a hundredth of a processor, and no tool ran, is one that it waited.
    // The clock alone would also end a script that a loaded machine keeps from running.
    var second = start;
    var looked = start;
    var used: u64 = 0;
    var idle: u64 = 0;
    var tools = false;
    const look_each = 50 * std.time.ns_per_ms;
    while (true) {
        var ready = [_]linux.pollfd{
            .{ .fd = s.listener, .events = linux.POLL.IN, .revents = 0 },
            .{ .fd = @intCast(ended), .events = linux.POLL.IN, .revents = 0 },
        };
        const n = linux.poll(&ready, ready.len, 50);
        if (linux.errno(n) != .SUCCESS and linux.errno(n) != .INTR) return error.HostSupervisor;
        if (stopped.load(.monotonic) or linux.getppid() != parent) return .supervisor;
        if (linux.errno(n) == .SUCCESS and n != 0) {
            if (ready[0].revents & linux.POLL.IN != 0 and try s.serve() == .crowded) return .processes;
            if (ready[1].revents != 0) break;
            // Nobody can ask any more, and the first process ends.
            if (ready[0].revents == linux.POLL.HUP) _ = linux.poll(ready[1..].ptr, 1, 50);
        }
        const time = now();
        if (time - looked < look_each) continue;
        looked = time;
        const sum = try s.tree.?.look();
        if (sum.count > l.processes) return .processes;
        if (tooMuch(l, share, sum.bytes -| sum.count * job.copied)) |status| return status;
        const cpu = @max(used, sum.ticks * (std.time.ns_per_s / 100));
        if (cpu / std.time.ns_per_s >= l.cpu) return .processor;
        if (job.ask) |ask| tools = tools or try asking(ask);
        if (time - second >= std.time.ns_per_s) {
            if (!tools and cpu - used < (time - second) / 100) idle += time - second;
            second = time;
            used = cpu;
            tools = false;
        }
        if (idle > l.wall or time - start > l.all) return .clock;
    }
    var status: i32 = 0;
    if (linux.errno(linux.waitpid(pid, &status, 0)) != .SUCCESS) return error.HostSupervisor;
    const word: u32 = @bitCast(status);
    const signal: linux.SIG = @fromBackingInt(@intCast(word & 0x7f));
    if (word & 0x7f == 0) return if (word >> 8 & 0xff == 0) .done else .failed;
    // A tool that a signal ended said nothing about its input.
    if (signal == .XCPU) return .processor;
    if (signal == .XFSZ) return .file_size;
    if (job.tool) return .tool_killed;
    // The system does this when memory runs out.
    if (signal == .KILL) return .busy;
    std.debug.print("\nended by signal {d}\n", .{word & 0x7f});
    return .failed;
}

/// The driver takes a request away once its answer is there. A half-written one has no such name yet.
fn asking(path: Z) !bool {
    const opened = linux.open(path, .{ .DIRECTORY = true, .CLOEXEC = true }, 0);
    if (linux.errno(opened) != .SUCCESS) return false;
    defer _ = linux.close(@intCast(opened));
    var buffer: [4096]u8 align(8) = undefined;
    while (true) {
        const n = linux.getdents64(@intCast(opened), &buffer, buffer.len);
        if (linux.errno(n) != .SUCCESS) return error.HostRequests;
        if (n == 0) return false;
        var at: usize = 0;
        while (at < n) {
            const size = mem.readInt(u16, buffer[at + 16 ..][0..2], .native);
            if (mem.endsWith(u8, mem.sliceTo(buffer[at + 19 .. at + size], 0), ".json")) return true;
            at += size;
        }
    }
}

test {
    _ = @import("linux_acts.zig");
}

/// For tests of the other arguments.
const any_limits: Z = "1,1,1,1,1,16,1";

test "rust.host a script on Linux sees the directories above what it may read, as realpath asks of each" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(
        a,
        &.{
            "worker", "1,1,1,1,1,16,1",   "/x/image",  "/ws/a", "/x/out",
            "+exec",  "/ws/b/Cargo.toml", "/ws/b/src", "A=1",
        },
    );
    try testing.expectEqual(@as(u64, 16), job.limits.processes);
    for ([_]S{ "/ws/a", "/x/out", "/ws/b/Cargo.toml", "/ws/b/src" }) |path| {
        for (job.known) |known| {
            if (mem.eql(u8, known, path)) break;
        } else return error.TestExpectedEqual;
    }
    const tool = try parse(
        a,
        &.{ "worker", "1,1,1,1,1,256,1", "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a", "--", "cc" },
    );
    try testing.expect(tool.tool);
    try testing.expectEqual(@as(u64, 256), tool.limits.processes);
    for ([_]Z{ "1,1,1,1,1,16", "1,1,1,1,1,0,1", "1,1,1,1,1,1025,1", "1,1,1,1,1,16,2" }) |bad| {
        try testing.expectError(
            error.HostArguments,
            parse(a, &.{ "worker", bad, "/x/image", "/ws/a", "/x/out", "+exec" }),
        );
    }
}

test "rust.host a run starts once its memory is ready, and alone it leaves what is kept for other programs" {
    const host = @import("mod.zig").Limits;
    const gb = 1 << 30;
    // `least` has to be ready. The run may then take `share`, or `most` when all of the machine is ready.
    const Case = struct { limits: host, all: u64, least: u64, share: u64, most: u64 };
    for ([_]Case{
        .{ .limits = .tool, .all = 64 * gb, .least = 6 * gb, .share = 2 * gb, .most = 4 * gb },
        .{ .limits = .tool, .all = 16 * gb, .least = 6 * gb, .share = 2 * gb, .most = 4 * gb },
        .{ .limits = .tool, .all = 4 * gb, .least = 3 * gb, .share = 2 * gb, .most = 3 * gb },
        .{ .limits = .program, .all = 4 * gb, .least = 5 * gb / 4, .share = gb / 4, .most = gb / 4 },
    }) |case| {
        const l: Limits = .{
            .cpu = 1,
            .file = 1,
            .wall = 1,
            .all = 1,
            .memory = case.limits.memory,
            .ready_bytes = case.limits.readyBytes(),
        };
        try testing.expectEqual(null, shareOf(l, case.all, case.least - 1));
        try testing.expectEqual(case.share, shareOf(l, case.all, case.least));
        try testing.expectEqual(case.most, shareOf(l, case.all, case.all));
    }
}

test "rust.host a run that fills its share meets a busy machine, and only its own limit is a limit" {
    const l: Limits = .{ .cpu = 1, .file = 1, .wall = 1, .all = 1, .memory = 400, .ready_bytes = 150 };
    try testing.expectEqual(null, tooMuch(l, 150, 150));
    try testing.expectEqual(.busy, tooMuch(l, 150, 151));
    try testing.expectEqual(.busy, tooMuch(l, 150, 400));
    try testing.expectEqual(.memory, tooMuch(l, 150, 401));
    try testing.expectEqual(null, tooMuch(l, 400, 400));
    try testing.expectEqual(.memory, tooMuch(l, 400, 401));
}

test "rust.host linux worker accepts +stdin inside tool cache and rejects paths outside it" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(
        a,
        &.{
            "worker", any_limits,       "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/stdin", "/x/lib", "--",    "cc",     "-E",    "-",
        },
    );
    try testing.expectEqualStrings("/x/cache/stdin", job.stdin.?);
    for ([_][]const Z{
        &.{ "worker", any_limits, "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a", "+stdin" },
        &.{
            "worker", any_limits,    "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/etc/passwd", "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", any_limits,           "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/../secret", "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", any_limits,             "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache_other/stdin", "--",     "cc",    "-E",     "-",
        },
        &.{
            "worker", any_limits,       "/x/zig", "/ws/a",          "/x/out", "+tool", "/x/cache", "/ws/a",
            "+stdin", "/x/cache/stdin", "+stdin", "/x/cache/stdin", "--",     "cc",    "-E",       "-",
        },
        &.{
            "worker", any_limits, "/x/zig", "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a",
            "+exec",  "--",       "cc",     "-E",    "-",
        },
    }) |bad| {
        try testing.expectError(error.HostArguments, parse(a, bad));
    }
}

test "rust.host linux worker feeds staged stdin file to confined tool" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const cache_dir = try fs.path.joinZ(a, &.{ root, "cache" });
    try tmp.dir.createDirPath(t.io, "cache");
    const stdin_file = try fs.path.joinZ(a, &.{ root, "cache", "stdin" });
    const expected = "hello from confined stdin\n";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "cache/stdin", .data = expected });
    const out_file = try fs.path.joinZ(a, &.{ root, "out.txt" });
    const Ctx = struct { out: Z, want: S };
    const ctx: Ctx = .{ .out = out_file, .want = expected };
    const status = try run(a, .{
        .limits = .{
            .cpu = 5,
            .file = 1 << 20,
            .wall = 5 * std.time.ns_per_s,
            .all = 10 * std.time.ns_per_s,
            .memory = 256 << 20,
            .ready_bytes = 256 << 20,
        },
        .grants = &.{
            .{ .path = root, .rights = rules.Rights.own, .required = true },
            .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } },
        },
        .known = &.{ root, cache_dir },
        .cwd = try a.dupeSentinel(u8, root, 0),
        .forks = false,
        .copied = try resident(),
        .tool = true,
        .stdin = stdin_file,
        .start = .{
            .call = .{
                .context = &ctx,
                .run = struct {
                    fn go(raw: *const anyopaque) noreturn {
                        const c: *const Ctx = @ptrCast(@alignCast(raw));
                        var buf: [64]u8 = undefined;
                        const n = linux.read(0, &buf, buf.len);
                        if (linux.errno(n) != .SUCCESS or !mem.eql(u8, buf[0..n], c.want)) linux.exit_group(1);
                        const fd = linux.open(c.out, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true }, 0o600);
                        if (linux.errno(fd) != .SUCCESS) linux.exit_group(2);
                        const w = linux.write(@intCast(fd), buf[0..n].ptr, n);
                        if (linux.errno(w) != .SUCCESS or w != n) linux.exit_group(3);
                        linux.exit_group(0);
                    }
                }.go,
            },
        },
    });
    try t.expectEqual(Status.done, status);
    try t.expectEqualStrings(expected, try tmp.dir.readFileAlloc(t.io, "out.txt", a, .limited(64)));

    // A symlink at the staged stdin path is refused via O_NOFOLLOW.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target.txt", .data = "secret" });
    const symlink_path = try fs.path.joinZ(a, &.{ root, "cache", "link" });
    try tmp.dir.symLink(t.io, try fs.path.join(a, &.{ root, "target.txt" }), "cache/link", .{});
    const refused = try run(a, .{
        .limits = .{
            .cpu = 5,
            .file = 1 << 20,
            .wall = 5 * std.time.ns_per_s,
            .all = 10 * std.time.ns_per_s,
            .memory = 256 << 20,
            .ready_bytes = 256 << 20,
        },
        .grants = &.{
            .{ .path = root, .rights = rules.Rights.own, .required = true },
            .{ .path = "/dev/null", .rights = .{ .read_file = true, .write_file = true } },
        },
        .known = &.{ root, cache_dir },
        .cwd = try a.dupeSentinel(u8, root, 0),
        .forks = false,
        .copied = try resident(),
        .tool = true,
        .stdin = symlink_path,
        .start = .{
            .call = .{
                .context = &ctx,
                .run = struct {
                    fn go(_: *const anyopaque) noreturn {
                        linux.exit_group(0);
                    }
                }.go,
            },
        },
    });
    try t.expectEqual(Status.preparation, refused);
}

test "rust.host linux worker grants read+execute only to +exec-read under +tools and rejects other profiles" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const job = try parse(a, &.{
        "worker",    any_limits, "/x/image", "/ws/a",   "/x/out",
        "+exec",     "+tools",   "/x/shims", "/x/priv", "+exec-read",
        "/deps/bin", "/ws/docs", "A=1",
    });
    try t.expect(job.forks);
    const want_exec: rules.Rights = .{ .read_file = true, .read_dir = true, .execute = true };
    var saw_dep = false;
    var saw_docs = false;
    for (job.grants) |g| {
        const path = mem.span(g.path);
        if (mem.eql(u8, path, "/deps/bin")) {
            try t.expectEqual(want_exec, g.rights);
            saw_dep = true;
        } else if (mem.eql(u8, path, "/ws/docs")) {
            try t.expectEqual(rules.Rights.read, g.rights);
            saw_docs = true;
        }
    }
    try t.expect(saw_dep and saw_docs);
    for ([_]S{ "/deps/bin", "/ws/docs" }) |path| {
        for (job.known) |known| {
            if (mem.eql(u8, known, path)) break;
        } else return error.TestExpectedEqual;
    }
    const invalid = [_][]const Z{
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+exec-read", "/deps/bin" },
        &.{
            "worker", any_limits,   "/x/image",  "/ws/a", "/x/out", "+exec", "+library",
            "/x/lib", "+exec-read", "/deps/bin",
        },
        &.{
            "worker", any_limits,   "/x/image",  "/ws/a", "/x/out", "+tool", "/x/cache",
            "/ws/a",  "+exec-read", "/deps/bin", "--",    "cc",
        },
        &.{
            "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+tool",      "/x/cache",
            "/ws/a",  "+exec",    "+tools",   "/x/s",  "/x/p",   "+exec-read", "/deps/bin",
            "--",     "cc",
        },
        &.{
            "worker",   any_limits, "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",  "+exec-read",
        },
        &.{
            "worker",   any_limits, "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",  "+exec-read", "rel",
        },
        &.{
            "worker",   any_limits, "/x/image",   "/ws/a", "/x/out", "+exec", "+tools",
            "/x/shims", "/x/priv",  "+exec-read", "/",
        },
        &.{
            "worker",   any_limits, "/x/image", "/ws/a",      "/x/out",    "+exec", "+tools",
            "/x/shims", "/x/priv",  "/ws/docs", "+exec-read", "/deps/bin",
        },
    };
    for (invalid) |argv| try t.expectError(error.HostArguments, parse(a, argv));
}

const TestElfOpts = struct {
    kind: elf.ET = .DYN,
    machine: u16 = host_machine,
    version: u32 = 1,
    ehsize: u16 = 64,
    base_vaddr: u64 = 0,
    load_offset: u64 = 0,
    omit_dynamic: bool = false,
    omit_dt_null: bool = false,
    omit_strsz: bool = false,
    bad_memsz: bool = false,
    bad_dyn_memsz: bool = false,
    dyn_pad_bytes: usize = 0,
    dyn_filesz_override: ?u64 = null,
    load_offset_override: ?u64 = null,
    needed: []const S = &.{},
    bad_strtab_vaddr: ?u64 = null,
    extra_oob_needed: bool = false,
};

fn writeTestElf(a: A, dir: std.Io.Dir, io: std.Io, sub_path: S, opts: TestElfOpts) !void {
    const ehdr_len: usize = 64;
    const phdr_len: usize = 56;
    const phnum: usize = if (opts.omit_dynamic) 1 else 2;
    const load_off: usize = @intCast(opts.load_offset);
    var strtab: ArrayList(u8) = .empty;
    try strtab.append(a, 0);
    var offsets = try a.alloc(u64, opts.needed.len);
    for (opts.needed, 0..) |name, i| {
        offsets[i] = strtab.items.len;
        try strtab.appendSlice(a, name);
        try strtab.append(a, 0);
    }
    const strtab_off: usize = @max(ehdr_len + phnum * phdr_len, load_off);
    const dyn_off: usize = (strtab_off + strtab.items.len + 7) & ~@as(usize, 7);
    const dyn_entries: usize = opts.needed.len +
        (if (opts.extra_oob_needed) @as(usize, 1) else 0) +
        (if (opts.omit_strsz) @as(usize, 1) else 2) +
        (if (opts.omit_dt_null) @as(usize, 0) else 1);
    const dyn_len: usize = if (opts.omit_dynamic) 0 else @max(1, dyn_entries) * 16 + opts.dyn_pad_bytes;
    const total_len: usize = dyn_off + dyn_len;
    const buf = try a.alloc(u8, total_len);
    @memset(buf, 0);
    @memcpy(buf[0..4], "\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    mem.writeInt(u16, buf[16..18], @backingInt(opts.kind), .little);
    mem.writeInt(u16, buf[18..20], opts.machine, .little);
    mem.writeInt(u32, buf[20..24], opts.version, .little);
    mem.writeInt(u64, buf[32..40], ehdr_len, .little);
    mem.writeInt(u16, buf[52..54], opts.ehsize, .little);
    mem.writeInt(u16, buf[54..56], phdr_len, .little);
    mem.writeInt(u16, buf[56..58], @intCast(phnum), .little);
    // PT_LOAD covering [load_off, total_len) at opts.base_vaddr.
    const load_ph = buf[ehdr_len..][0..phdr_len];
    const seg_filesz = total_len - load_off;
    mem.writeInt(u32, load_ph[0..4], @backingInt(elf.PT.LOAD), .little);
    mem.writeInt(u32, load_ph[4..8], 5, .little);
    mem.writeInt(u64, load_ph[8..16], opts.load_offset_override orelse load_off, .little);
    mem.writeInt(u64, load_ph[16..24], opts.base_vaddr, .little);
    mem.writeInt(u64, load_ph[24..32], opts.base_vaddr, .little);
    mem.writeInt(u64, load_ph[32..40], seg_filesz, .little);
    mem.writeInt(u64, load_ph[40..48], if (opts.bad_memsz) seg_filesz - 1 else seg_filesz, .little);
    mem.writeInt(u64, load_ph[48..56], 0x1000, .little);
    @memcpy(buf[strtab_off..][0..strtab.items.len], strtab.items);
    if (!opts.omit_dynamic) {
        const dyn_ph = buf[ehdr_len + phdr_len ..][0..phdr_len];
        const dyn_vaddr = opts.base_vaddr + (dyn_off - load_off);
        const dyn_filesz = opts.dyn_filesz_override orelse dyn_len;
        mem.writeInt(u32, dyn_ph[0..4], @backingInt(elf.PT.DYNAMIC), .little);
        mem.writeInt(u32, dyn_ph[4..8], 6, .little);
        mem.writeInt(u64, dyn_ph[8..16], dyn_off, .little);
        mem.writeInt(u64, dyn_ph[16..24], dyn_vaddr, .little);
        mem.writeInt(u64, dyn_ph[24..32], dyn_vaddr, .little);
        mem.writeInt(u64, dyn_ph[32..40], dyn_filesz, .little);
        mem.writeInt(u64, dyn_ph[40..48], if (opts.bad_dyn_memsz) dyn_filesz - 1 else dyn_filesz, .little);
        mem.writeInt(u64, dyn_ph[48..56], 8, .little);
        var pos: usize = dyn_off;
        for (offsets) |off| {
            mem.writeInt(u64, buf[pos..][0..8], elf.DT_NEEDED, .little);
            mem.writeInt(u64, buf[pos + 8 ..][0..8], off, .little);
            pos += 16;
        }
        if (opts.extra_oob_needed) {
            mem.writeInt(u64, buf[pos..][0..8], elf.DT_NEEDED, .little);
            mem.writeInt(u64, buf[pos + 8 ..][0..8], strtab.items.len + 64, .little);
            pos += 16;
        }
        const strtab_vaddr = opts.bad_strtab_vaddr orelse (opts.base_vaddr + (strtab_off - load_off));
        mem.writeInt(u64, buf[pos..][0..8], elf.DT_STRTAB, .little);
        mem.writeInt(u64, buf[pos + 8 ..][0..8], strtab_vaddr, .little);
        pos += 16;
        if (!opts.omit_strsz) {
            mem.writeInt(u64, buf[pos..][0..8], elf.DT_STRSZ, .little);
            mem.writeInt(u64, buf[pos + 8 ..][0..8], strtab.items.len, .little);
        }
    }
    try dir.writeFile(io, .{ .sub_path = sub_path, .data = buf, .flags = .{ .permissions = .fromMode(0o755) } });
}

test "rust.host linux worker ELF DT_NEEDED parser validates names, resolves transitively, and enforces bounds" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = testing;
    for ([_]S{ "libc.so.6", "libssl.so.3", "libfoo.so", "ld-linux-x86-64.so.2", "libfoo.so.1.2.3" }) |good| {
        try t.expect(isLibraryName(good));
    }
    const long_name = @as([253]u8, @splat('a')) ++ ".so";
    for ([_]S{
        "",
        ".",
        "..",
        ".so",
        ".so.1",
        ".hidden.so",
        "libfoo.so.",
        "../libssl.so.3",
        "/usr/lib/libssl.so.3",
        "sub/libfoo.so",
        "libfoo.so\x00x",
        "dconf-service",
        "os-release",
        "systemd",
        long_name,
    }) |bad| {
        try t.expect(!isLibraryName(bad));
    }

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "libs");
    try tmp.dir.createDirPath(t.io, "libs/dir.so");
    try tmp.dir.createDirPath(t.io, "outside");
    const root_dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const lib_dir = try fs.path.join(a, &.{ root_dir, "libs" });

    // Transitive chain (ET_EXEC with non-zero base_vaddr + load_offset) -> symlinked libalpha -> libbeta,
    // plus cycle (libcyc1 <-> libcyc2), baseline library with an extra dependency, and malformed/crafted entries.
    try writeTestElf(a, tmp.dir, t.io, "outside/escape.so", .{ .kind = .DYN });
    try writeTestElf(a, tmp.dir, t.io, "libs/libalpha.so.1.0", .{
        .kind = .DYN,
        .base_vaddr = 0x2000,
        .load_offset = 0x100,
        .needed = &.{"libbeta.so.2"},
    });
    try tmp.dir.symLink(t.io, "libalpha.so.1.0", "libs/libalpha.so.1", .{});
    try writeTestElf(a, tmp.dir, t.io, "libs/libbeta.so.2", .{ .kind = .DYN, .needed = &.{"libcyc1.so"} });
    try writeTestElf(a, tmp.dir, t.io, "libs/libcyc1.so", .{
        .kind = .DYN,
        .needed = &.{ "libcyc2.so", "libcyc1.so" },
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/libcyc2.so", .{ .kind = .DYN, .needed = &.{"libcyc1.so"} });
    try writeTestElf(a, tmp.dir, t.io, "libs/libbase.so.1", .{ .kind = .DYN, .needed = &.{"libbase_dep.so.1"} });
    try writeTestElf(a, tmp.dir, t.io, "libs/libbase_dep.so.1", .{ .kind = .DYN });
    try writeTestElf(a, tmp.dir, t.io, "libs/helper-bin", .{ .kind = .DYN });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "libs/text.so", .data = "GROUP ( /usr/lib/libc.so.6 )\n" });
    try writeTestElf(a, tmp.dir, t.io, "libs/exec.so", .{ .kind = .EXEC, .base_vaddr = 0x400000 });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "libs/trunc.so", .data = "\x7fELF\x02\x01\x01\x00truncated" });
    try writeTestElf(a, tmp.dir, t.io, "libs/no_dyn.so", .{ .kind = .DYN, .omit_dynamic = true });
    try writeTestElf(a, tmp.dir, t.io, "libs/no_null.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .omit_dt_null = true,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/no_strsz.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .omit_strsz = true,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_memsz.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .bad_memsz = true,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_dyn_memsz.so", .{ .kind = .DYN, .bad_dyn_memsz = true });
    try writeTestElf(a, tmp.dir, t.io, "libs/no_strsz_zero.so", .{ .kind = .DYN, .omit_strsz = true });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_strtab_zero.so", .{ .kind = .DYN, .bad_strtab_vaddr = 0x999999 });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_memsz_zero.so", .{ .kind = .DYN, .bad_memsz = true });
    try writeTestElf(a, tmp.dir, t.io, "libs/trunc_dyn.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .dyn_filesz_override = 1024,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_ver.so", .{ .kind = .DYN, .version = 2 });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_ehsize.so", .{ .kind = .DYN, .ehsize = 32 });
    try writeTestElf(a, tmp.dir, t.io, "libs/overflow_off.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .load_offset_override = math.maxInt(u64) - 8,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/bad_strtab.so", .{
        .kind = .DYN,
        .needed = &.{"libalpha.so.1"},
        .bad_strtab_vaddr = 0x999999,
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/wrong_arch.so", .{
        .kind = .DYN,
        .machine = if (builtin.cpu.arch == .x86_64) @backingInt(elf.EM.AARCH64) else @backingInt(elf.EM.X86_64),
    });
    try writeTestElf(a, tmp.dir, t.io, "libs/libgood.so.1", .{ .kind = .DYN, .extra_oob_needed = true });
    try writeTestElf(a, tmp.dir, t.io, "root_exec", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .load_offset = 0x100,
        .needed = &.{
            "../outside/escape.so",
            "/etc/passwd",
            "sub/libx.so",
            "helper-bin",
            "dir.so",
            "text.so",
            "exec.so",
            "trunc.so",
            "no_dyn.so",
            "no_null.so",
            "no_strsz.so",
            "bad_memsz.so",
            "bad_dyn_memsz.so",
            "no_strsz_zero.so",
            "bad_strtab_zero.so",
            "bad_memsz_zero.so",
            "trunc_dyn.so",
            "bad_ver.so",
            "bad_ehsize.so",
            "overflow_off.so",
            "bad_strtab.so",
            "wrong_arch.so",
            "libbase.so.1",
            "libalpha.so.1",
            "libgood.so.1",
        },
        .extra_oob_needed = true,
    });

    const root_exec = try fs.path.joinZ(a, &.{ root_dir, "root_exec" });
    const base_path = try fs.path.joinZ(a, &.{ root_dir, "libs", "libbase.so.1" });
    var grants: ArrayList(rules.Grant) = .empty;
    var granted: SeenSet = .empty;
    var scanned: SeenSet = .empty;
    // Simulate a baseline library already present in `granted` but not yet scanned for transitive deps.
    try granted.put(a, base_path, {});
    try collectNeededLibraries(a, &grants, &granted, &scanned, &.{lib_dir}, &.{root_exec});
    const want_rights: rules.Rights = .{ .read_file = true };
    try t.expectEqual(@as(usize, 6), grants.items.len);
    for ([_]S{
        "libs/libbase_dep.so.1",
        "libs/libalpha.so.1.0",
        "libs/libbeta.so.2",
        "libs/libcyc1.so",
        "libs/libcyc2.so",
        "libs/libgood.so.1",
    }) |rel| {
        const expected = try fs.path.join(a, &.{ root_dir, rel });
        var found = false;
        for (grants.items) |g| {
            if (mem.eql(u8, mem.span(g.path), expected)) {
                try t.expectEqual(want_rights, g.rights);
                found = true;
            }
        }
        try t.expect(found);
    }

    // Exact max_library_count succeeds; one more fails explicitly with HostLibraryLimit.
    try tmp.dir.createDirPath(t.io, "chain");
    const chain_dir = try fs.path.join(a, &.{ root_dir, "chain" });
    for (0..max_library_count) |i| {
        const sub = try fmt.allocPrint(a, "chain/libcap{d}.so", .{i});
        if (i + 1 < max_library_count) {
            const next = try fmt.allocPrint(a, "libcap{d}.so", .{i + 1});
            try writeTestElf(a, tmp.dir, t.io, sub, .{ .kind = .DYN, .needed = &.{next} });
        } else {
            try writeTestElf(a, tmp.dir, t.io, sub, .{ .kind = .DYN });
        }
    }
    try writeTestElf(a, tmp.dir, t.io, "chain_root", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .needed = &.{"libcap0.so"},
    });
    const chain_root = try fs.path.joinZ(a, &.{ root_dir, "chain_root" });
    var exact_grants: ArrayList(rules.Grant) = .empty;
    var exact_granted: SeenSet = .empty;
    var exact_scanned: SeenSet = .empty;
    try collectNeededLibraries(a, &exact_grants, &exact_granted, &exact_scanned, &.{chain_dir}, &.{chain_root});
    try t.expectEqual(max_library_count, exact_grants.items.len);

    // Adding one more library in the chain crosses max_library_count.
    const last_sub = try fmt.allocPrint(a, "chain/libcap{d}.so", .{max_library_count - 1});
    const over_name = try fmt.allocPrint(a, "libcap{d}.so", .{max_library_count});
    const over_sub = try fmt.allocPrint(a, "chain/libcap{d}.so", .{max_library_count});
    try writeTestElf(a, tmp.dir, t.io, last_sub, .{ .kind = .DYN, .needed = &.{over_name} });
    try writeTestElf(a, tmp.dir, t.io, over_sub, .{ .kind = .DYN });
    var over_grants: ArrayList(rules.Grant) = .empty;
    var over_granted: SeenSet = .empty;
    var over_scanned: SeenSet = .empty;
    try t.expectError(
        error.HostLibraryLimit,
        collectNeededLibraries(a, &over_grants, &over_granted, &over_scanned, &.{chain_dir}, &.{chain_root}),
    );

    // Exact max_dynamic_bytes succeeds; one extra entry fails explicitly with HostLibraryLimit.
    try writeTestElf(a, tmp.dir, t.io, "exact_dyn", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .needed = &.{"libgood.so.1"},
        .dyn_pad_bytes = max_dynamic_bytes - 4 * 16,
    });
    var exact_dyn_grants: ArrayList(rules.Grant) = .empty;
    var exact_dyn_granted: SeenSet = .empty;
    var exact_dyn_scanned: SeenSet = .empty;
    try collectNeededLibraries(
        a,
        &exact_dyn_grants,
        &exact_dyn_granted,
        &exact_dyn_scanned,
        &.{lib_dir},
        &.{try fs.path.joinZ(a, &.{ root_dir, "exact_dyn" })},
    );
    try t.expectEqual(@as(usize, 1), exact_dyn_grants.items.len);

    try writeTestElf(a, tmp.dir, t.io, "huge_dyn", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .dyn_filesz_override = max_dynamic_bytes + 16,
    });
    var huge_grants: ArrayList(rules.Grant) = .empty;
    var huge_granted: SeenSet = .empty;
    var huge_scanned: SeenSet = .empty;
    try t.expectError(
        error.HostLibraryLimit,
        collectNeededLibraries(
            a,
            &huge_grants,
            &huge_granted,
            &huge_scanned,
            &.{lib_dir},
            &.{try fs.path.joinZ(a, &.{ root_dir, "huge_dyn" })},
        ),
    );

    // Exact max_lookup_count distinct DT_NEEDED names succeeds; per-file and multi-file aggregate overflows fail.
    const exact_many = try a.alloc(S, max_lookup_count);
    for (exact_many, 0..) |*slot, i| slot.* = try fmt.allocPrint(a, "libmissing{d}.so", .{i});
    try writeTestElf(a, tmp.dir, t.io, "exact_many", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .needed = exact_many,
    });
    var exact_many_grants: ArrayList(rules.Grant) = .empty;
    var exact_many_granted: SeenSet = .empty;
    var exact_many_scanned: SeenSet = .empty;
    try collectNeededLibraries(
        a,
        &exact_many_grants,
        &exact_many_granted,
        &exact_many_scanned,
        &.{lib_dir},
        &.{try fs.path.joinZ(a, &.{ root_dir, "exact_many" })},
    );
    try t.expectEqual(@as(usize, 0), exact_many_grants.items.len);

    const many = try a.alloc(S, max_lookup_count + 1);
    for (many, 0..) |*slot, i| slot.* = try fmt.allocPrint(a, "libmissing{d}.so", .{i});
    try writeTestElf(a, tmp.dir, t.io, "many_needed", .{ .kind = .EXEC, .base_vaddr = 0x400000, .needed = many });
    var many_grants: ArrayList(rules.Grant) = .empty;
    var many_granted: SeenSet = .empty;
    var many_scanned: SeenSet = .empty;
    try t.expectError(
        error.HostLibraryLimit,
        collectNeededLibraries(
            a,
            &many_grants,
            &many_granted,
            &many_scanned,
            &.{lib_dir},
            &.{try fs.path.joinZ(a, &.{ root_dir, "many_needed" })},
        ),
    );

    // Multi-file aggregate queue overflow: each file stays below max_lookup_count, combined names exceed it.
    try tmp.dir.createDirPath(t.io, "fan");
    const fan_dir = try fs.path.join(a, &.{ root_dir, "fan" });
    const half = max_lookup_count / 2 + 2;
    const fan_a = try a.alloc(S, half);
    const fan_b = try a.alloc(S, half);
    for (0..half) |i| {
        fan_a[i] = try fmt.allocPrint(a, "libfana{d}.so", .{i});
        fan_b[i] = try fmt.allocPrint(a, "libfanb{d}.so", .{i});
    }
    try writeTestElf(a, tmp.dir, t.io, "fan/libfan1.so", .{ .kind = .DYN, .needed = fan_a });
    try writeTestElf(a, tmp.dir, t.io, "fan/libfan2.so", .{ .kind = .DYN, .needed = fan_b });
    try writeTestElf(a, tmp.dir, t.io, "fan_root", .{
        .kind = .EXEC,
        .base_vaddr = 0x400000,
        .needed = &.{ "libfan1.so", "libfan2.so" },
    });
    var fan_grants: ArrayList(rules.Grant) = .empty;
    var fan_granted: SeenSet = .empty;
    var fan_scanned: SeenSet = .empty;
    try t.expectError(
        error.HostLibraryLimit,
        collectNeededLibraries(
            a,
            &fan_grants,
            &fan_granted,
            &fan_scanned,
            &.{fan_dir},
            &.{try fs.path.joinZ(a, &.{ root_dir, "fan_root" })},
        ),
    );
}

test "rust.host linux worker parse grants transitive system DT_NEEDED for +exec and +library but not +tool" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const loader_real = try real(a, loader) orelse return error.SkipZigTest;
    const places = [_]S{
        fs.path.dirname(loader_real).?,
        "/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
        "/usr/lib/" ++ @tagName(builtin.cpu.arch) ++ "-linux-gnu",
        "/lib64",
        "/usr/lib64",
        "/lib",
        "/usr/lib",
    };
    const ssl_path: Z = blk: {
        for (places) |place| {
            if (try real(a, try fs.path.joinZ(a, &.{ place, "libssl.so.3" }))) |found| break :blk found;
        }
        return error.SkipZigTest;
    };
    const crypto_path: Z = blk: {
        for (places) |place| {
            if (try real(a, try fs.path.joinZ(a, &.{ place, "libcrypto.so.3" }))) |found| break :blk found;
        }
        return error.SkipZigTest;
    };

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root_dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try writeTestElf(a, tmp.dir, t.io, "img", .{ .kind = .EXEC, .base_vaddr = 0x400000, .needed = &.{"libssl.so.3"} });
    const img = try fs.path.joinZ(a, &.{ root_dir, "img" });
    const want_read_only: rules.Rights = .{ .read_file = true };

    const exec_job = try parse(a, &.{ "worker", any_limits, img, "/ws/a", "/x/out", "+exec" });
    var saw_ssl = false;
    var saw_crypto = false;
    var seen_lib_paths: SeenSet = .empty;
    for (exec_job.grants) |g| {
        const p = mem.span(g.path);
        if (mem.eql(u8, p, ssl_path)) {
            try t.expectEqual(want_read_only, g.rights);
            saw_ssl = true;
        } else if (mem.eql(u8, p, crypto_path)) {
            try t.expectEqual(want_read_only, g.rights);
            saw_crypto = true;
        }
        if (g.rights == want_read_only) {
            const gop = try seen_lib_paths.getOrPut(a, p);
            try t.expect(!gop.found_existing);
        }
    }
    try t.expect(saw_ssl);
    try t.expect(saw_crypto);

    // +library root is also traced for transitive dependencies.
    const lib_job = try parse(
        a,
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+library", ssl_path },
    );
    var saw_crypto_from_lib = false;
    for (lib_job.grants) |g| {
        if (mem.eql(u8, mem.span(g.path), crypto_path)) {
            try t.expectEqual(want_read_only, g.rights);
            saw_crypto_from_lib = true;
        }
    }
    try t.expect(saw_crypto_from_lib);

    // +tool does not trace DT_NEEDED from image.
    const tool_job = try parse(
        a,
        &.{ "worker", any_limits, img, "/ws/a", "/x/out", "+tool", "/x/cache", "/ws/a", "--", "cc" },
    );
    for (tool_job.grants) |g| {
        try t.expect(!mem.eql(u8, mem.span(g.path), ssl_path));
        try t.expect(!mem.eql(u8, mem.span(g.path), crypto_path));
    }
}

test "rust.host linux worker grants non-executable +home and injects HOME and XDG_CACHE_HOME" {
    if (builtin.os.tag != .linux or !rules.supported()) return error.SkipZigTest;
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = "/x/out.home";
    const cases = [_][]const Z{
        &.{
            "worker",   any_limits,        "/x/image",            "/ws/a", "/x/out", "+exec", "+home", home,
            "/ws/docs", "HOME=/host/home", "XDG_CACHE_HOME=/bad",
        },
        &.{
            "worker",          any_limits, "/x/image", "/ws/a",    "/x/out",
            "+exec",           "+tools",   "/x/shims", "/x/priv",  "+exec-read",
            "/deps/bin",       "+home",    home,       "/ws/docs", "HOME=/host/home",
            "XDG_CACHE_HOME=",
        },
        &.{
            "worker",   any_limits,        "/x/image", "/ws/a", "/x/out", "+exec", "+library", "/x/lib", "+home", home,
            "/ws/docs", "HOME=/host/home",
        },
    };
    for (cases) |argv| {
        const job = try parse(a, argv);
        var saw_home_grant = false;
        for (job.grants) |g| {
            if (mem.eql(u8, mem.span(g.path), home)) {
                try t.expectEqual(rules.Rights.own, g.rights);
                try t.expect(!g.rights.execute);
                try t.expect(g.required);
                saw_home_grant = true;
            }
        }
        try t.expect(saw_home_grant);
        var saw_known = false;
        for (job.known) |k| {
            if (mem.eql(u8, k, home)) {
                saw_known = true;
            }
        }
        try t.expect(saw_known);
        var saw_home_env = false;
        var saw_xdg_env = false;
        for (job.start.program.env) |entry| {
            const pair = mem.span(entry.?);
            if (mem.startsWith(u8, pair, "HOME=")) {
                try t.expectEqualStrings("HOME=/x/out.home", pair);
                saw_home_env = true;
            } else if (mem.startsWith(u8, pair, "XDG_CACHE_HOME=")) {
                try t.expectEqualStrings("XDG_CACHE_HOME=/x/out.home/cache", pair);
                saw_xdg_env = true;
            }
        }
        try t.expect(saw_home_env);
        try t.expect(saw_xdg_env);
    }
    const invalid = [_][]const Z{
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "rel" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/out.home/" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/../y" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/./y" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/out" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/out/sub" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/ws/a" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/image" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/x/a", "+home", "/x/b" },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "/ws/docs", "+home", home },
        &.{ "worker", any_limits, "/x/image", "/ws/a", "/x/out", "+exec", "+home", "/ws/docs", "/ws/docs" },
        &.{
            "worker",   any_limits, "/x/image", "/ws/a", "/x/out", "+tool",
            "/x/cache", "/ws/a",    "+home",    home,    "--",     "cc",
        },
    };
    for (invalid) |argv| try t.expectError(error.HostArguments, parse(a, argv));
}
