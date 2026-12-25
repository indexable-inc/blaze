//! Little-endian env.index v1. Verify once at map time, borrow rows thereafter.
const std = @import("std");
const Io = std.Io;
const workingDir = Io.Dir.cwd;
const Bytes = []const u8;
const publication = @import("publication.zig");
const fs = std.fs;
const mem = std.mem;
const Hash = [32]u8;
const header = 44;
const stride = 49;
pub const Mode = enum(u8) { sfi_hostcall, os_sandbox };
pub const Entry = struct {
    tool_name: Bytes,
    store_path: Bytes,
    blake3: Hash,
    exec_mode: Mode = .os_sandbox,
    cap_flags: u32 = 0,

    fn less(_: void, a: Entry, b: Entry) bool {
        return mem.lessThan(u8, a.tool_name, b.tool_name);
    }
};
pub const digest = @import("../cas.zig").hashRaw;

fn read(b: Bytes, i: usize) u32 {
    return mem.readInt(u32, b[i..][0..4], .little);
}

fn write(b: []u8, i: usize, x: usize) void {
    mem.writeInt(u32, b[i..][0..4], @intCast(x), .little);
}

pub fn count(b: Bytes) usize {
    return if (b.len < header) 0 else read(b, 8);
}

fn valid(e: Entry) bool {
    return e.tool_name.len > 0 and
        mem.findAny(u8, e.tool_name, "/\\\x00\r\n") == null and
        fs.path.isAbsolute(e.store_path) and
        mem.findAny(u8, e.store_path, "\x00\r\n") == null;
}

pub fn encode(a: mem.Allocator, entries: []Entry) ![]u8 {
    mem.sort(Entry, entries, {}, Entry.less);
    var size: usize = header + stride * entries.len;
    for (entries, 0..) |e, i| {
        if (!valid(e)) return error.InvalidEntry;
        if (i != 0 and !Entry.less({}, entries[i - 1], e)) return error.DuplicateTool;
        size += e.tool_name.len + e.store_path.len;
    }
    if (size > std.math.maxInt(u32)) return error.IndexTooLarge;
    const b = try a.alloc(u8, size);
    @memcpy(b[0..4], "BZEN");
    write(b, 4, 1);
    write(b, 8, entries.len);
    var pos = header + stride * entries.len;
    for (entries, 0..) |e, i| {
        const row = b[header + i * stride ..][0..stride];
        write(row, 0, pos);
        @memcpy(b[pos..][0..e.tool_name.len], e.tool_name);
        pos += e.tool_name.len;
        write(row, 4, pos);
        @memcpy(b[pos..][0..e.store_path.len], e.store_path);
        pos += e.store_path.len;
        write(row, 8, pos);
        row[12..44].* = e.blake3;
        row[44] = @backingInt(e.exec_mode);
        write(row, 45, e.cap_flags);
    }
    b[12..header].* = digest(b[header..]);
    return b;
}

pub fn entryAt(b: Bytes, i: usize) !Entry {
    if (i >= count(b) or count(b) > (b.len - header) / stride) return error.InvalidIndex;
    const r = b[header + i * stride ..][0..stride];
    const start = read(r, 0);
    const mid = read(r, 4);
    const end = read(r, 8);
    if (start >= mid or mid >= end or end > b.len) return error.InvalidIndex;
    return .{
        .tool_name = b[start..mid],
        .store_path = b[mid..end],
        .blake3 = r[12..44].*,
        .exec_mode = std.enums.fromInt(Mode, r[44]) orelse return error.InvalidIndex,
        .cap_flags = read(r, 45),
    };
}

pub fn verify(b: Bytes) !void {
    if (b.len < header or !mem.eql(u8, b[0..4], "BZEN") or read(b, 4) != 1) return error.InvalidIndex;
    if (!mem.eql(u8, b[12..header], &digest(b[header..]))) return error.DigestMismatch;
    var pos = header + count(b) * stride;
    var prev: Bytes = "";
    for (0..count(b)) |i| {
        const e = try entryAt(b, i);
        if (read(b, header + i * stride) != pos or !valid(e) or !mem.lessThan(u8, prev, e.tool_name)) {
            return error.InvalidIndex;
        }
        prev = e.tool_name;
        pos += e.tool_name.len + e.store_path.len;
    }
    if (pos != b.len) return error.InvalidIndex;
}

pub fn lookup(b: Bytes, name: Bytes) !?Entry {
    var lo: usize = 0;
    var hi = count(b);
    if (b.len < header or hi > (b.len - header) / stride) return error.InvalidIndex;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const row = b[header + mid * stride ..];
        const start = read(row, 0);
        const end = read(row, 4);
        if (start >= end or end > b.len) return error.InvalidIndex;
        switch (mem.order(u8, name, b[start..end])) {
            .lt => hi = mid,
            .gt => lo = mid + 1,
            .eq => return try entryAt(b, mid),
        }
    }
    return null;
}

pub const Mapping = struct {
    io: Io,
    map: Io.File.MemoryMap,
    bytes: Bytes,

    pub fn deinit(m: *Mapping) void {
        const file = m.map.file;
        m.map.destroy(m.io);
        file.close(m.io);
    }
};
// Fixed log slots let rollback follow a single parent even after branching.
// current is a complete record, so readers never need to lock the ledger.
const record_size = 192;
const Record = [record_size]u8;
pub const Generation = struct {
    id: u64,
    parent: u64,
    hash: Hash,
    label: Bytes,

    fn record(g: Generation) !Record {
        if (g.label.len > 111 or g.label.len == 0) return error.InvalidLabel;
        var b: Record = @splat(0);
        mem.writeInt(u64, b[0..8], g.id, .little);
        mem.writeInt(u64, b[8..16], g.parent, .little);
        b[16..48].* = g.hash;
        b[48] = @intCast(g.label.len);
        @memcpy(b[49..][0..g.label.len], g.label);
        b[160..].* = digest(b[0..160]);
        return b;
    }

    fn decode(b: Bytes) !Generation {
        if (b.len != record_size or b[48] > 111 or b[48] == 0 or !mem.eql(u8, b[160..], &digest(b[0..160]))) {
            return error.InvalidGeneration;
        }
        const id = mem.readInt(u64, b[0..8], .little);
        const parent = mem.readInt(u64, b[8..16], .little);
        if (parent >= id or id > std.math.maxInt(u64) / record_size) return error.InvalidGeneration;
        return .{ .id = id, .parent = parent, .hash = b[16..48].*, .label = b[49..][0..b[48]] };
    }
};
pub const Store = struct {
    arena: mem.Allocator,
    io: Io,
    root: Bytes,

    fn path(s: Store, name: Bytes) !Bytes {
        return fs.path.join(s.arena, &.{ s.root, "generations", name });
    }

    pub fn indexPath(s: Store, g: Generation) !Bytes {
        return s.path(try std.fmt.allocPrint(s.arena, "{d}-{x}.index", .{ g.id, g.hash[0..6] }));
    }

    pub fn open(s: Store, g: Generation) !Mapping {
        const f = try workingDir().openFile(s.io, try s.indexPath(g), .{});
        errdefer f.close(s.io);
        const size = try f.length(s.io);
        if (size < header or size > std.math.maxInt(u32)) return error.InvalidIndex;
        var map = try f.createMemoryMap(s.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
        errdefer map.destroy(s.io);
        if (!mem.eql(u8, &digest(map.memory), &g.hash)) return error.DigestMismatch;
        // switchGeneration already verified the layout before recording this
        // whole-file digest. No second hash or per-row scan on the read path.
        return .{ .map = map, .io = s.io, .bytes = map.memory };
    }

    pub fn current(s: Store) !?Generation {
        const b = workingDir().readFile(
            s.io,
            try s.path("current"),
            try s.arena.alloc(u8, record_size + 1),
        ) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        return try Generation.decode(b);
    }

    fn lock(s: Store) !Io.File {
        return workingDir().createFile(s.io, try s.path("generations.log"), .{
            .read = true,
            .truncate = false,
            .lock = .exclusive,
        });
    }

    fn parentPath(s: Store, id: u64) !Bytes {
        return s.path(try std.fmt.allocPrint(s.arena, "{d}.parent", .{id}));
    }

    pub fn switchGeneration(s: Store, b: Bytes, label: Bytes) !Generation {
        try verify(b);
        try workingDir().createDirPath(s.io, try s.path("."));
        const log = try s.lock();
        defer log.close(s.io);
        const length = try log.length(s.io);
        if (length % record_size != 0) return error.InvalidGeneration;
        const parent = try s.current();
        const g: Generation = .{
            .id = length / record_size + 1,
            .parent = if (parent) |p| p.id else 0,
            .hash = digest(b),
            .label = label,
        };
        const rec = try g.record();
        if (g.parent >= g.id) return error.InvalidGeneration;
        publication.write(s.io, workingDir(), try s.indexPath(g), &.{b}, .{
            .mode = .immutable,
        }) catch |err| switch (err) {
            error.PathAlreadyExists => {
                var existing = try s.open(g);
                existing.deinit();
            },
            else => return err,
        };
        // Only a new switch can push a generation. Its parent pointer is
        // consumed exactly once, by the rename that pops it off the stack.
        if (parent) |p| try publication.write(s.io, workingDir(), try s.parentPath(g.id), &.{&try p.record()}, .{});
        try log.writePositionalAll(s.io, &rec, length);
        try publication.write(s.io, workingDir(), try s.path("current"), &.{&rec}, .{});
        return g;
    }

    pub fn rollback(s: Store) !Generation {
        const log = workingDir().openFile(s.io, try s.path("generations.log"), .{
            .lock = .exclusive,
            .mode = .read_write,
        }) catch |err| switch (err) {
            error.FileNotFound => return error.NoGeneration,
            else => return err,
        };
        defer log.close(s.io);
        const g = try s.current() orelse return error.NoGeneration;
        if (g.parent == 0) return error.NoPreviousGeneration;
        const source = try s.parentPath(g.id);
        const rec = try workingDir().readFile(s.io, source, try s.arena.alloc(u8, record_size + 1));
        const previous = try Generation.decode(rec);
        if (previous.id != g.parent) return error.InvalidGeneration;
        // Small indexes fit in one read. Avoid faulting in a new mapping
        // during rollback when no caller needs to borrow its contents.
        const file = try workingDir().openFile(s.io, try s.indexPath(previous), .{});
        defer file.close(s.io);
        var buf: [8192]u8 = undefined;
        const n = try file.readPositionalAll(s.io, &buf, 0);
        if (n < buf.len) {
            if (!mem.eql(u8, &digest(buf[0..n]), &previous.hash)) return error.DigestMismatch;
        } else {
            var mapped = try s.open(previous);
            mapped.deinit();
        }
        try workingDir().rename(source, workingDir(), try s.path("current"), s.io);
        return previous;
    }

    pub fn generations(s: Store) ![]const Generation {
        const log = workingDir().openFile(s.io, try s.path("generations.log"), .{
            .lock = .shared,
        }) catch |err| switch (err) {
            error.FileNotFound => return &.{},
            else => return err,
        };
        defer log.close(s.io);
        const len = try log.length(s.io);
        if (len % record_size != 0) return error.InvalidGeneration;
        const bytes = try s.arena.alloc(u8, len);
        if (try log.readPositionalAll(s.io, bytes, 0) != len) return error.InvalidGeneration;
        const result = try s.arena.alloc(Generation, len / record_size);
        for (result, 0..) |*g, i| {
            g.* = try Generation.decode(bytes[i * record_size ..][0..record_size]);
            if (g.id != i + 1) return error.InvalidGeneration;
        }
        return result;
    }

    pub fn pinned(s: Store, label: Bytes) !?Generation {
        if (try s.current()) |g| if (mem.eql(u8, label, g.label)) return g;
        const list = try s.generations();
        var i = list.len;
        while (i > 0) {
            i -= 1;
            if (mem.eql(u8, label, list[i].label)) return list[i];
        }
        return null;
    }
};
pub const Shell = enum { zsh, bash, fish };

fn quote(out: *Io.Writer, shell: Shell, value: Bytes) !void {
    try out.writeByte('\'');
    for (value) |c| {
        if (c == '\'') {
            try out.writeAll(if (shell == .fish) "\\'" else "'\\''");
        } else if (shell == .fish and c == '\\') {
            try out.writeAll("\\\\");
        } else try out.writeByte(c);
    }
    try out.writeByte('\'');
}

// Use an absolute executable so a project PATH can never redirect the next refresh.
// Restore before evaluating the next delta, including when pin resolution fails.
pub fn renderShellHook(shell: Shell, exe: Bytes, out: *Io.Writer) !void {
    if (shell == .fish) {
        try out.writeAll(
            \\function __blaze_refresh --on-variable PWD
            \\  if set -q __blaze_path
            \\    set -gx PATH $__blaze_path
            \\    set -e __blaze_path
            \\    set -e BLAZE_ENV_GENERATION
            \\    if set -q __blaze_generation
            \\      set -gx BLAZE_ENV_GENERATION "$__blaze_generation"
            \\      set -e __blaze_generation
            \\    end
            \\  end
            \\
        );
        try quote(out, shell, exe);
        try out.writeAll(" env hook fish --refresh | source\nend\n__blaze_refresh\n");
        return;
    }
    try out.writeAll(
        \\__blaze_refresh() {
        \\  if [ "${__blaze_path+x}" ]; then
        \\    export PATH="$__blaze_path"
        \\    unset __blaze_path BLAZE_ENV_GENERATION
        \\    if [ "${__blaze_generation+x}" ]; then
        \\      export BLAZE_ENV_GENERATION="$__blaze_generation"
        \\      unset __blaze_generation
        \\    fi
        \\  fi
        \\  local delta
        \\  delta="$(
    );
    try quote(out, shell, exe);
    try out.print(" env hook {s} --refresh)\" || return\n  eval \"$delta\"\n}}\n", .{@tagName(shell)});
    try out.writeAll(if (shell == .zsh)
        "autoload -Uz add-zsh-hook\nadd-zsh-hook chpwd __blaze_refresh\n"
    else
        \\__blaze_prompt() {
        \\  if [ "${__blaze_pwd-}" != "$PWD" ]; then
        \\    __blaze_pwd=$PWD
        \\    __blaze_refresh
        \\  fi
        \\}
        \\__blaze_pwd=$PWD
        \\case "${PROMPT_COMMAND-}" in
        \\  *__blaze_prompt*) ;;
        \\  *) PROMPT_COMMAND="__blaze_prompt${PROMPT_COMMAND:+;$PROMPT_COMMAND}" ;;
        \\esac
        \\
    );
    try out.writeAll("__blaze_refresh\n");
}

fn manifestPin(raw: Bytes) !?Bytes {
    var lines = mem.tokenizeScalar(u8, raw, '\n');
    var enabled = true;
    while (lines.next()) |line| {
        const text = mem.trim(u8, line[0 .. mem.findScalar(u8, line, '#') orelse line.len], " \t\r");
        if (mem.startsWith(u8, text, "[")) enabled = mem.eql(u8, text, "[blaze]");
        if (!enabled) continue;
        const split = mem.findScalar(u8, text, '=') orelse continue;
        const key = mem.trim(u8, text[0..split], " \t");
        if (!mem.eql(u8, key, "toolchain") and !mem.eql(u8, key, "generation")) continue;
        const v = mem.trim(u8, text[split + 1 ..], " \t");
        if (v.len < 3 or (v[0] != '"' and v[0] != '\'') or v[v.len - 1] != v[0]) return error.InvalidPin;
        return v[1 .. v.len - 1];
    }
    return null;
}

pub fn projectPin(cwd: Bytes, store: Store) !?Bytes {
    var dir: ?Bytes = cwd;
    while (dir) |base| : (dir = fs.path.dirname(base)) {
        for ([_]Bytes{ ".blaze-toolchain", "blaze.toml", "blaze.lock" }, 0..) |name, i| {
            const file = try fs.path.join(store.arena, &.{ base, name });
            const raw = Io.Dir.cwd().readFileAlloc(
                store.io,
                file,
                store.arena,
                .limited(4 << 20),
            ) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            const pin = if (i == 0) mem.trim(u8, raw, " \t\r\n") else (try manifestPin(raw)) orelse continue;
            if (pin.len == 0) return error.InvalidPin;
            return pin;
        }
    }
    return null;
}

pub fn computeEnvDelta(cwd: Bytes, store: Store, shell: Shell, out: *Io.Writer) !void {
    const pin = try projectPin(cwd, store) orelse return;
    const generation = try store.pinned(pin) orelse return error.UnknownGeneration;
    var mapping = try store.open(generation);
    defer mapping.deinit();
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var dirs: std.ArrayList(Bytes) = .empty;
    for (0..count(mapping.bytes)) |i| {
        const entry = try entryAt(mapping.bytes, i);
        const dir = fs.path.dirname(entry.store_path) orelse return error.InvalidToolPath;
        if (!fs.path.isAbsolute(dir) or mem.findAny(u8, dir, ":\n\r\x00") != null) return error.InvalidToolPath;
        if (!(try seen.getOrPut(store.arena, dir)).found_existing) try dirs.append(store.arena, dir);
    }
    if (shell == .fish) {
        try out.writeAll(
            "set -g __blaze_path $PATH\nif set -q BLAZE_ENV_GENERATION\nset -g __blaze_generation \"$BLAZE_ENV_GENERATION\"\nend\nset -gx PATH ",
        );
        for (dirs.items) |dir| {
            try quote(out, shell, dir);
            try out.writeByte(' ');
        }
        try out.print("$PATH\nset -gx BLAZE_ENV_GENERATION {d}\n", .{generation.id});
    } else {
        try out.writeAll(
            "__blaze_path=$PATH\nif [ \"${BLAZE_ENV_GENERATION+x}\" ]; then __blaze_generation=$BLAZE_ENV_GENERATION; fi\nexport PATH=",
        );
        for (dirs.items) |dir| {
            try quote(out, shell, dir);
            try out.writeByte(':');
        }
        try out.print("\"$PATH\"\nexport BLAZE_ENV_GENERATION={d}\n", .{generation.id});
    }
}

pub fn testHooks() !void {
    try std.testing.expectEqualStrings(
        "nightly",
        (try manifestPin("[other]\ntoolchain='bad'\n[blaze]\ntoolchain = \"nightly\" # pin")) orelse
            return error.MissingPin,
    );
    for ([_]Shell{ .zsh, .bash, .fish }) |shell| {
        var buffer: [2048]u8 = undefined;
        var writer = Io.Writer.fixed(&buffer);
        try renderShellHook(shell, "/a'b$(false)\\", &writer);
        const quoted = if (shell == .fish) "'/a\\'b$(false)\\\\'" else "'/a'\\''b$(false)\\'";
        try std.testing.expect(mem.find(u8, writer.buffered(), quoted) != null);
    }
}
