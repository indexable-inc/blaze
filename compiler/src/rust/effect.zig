const std = @import("std");
pub const Effect = enum(u4) { panic, alloc, block, diverge, io, @"suspend", positions, unbounded, state, given };
/// `given`: a call through a pointer or a `dyn`. It can do what that was made to do, which counts where it was made.
/// Who moves, merges, remembers or skips calls must take it for anything.
pub const Row = u10;
pub const PackageLimit = struct { bits: Row = 0, file: []const u8 = "", line: u32 = 0 };
pub const all = std.math.maxInt(Row);

pub fn bit(e: Effect) Row {
    return @as(Row, 1) << @backingInt(e);
}

pub fn word(e: Effect) []const u8 {
    return @tagName(e);
}

pub const cycle = bit(.diverge) | bit(.unbounded);
/// What a passing test can observe. A world operation has a recorded or
/// deterministic answer only while the harness controls the whole test.
pub const Footprint = enum {
    ordinary,
    hidden,
    clock,
    environment,
    files,
    random,
    thread,
    process,
    world_clock,
    world_environment,
    world_files,
    world_random,
    scheduled,
    hooks,
    sets,
    traces,
    location,
    instruction,
    settled,
    sentinel,
    compares,
    file_time,
    inode,
    descriptor,
    native_process,
    child_input,
    child_stream,
    file_fd,
    take_fd,
    release_fd,
    other_metadata,
};
pub const Mark = enum {
    limit,
    may,
    noalloc,
    nonblocking,
    nopanic,
    pure,
    sans_io,
    linear,
    consumes,
    must_handle,
    drop_with,
    reflect,
    module,
    footprint,
};

pub fn mark(name: []const u8) ?Mark {
    return std.meta.stringToEnum(Mark, name);
}

pub fn limit(m: Mark) Row {
    return switch (m) {
        .noalloc => ~bit(.alloc),
        .nonblocking => ~bit(.block),
        .nopanic => ~bit(.panic),
        .pure => bit(.panic) | bit(.alloc) | cycle,
        .sans_io => ~bit(.io),
        .limit, .may, .linear, .consumes, .must_handle, .drop_with, .reflect, .module, .footprint => all,
    };
}

pub fn addWord(bits: *Row, name: []const u8) !void {
    const e = std.meta.stringToEnum(Effect, name) orelse return error.UnknownEffect;
    if (bits.* & bit(e) != 0) return error.DuplicateEffect;
    bits.* |= bit(e);
}

/// A trusted clause begins at the returned token. The item reader checks
/// the string literal after expansion.
pub fn arguments(symbols: anytype, tokens: anytype, args: anytype, m: Mark) !List {
    const start = @backingInt(args.start);
    const end = @backingInt(args.end);
    const tags = tokens.tags;
    if (end - start < 3 or tags[start] != .l_paren or tags[end - 1] != .r_paren) return error.GapEffectArguments;
    return list(symbols, tokens, start + 1, end - 1, m);
}

/// The effects that a clause such as `never panic, alloc` names.
pub fn clause(symbols: anytype, tokens: anytype, words: anytype) !Row {
    // Only the attribute can say that a promise is trusted.
    return (try list(symbols, tokens, @backingInt(words.start), @backingInt(words.end), .may)).bits;
}

const List = struct { bits: Row, trust: ?usize = null };

fn list(symbols: anytype, tokens: anytype, start: usize, end: usize, m: Mark) !List {
    const tags = tokens.tags;
    var bits: Row = 0;
    var i = start;
    while (i < end) : (i += 2) {
        if (tags[i] != .ident) return error.GapEffectArguments;
        const name = symbols.get(tokens.text.at(i));
        if (std.mem.eql(u8, name, "trusted")) {
            if (m != .limit or
                bits == 0 or
                end - i != 3 or
                tags[i + 1] != .eq or
                (tags[i + 2] != .str_lit and tags[i + 2] != .raw_str_lit))
            {
                return error.GapEffectArguments;
            }
            return .{ .bits = bits, .trust = i };
        }
        try addWord(&bits, name);
        if (i + 1 < end and tags[i + 1] != .comma) return error.GapEffectArguments;
    }
    return .{ .bits = bits };
}
