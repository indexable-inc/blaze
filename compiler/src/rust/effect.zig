const std = @import("std");
pub const Effect = enum(u4) { panic, alloc, block, diverge, io, @"suspend", positions, unbounded, state, given };
/// `given`: a call through a pointer or a `dyn`. It can do what that was made to do, which counts where it was made.
/// Who moves, merges, remembers or skips calls must take it for anything.
pub const Row = u10;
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
pub const Mark = enum { noalloc, nonblocking, nopanic, pure, sans_io, linear, consumes, must_handle, drop_with, reflect, module, footprint };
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
        .linear, .consumes, .must_handle, .drop_with, .reflect, .module, .footprint => all,
    };
}
