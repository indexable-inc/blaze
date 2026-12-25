//! A library that macOS loads into a program under measurement (DYLD_INSERT_LIBRARIES). A thread of its own stops each
//! running thread about four thousand times a second, notes where it is, and lets it go on. A program may do that to
//! its own threads without any right, which is why this runs inside. sample(1) cannot answer here: it merges the places
//! inside a function.
const std = @import("std");
const samples = @import("asm_samples.zig");
const c = std.c;
const mem = std.mem;
const macho = std.macho;

extern "c" fn mach_thread_self() c.mach_port_t;
extern "c" fn unsetenv(name: [*:0]const u8) c_int;
extern "c" fn thread_suspend(thread: c.mach_port_t) c_int;
extern "c" fn pthread_from_mach_thread_np(thread: c.mach_port_t) ?*anyopaque;
extern "c" fn pthread_get_stackaddr_np(thread: *anyopaque) usize;
extern "c" fn pthread_get_stacksize_np(thread: *anyopaque) usize;
extern "c" fn pthread_create(
    id: *?*anyopaque,
    options: ?*anyopaque,
    start: *const fn (?*anyopaque) callconv(.c) ?*anyopaque,
    with: ?*anyopaque,
) c_int;

const period_ns = 250_000;
const running = 1;
/// arm_thread_state64_t: x0 to x28, then the frame pointer, the link register, the stack pointer and the place.
const State = extern struct { x: [29]u64, fp: u64, lr: u64, sp: u64, pc: u64, cpsr: u32, pad: u32 };
const state_flavor = 6;
const basic_flavor = 3;

const Program = struct { from: u64, end: u64, slide: u64 };

var head: *samples.Head = undefined;
var words: [*]u64 = undefined;
var letters: [*]u8 = undefined;
var program: Program = undefined;

export const start linksection("__DATA,__mod_init_func") = &begin;

fn begin() callconv(.c) void {
    const path = c.getenv(samples.variable) orelse return;
    // A program that this one starts is not the one to measure.
    defer for ([_][*:0]const u8{ samples.variable, "DYLD_INSERT_LIBRARIES" }) |set| {
        _ = unsetenv(set);
    };
    program = findProgram() orelse return;
    const file = c.open(path, .{ .ACCMODE = .RDWR });
    if (file < 0) return;
    const map = c.mmap(null, samples.file_size, .{ .READ = true, .WRITE = true }, .{ .TYPE = .SHARED }, file, 0);
    if (map == c.MAP_FAILED) return;
    const bytes: [*]align(16384) u8 = @ptrCast(@alignCast(map));
    head = @ptrCast(bytes);
    words = @ptrCast(@alignCast(bytes + @sizeOf(samples.Head)));
    letters = bytes + @sizeOf(samples.Head) + 8 * samples.words_max;
    var id: ?*anyopaque = null;
    if (pthread_create(&id, null, &watch, null) == 0) head.magic = samples.magic;
}

/// The text of the program itself. It is not the first image once a library is inserted.
fn findProgram() ?Program {
    for (0..c._dyld_image_count()) |i| {
        const image = c._dyld_get_image_header(@intCast(i)) orelse continue;
        const header: *const macho.mach_header_64 = @ptrCast(@alignCast(image));
        if (header.filetype != macho.MH_EXECUTE) continue;
        const slide = c._dyld_get_image_vmaddr_slide(@intCast(i));
        const bytes: [*]const u8 = @ptrCast(header);
        var at: usize = @sizeOf(macho.mach_header_64);
        for (0..header.ncmds) |_| {
            const command: *align(1) const macho.segment_command_64 = @ptrCast(bytes + at);
            if (command.cmd == .SEGMENT_64 and mem.eql(u8, mem.sliceTo(&command.segname, 0), "__TEXT")) {
                const from = command.vmaddr + slide;
                return .{ .from = from, .end = from + command.vmsize, .slide = slide };
            }
            at += command.cmdsize;
        }
    }
    return null;
}

fn watch(_: ?*anyopaque) callconv(.c) ?*anyopaque {
    const me = mach_thread_self();
    var random: u32 = 1;
    // Until the program ends.
    while (true) {
        // Not in step with anything that the program repeats.
        random = random *% 1664525 +% 1013904223;
        const wait: c.timespec = .{ .sec = 0, .nsec = period_ns / 2 + (random >> 8) % period_ns };
        _ = c.nanosleep(&wait, null);
        var threads: [*]c.mach_port_t = undefined;
        var count: u32 = 0;
        if (c.task_threads(c.mach_task_self(), &threads, &count) != 0) continue;
        for (threads[0..count]) |thread| {
            if (thread != me) look(thread);
            _ = c.mach_port_deallocate(c.mach_task_self(), thread);
        }
        _ = c.vm_deallocate(c.mach_task_self(), @intFromPtr(threads), count * @sizeOf(c.mach_port_t));
    }
}

fn look(thread: c.mach_port_t) void {
    var info: c.thread_basic_info = undefined;
    var info_count: u32 = @sizeOf(c.thread_basic_info) / 4;
    if (c.thread_info(thread, basic_flavor, @ptrCast(&info), &info_count) != 0) return;
    if (info.run_state != running) return;
    const owner = pthread_from_mach_thread_np(thread);
    const top = if (owner) |id| pthread_get_stackaddr_np(id) else 0;
    const bottom = if (owner) |id| top - pthread_get_stacksize_np(id) else 0;
    var state: State = undefined;
    var state_count: u32 = @sizeOf(State) / 4;
    var callers: [samples.frames_max]u64 = undefined;
    var depth: usize = 0;
    // Until it goes on, nothing here may take a lock that it can hold.
    if (thread_suspend(thread) != 0) return;
    const known = c.thread_get_state(thread, state_flavor, @ptrCast(&state), &state_count) == 0;
    if (known) {
        var frame = state.fp;
        while (depth < callers.len and frame >= bottom and frame >= state.sp and frame + 16 <= top and frame % 8 == 0) {
            const pair: *const [2]u64 = @ptrFromInt(frame);
            callers[depth] = pair[1];
            depth += 1;
            if (pair[0] <= frame) break;
            frame = pair[0];
        }
    }
    _ = c.thread_resume(thread);
    if (!known) return;
    keep(state, callers[0..depth]);
}

fn keep(state: State, callers: []u64) void {
    const used = head.words;
    if (used + 3 + callers.len > samples.words_max) {
        head.lost += 1;
        return;
    }
    const to = words[used..][0 .. 3 + callers.len];
    to[0] = callers.len;
    to[1] = plain(state.pc);
    to[2] = plain(state.lr);
    for (to[3..], callers) |*word, caller| word.* = plain(caller);
    @atomicStore(u64, &head.words, used + to.len, .release);
}

fn plain(given: u64) u64 {
    // Without a signature of the pointer.
    const addr = given & 0x7fff_ffff_ffff;
    if (addr >= program.from and addr < program.end) return addr - program.slide;
    var info: c.dl_info = undefined;
    if (addr == 0 or c.dladdr(@ptrFromInt(addr), &info) == 0) return samples.outside;
    const function = @intFromPtr(info.saddr orelse return samples.outside);
    name(function, info.sname orelse return samples.outside);
    return samples.outside | function;
}

var seen: [4096]u64 = @splat(0);

/// Written once for each function, as long as the table has room.
fn name(function: u64, text: [*:0]const u8) void {
    var at = (function >> 2) *% 0x9e3779b97f4a7c15 >> 52;
    for (0..seen.len) |_| {
        if (seen[at] == function) return;
        if (seen[at] == 0) break;
        at = (at + 1) % seen.len;
    } else return;
    const letters_in = mem.span(text);
    const used = head.letters;
    if (used + 9 + letters_in.len > samples.letters_max) return;
    seen[at] = function;
    mem.writeInt(u64, letters[used..][0..8], samples.outside | function, .little);
    @memcpy(letters[used + 8 ..][0..letters_in.len], letters_in);
    letters[used + 8 + letters_in.len] = 0;
    @atomicStore(u64, &head.letters, used + 9 + letters_in.len, .release);
}
