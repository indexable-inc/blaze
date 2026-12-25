//! What a check asked of the stages above it: the value of a constant, which code generation evaluates, and what a
//! suspended coroutine holds, which its graph says. A file of checked bodies or graphs keeps the questions with their
//! answers. A compiler that differs in those stages only asks them again, and where all answers are the same, so is
//! everything in the file. Nobody knows which body asked: the answer can have come through any other.
const std = @import("std");
const ty = @import("ty.zig");
const query = @import("query.zig");
const Def = @import("../ids.zig").Def;
const Term = ty.Term;
const IdMap = @import("../map.zig").Map;
const A = std.mem.Allocator;

pub const Ask = struct {
    /// `written`: `args` is `no_args`, and the constant may still be one that waits for some.
    what: What,
    def: Def,
    args: Term = .no_args,
    /// Of `left`: whose body asked. Its bounds say which impl is meant.
    owner: Def = .none,
    outcome: Outcome,
    /// `no_args` where the outcome is no value.
    value: Term = .no_args,

    pub const What = enum(u8) { written, applied, held, left };
    pub const Outcome = enum(u8) { value, open, fault };

    pub fn constant(what: What, d: Def, args: Term, answer: query.Answer) ?Ask {
        return switch (answer) {
            .value => |t| .{ .what = what, .def = d, .args = args, .outcome = .value, .value = t },
            .open => .{ .what = what, .def = d, .args = args, .outcome = .open },
            .fault => .{ .what = what, .def = d, .args = args, .outcome = .fault },
            // What met a cycle is not kept.
            .cycle => null,
        };
    }
};

/// Of one database. Under its `lock`.
pub const Asked = struct {
    list: std.ArrayList(Ask) = .empty,
    at: IdMap(Question, u32) = .empty,
    /// An answer or an argument that no other program can name, or two answers to one question. No file can be made.
    unsound: bool = false,

    /// `written` and `applied` without arguments are one.
    const Question = struct { def: Def, args: Term, owner: Def, held: u32 };

    pub fn note(db: anytype, x: Ask) A.Error!void {
        db.lock.lock();
        defer db.lock.unlock();
        const s: *Asked = &db.asked;
        if (x.args.isLocal() or x.value.isLocal()) s.unsound = true;
        const slot = try s.at.getOrPut(db.a, .{
            .def = x.def,
            .args = x.args,
            .owner = x.owner,
            .held = @intFromBool(x.what == .held),
        });
        if (slot.found_existing) {
            const old = s.list.items[slot.value_ptr.*];
            if (old.outcome != x.outcome or old.value != x.value) s.unsound = true;
            return;
        }
        slot.value_ptr.* = @intCast(s.list.items.len);
        // The slot stays after an error, and then no program goes on.
        try s.list.append(db.a, x);
    }

    /// All that `db` and what lies below it asked. Null where no file can be made.
    pub fn all(db: anytype, a: A) A.Error!?[]Ask {
        var out: std.ArrayList(Ask) = .empty;
        var next: ?@TypeOf(db) = db;
        while (next) |x| : (next = x.base) {
            x.lock.lock();
            defer x.lock.unlock();
            if (x.asked.unsound) return null;
            try out.appendSlice(a, x.asked.list.items);
        }
        return out.items;
    }
};
