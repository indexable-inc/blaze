//! `Box<T>` to `Box<dyn Trait>` and every other `CoerceUnsized` struct: the same fields,
//! with the one pointer among them made wide.
const ty = @import("../types/ty.zig");
const g = @import("../flow/graph.zig");
const code = @import("../code/lower.zig");
const places = @import("../code/places.zig");
const T = ty.Ty;
const Rewrite = @import("intrinsics.zig").Rewrite;
const records = @import("../code/records.zig");

pub fn structs(queue: anytype, r: *Rewrite, depth: u32) !void {
    for (r.blocks) |*block| {
        const range = block.statements;
        const found = for (try code.range(g.Statement, r.b.statements, range)) |stmt| {
            if (cast(r.ts, stmt) != null) break true;
        } else false;
        if (!found) continue;
        try r.start();
        block.statements = .{ .start = @intCast(r.statements.items.len), .len = 0 };
        for (range.start..range.start + range.len) |i| {
            const stmt = r.statements.items[i];
            const from = r.statements.items.len;
            if (cast(r.ts, stmt)) |c| {
                const value = try r.home(block, c.value);
                try fields(queue, r, block, stmt.assign.place, c.ty, value, try r.typeOf(.{ .move = value }), depth);
            } else try r.push(block, stmt);
            @memset(r.origins.items[from..], r.origins.items[i]);
        }
    }
}

fn cast(ts: ty.Types, stmt: g.Statement) ?@FieldType(g.Rvalue, "cast") {
    if (stmt != .assign or stmt.assign.value != .cast) return null;
    const c = stmt.assign.value.cast;
    return if (c.kind == .unsize and ts.tag(c.ty) == .adt) c else null;
}

fn fields(queue: anytype, r: *Rewrite, block: *g.BlockInfo, dest: g.Place, to: T, src: g.Place, from: T, depth: u32) anyerror!void {
    const ts = r.ts;
    if (from == to) {
        if (to != T.unit) try r.push(block, .{ .assign = .{ .place = dest, .value = .{ .use = .{ .move = src } } } });
        return;
    }
    switch (ts.get(to)) {
        .ref, .ptr => {
            try queue.dispatch.vtable(queue, try places.pointee(ts, from), try places.pointee(ts, to), depth);
            try r.push(block, .{ .assign = .{ .place = dest, .value = .{ .cast = .{ .kind = .unsize, .value = .{ .move = src }, .ty = to } } } });
        },
        .pattern => |p| {
            if (ts.tag(from) != .pattern) return error.InvalidUnsize;
            const thin = ts.get(from).pattern.ty;
            const narrow = try r.temporary(block, thin, try r.transmute(queue, .{ .move = src }, thin));
            const wide = try r.temporary(block, p.ty, null);
            try fields(queue, r, block, wide, p.ty, narrow, thin, depth);
            try r.push(block, .{ .assign = .{ .place = dest, .value = try r.transmute(queue, .{ .move = wide }, to) } });
        },
        .adt => |x| {
            if (ts.tag(from) != .adt or ts.get(from).adt.def != x.def) return error.InvalidUnsize;
            const old = try records.lookup(&queue.records, from);
            const new = try records.lookup(&queue.records, to);
            if (new.enumeration != null or new.overlay or old.fields.len != new.fields.len) return error.InvalidUnsize;
            // A marker of the pointee changes its type and has nothing to move.
            if (new.info.size == 0) return;
            for (old.fields, new.fields, 0..) |a, b, i| {
                const part = try r.extend(dest, &.{.{ .field = .{ .index = @intCast(i), .ty = b } }});
                const whole = try r.extend(src, &.{.{ .field = .{ .index = @intCast(i), .ty = a } }});
                try fields(queue, r, block, part, b, whole, a, depth);
            }
        },
        else => return error.InvalidUnsize,
    }
}

test "rust.mono boxed objects run, end and measure what their vtable names" {
    const items = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} #[lang=\"unsize\"] trait Unsize<T:PointeeSized>:PointeeSized{} #[lang=\"coerce_unsized\"] trait CoerceUnsized<T>{} " ++
        "#[lang=\"manually_drop\"] struct M<T>(T); #[lang=\"drop_glue\"] unsafe fn glue<T:PointeeSized>(_:&mut T){} #[lang=\"phantom_data\"] struct Phantom<T:PointeeSized>; " ++
        "#[rustc_intrinsic] unsafe fn size_of_val<T:PointeeSized>(p:*const T)->usize; #[rustc_intrinsic] unsafe fn align_of_val<T:PointeeSized>(p:*const T)->usize; " ++
        "impl<T:PointeeSized> Copy for *mut T{} impl<T:PointeeSized> Copy for *const T{} " ++
        "struct Unique<T:PointeeSized>{p:*mut T,mark:Phantom<T>} impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Unique<U>> for Unique<T>{} " ++
        "#[lang=\"owned_box\"] struct Box<T:PointeeSized>(Unique<T>,*mut i32); impl<T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<Box<U>> for Box<T>{} " ++
        "impl<T:PointeeSized> Drop for Box<T>{fn drop(&mut self){unsafe{*self.1=*self.1*10+9;}}} " ++
        "struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} " ++
        "trait Show{fn show(&self)->i32;} impl Show for D{fn show(&self)->i32{self.1+3}} impl Show for i32{fn show(&self)->i32{*self}} " ++
        "trait Once{fn once(self)->i32;} impl Once for D{fn once(self)->i32{self.1+3}} #[repr(align(32))] struct Wide(u8,i32); impl Show for Wide{fn show(&self)->i32{self.1}} struct Tail<T:?Sized>{head:u16,rest:T} fn f()->i32{let mut n=0; go(&mut n); n} ";
    inline for (.{
        // The object is called, its contents end through the vtable, then the box ends.
        .{ "fn go(l:*mut i32){let mut d=D(l,4); let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); let v=b.0.p; unsafe{*l=(*v).show();}}", 7494 },
        // Nothing to run for the contents.
        .{ "fn go(l:*mut i32){let mut d:i32=5; let b:Box<dyn Show>=Box(Unique{p:&mut d,mark:Phantom},l); unsafe{*l=(*b).show();}}", 59 },
        // The call takes the contents and ends them, and what is left of the box ends after it.
        .{ "fn go(l:*mut i32){let mut d=M(D(l,4)); let b:Box<dyn Once>=Box(Unique{p:&mut d.0,mark:Phantom},l); let v=(*b).once(); unsafe{*l=*l*100+v;}}", 4079 },
        .{ "fn go(l:*mut i32){let mut d=Wide(1,2); let v:*mut dyn Show=&mut d; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 3232 },
        .{ "fn go(l:*mut i32){let t=Tail{head:1,rest:Wide(1,2)}; let v:&Tail<dyn Show>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 6432 },
        .{ "fn go(l:*mut i32){let t=Tail{head:1,rest:[1u8,2,3]}; let v:&Tail<[u8]>=&t; unsafe{*l=(size_of_val(v)*100+align_of_val(v)) as i32;}}", 602 },
    }) |row| try @import("../code/dispatch.zig").expectSource(items ++ row[0], row[1]);
}
