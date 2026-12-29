//! What `&raw const` and `&raw mut` can take the address of. Every row was run through the pinned rustc.
const Table = @import("../solve.zig").Table;

test "rust.body a raw address is that of a name or of what a pointer leads to" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"index\"] trait Ix<I>{type Output:?Z; fn index(&self,i:I)->&Self::Output;}" ++
            " struct V([u8;1]); impl Ix<usize> for V{type Output=u8; fn index(&self,i:usize)->&u8{loop{}}}" ++
            " #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;}" ++
            " struct R{v:V} impl D for R{type Target=V; fn deref(&self)->&V{loop{}}}" ++
            " fn v()->V{loop{}} fn r()->R{loop{}} fn lent()->&'static V{loop{}}" ++
            " const C:u8=0; const W:V=V([0]); static A:u8=0; static P:(u8,)=(0,); trait N{const X:u8;}",
    };
    const none = .invalid_raw_place;
    t.row("fn f(){let _=&raw const 1;}", none);
    t.row("fn f(){let _=&raw mut 1;}", none);
    t.row("fn f(){let _=&raw const v();}", none);
    t.row("fn f(x:u8){let _=&raw const {x};}", none);
    t.row("fn f(){let _=&raw const C;}", none);
    t.row("fn f<T:N>(){let _=&raw const T::X;}", none);
    t.row("fn f(){let _=&raw const v;}", none);
    t.row("fn f(){let _=&raw const [] as *const str;}", none);
    // A part of a temporary ends with it, also where a method finds the part.
    t.row("fn f(){let _=&raw const (1,2).0;}", none);
    t.row("fn f(){let _=&raw const [1][0];}", none);
    t.row("fn f(){let _=&raw const v()[0];}", none);
    t.row("fn f(){let _=&raw mut v().0;}", none);
    t.row("fn f(){let _=&raw const W[0];}", none);
    t.row("fn f(){let _=&raw const (v(),1).0[0];}", none);
    t.row("fn f(){let _=&raw const r().v;}", none);
    // A name, or a pointer on the way.
    t.row("fn f(x:u8){let _=&raw const x;}", null);
    t.row("fn f(){let _=&raw const A;}", null);
    t.row("fn f(){let _=&raw const P.0;}", null);
    t.row("fn f(x:V){let _=&raw const x[0];}", null);
    t.row("fn f(){let _=&raw const *&1;}", null);
    t.row("fn f(){let _=&raw const (&(1,2)).0;}", null);
    t.row("fn f(){let _=&raw const (&[1])[0];}", null);
    t.row("fn f(){let _=&raw const (&([1],2)).0[0];}", null);
    t.row("fn f(){let _=&raw const lent()[0];}", null);
    t.row("fn f(){let _=&raw const r()[0];}", null);
    t.row("fn f(){let _=&raw const r().0;}", null);
    // What has no address of its own cannot be assigned either.
    t.row("fn f(){C=1;}", .invalid_place);
    t.row("fn f(){C+=1;}", .invalid_changed_place);
    t.row("fn f(){unsafe{M=1; M+=1; let _=&raw mut M;}} static mut M:u8=0;", null);
    // A constant of a type is a pattern there.
    t.row("fn f(){H::N=();} struct H; impl H{const N:()=();}", null);
    try t.end();
}
