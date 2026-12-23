const linear = @import("linear.zig");

const owner =
    \\struct Owner { resource: Token }
    \\impl D for Owner {
    \\    #[blaze::consumes]
    \\    fn drop(&mut self) { self.resource.0 = 0; }
    \\}
    \\fn make() -> Owner { Owner { resource: open() } }
    \\
;

test "rust.ext_effects linear library owner ends its fields on scope exit and replacement" {
    try linear.run(&.{
        .{ null, "struct Buffer<A> { t: Token, a: A } impl<A> D for Buffer<A> { #[blaze::consumes] fn drop(&mut self) { self.t.0 = 0; } }", "let _b = Some(Buffer { t: open(), a: 1i32 }); 0" },
        .{ null, owner, "let mut a = make(); a = make(); a.resource.0" },
        .{ null, owner ++ "fn set(p: &mut Owner) { *p = make(); }", "let mut a = make(); set(&mut a); 0" },
        .{ null, owner ++ "enum Tree { Empty, Full(Owner) } fn replace(p: &mut Tree) { *p = Tree::Empty; }", "let mut t = Tree::Full(make()); replace(&mut t); 0" },
        .{ null, owner ++ "fn build(b: bool) -> Result<Owner, i32> { let a = make(); if b { return Err(1); } Ok(a) }", "let _pair = (build(true), build(false)); 0" },
        .{ "linear_overwrite", owner, "let mut a = make(); a.resource = open(); 0" },
        .{ "linear_overwrite", owner ++ "fn replace(p: &mut Owner) { p.resource = open(); }", "0" },
        .{ "linear_drop", owner, "let _pair = (make(), open()); 0" },
    }, false);
}

test "rust.ext_effects linear library destructor must own exactly the promised teardown" {
    try linear.run(&.{
        .{ "linear_drop", "struct Bad(Token); impl D for Bad { fn drop(&mut self) {} }", "let _b = Bad(open()); 0" },
        .{ "linear_drop", "#[blaze::linear] struct Bad(Token); impl D for Bad { #[blaze::consumes] fn drop(&mut self) {} }", "let _b = Bad(open()); 0" },
        .{ "unhandled", "struct Bad(E); impl D for Bad { #[blaze::consumes] fn drop(&mut self) {} }", "let _b = Bad(E::Lost); 0" },
        .{ "linear_drop", "struct Bad<T>(T); impl<T> D for Bad<T> { #[blaze::consumes] fn drop(&mut self) {} }", "let _b = Bad(open()); 0" },
        .{ "linear_drop", owner ++ "#[blaze::drop_with] trait With<C> { fn end(self, c: C); } struct Ctx<T>(T); impl<T> With<Ctx<T>> for Owner { fn end(self, c: Ctx<T>) {} }", "let _b = make(); 0" },
    }, false);
}

test "rust.ext_effects linear library cleanup runs once on replacement and question mark" {
    try @import("programs.zig").expectSourceIn(.rust2024,
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait D { fn release(&mut self); }
        \\#[lang="drop_glue"] unsafe fn drop_glue<T>(_: &mut T) {}
        \\enum Route { #[lang="Continue"] Value(i32), #[lang="Break"] Stop(i32) }
        \\#[lang="branch"] fn split(x:i32)->Route { if x == 0 { Route::Stop(x) } else { Route::Value(x) } }
        \\#[lang="from_residual"] fn failure(x:i32)->i32 { x }
        \\#[blaze::linear] struct Handle(i32);
        \\struct Allocation { handle: Handle, log: *mut i32 }
        \\impl D for Allocation {
        \\    #[blaze::consumes]
        \\    fn release(&mut self) { unsafe { *self.log = *self.log * 10 + self.handle.0; } }
        \\}
        \\fn work(p: *mut i32, x: i32) -> i32 {
        \\    let mut a = Allocation { handle: Handle(1), log: p };
        \\    a = Allocation { handle: Handle(2), log: p };
        \\    let y = x?;
        \\    a = Allocation { handle: Handle(3), log: p };
        \\    y
        \\}
        \\fn f() -> i32 { let mut n = 0; work(&mut n as *mut i32, 0); work(&mut n as *mut i32, 1); n }
    , 12123);
}
