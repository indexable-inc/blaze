const linear = @import("linear.zig");

test "rust.ext_effects a permission marker names a right without owning it" {
    try linear.run(&.{
        .{ null, "struct Dir<P>(Owns<fn() -> P>); fn narrow(d: Dir<Token>) {}", "0" },
        .{ "linear_drop", "struct Dir<P>(Owns<P>); fn narrow(d: Dir<Token>) {}", "0" },
        .{ "linear_drop", "struct File<P>(P); fn leave(f: File<Token>) {}", "0" },
    }, false);
}

test "rust.ext_effects reserve task slots last and consume the joined batch" {
    const batch =
        \\struct Slots(Owns<Token>);
        \\fn build(reserved: Result<Slots, i32>) -> Result<Slots, i32> {
        \\    let Ok(open) = reserved else { return Err(1); };
        \\    Ok(open)
        \\}
        \\struct Run { open: Slots }
        \\impl Run { #[blaze::consumes] fn join(self) {} }
        \\
    ;
    try linear.run(&.{
        .{ null, batch ++ "fn finish(open: Slots) { Run { open }.join(); }", "0" },
        .{ "linear_drop", batch ++ "fn finish(open: Slots) { let run = Run { open }; }", "0" },
        .{ "linear_drop", batch ++ "fn fail(open: Slots) -> Result<Slots, i32> { Err(1) }", "0" },
    }, false);
}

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
        .{
            null,
            "struct Buffer<A> { t: Token, a: A } impl<A> D for Buffer<A> { #[blaze::consumes] fn drop(&mut self) { self.t.0 = 0; } }",
            "let _b = Some(Buffer { t: open(), a: 1i32 }); 0",
        },
        .{ null, owner, "let mut a = make(); a = make(); a.resource.0" },
        .{ null, owner ++ "fn set(p: &mut Owner) { *p = make(); }", "let mut a = make(); set(&mut a); 0" },
        // A signature names the owner by what its trait calls it.
        .{
            null,
            owner ++
                "trait In { type Out; fn out(self) -> Self::Out; } struct Io; impl In for Io { type Out = Owner; fn out(self) -> Self::Out { Owner { resource: open() } } }",
            "let _o = Io.out(); 0",
        },
        .{
            null,
            "trait In { type Out; fn out(self) -> Self::Out; } struct Io; impl In for Io { type Out = Token; fn out(self) -> Self::Out { open() } }",
            "consume(Io.out()); 0",
        },
        .{
            "linear_drop",
            "trait In { type Out; fn out(self) -> Self::Out; } struct Io; impl In for Io { type Out = Token; fn out(self) -> Self::Out { open() } }",
            "let _t = Io.out(); 0",
        },
        // To look at which variant it is takes nothing over.
        .{
            null,
            "enum Slot { Empty, Full(Token) } impl D for Slot { #[blaze::consumes] fn drop(&mut self) { if let Slot::Full(t) = self { t.0 = 0; } } }",
            "let _s = Slot::Full(open()); 0",
        },
        .{
            null,
            owner ++ "enum Tree { Empty, Full(Owner) } fn replace(p: &mut Tree) { *p = Tree::Empty; }",
            "let mut t = Tree::Full(make()); replace(&mut t); 0",
        },
        .{
            null,
            owner ++ "fn build(b: bool) -> Result<Owner, i32> { let a = make(); if b { return Err(1); } Ok(a) }",
            "let _pair = (build(true), build(false)); 0",
        },
        .{ "linear_overwrite", owner, "let mut a = make(); a.resource = open(); 0" },
        .{ "linear_overwrite", owner ++ "fn replace(p: &mut Owner) { p.resource = open(); }", "0" },
        .{ "linear_drop", owner, "let _pair = (make(), open()); 0" },
    }, false);
}

test "rust.ext_effects linear library destructor must own exactly the promised teardown" {
    try linear.run(&.{
        .{ "linear_drop", "struct Bad(Token); impl D for Bad { fn drop(&mut self) {} }", "let _b = Bad(open()); 0" },
        .{
            "linear_drop",
            "#[blaze::linear] struct Bad(Token); impl D for Bad { #[blaze::consumes] fn drop(&mut self) {} }",
            "let _b = Bad(open()); 0",
        },
        .{
            "unhandled",
            "struct Bad(E); impl D for Bad { #[blaze::consumes] fn drop(&mut self) {} }",
            "let _b = Bad(E::Lost); 0",
        },
        .{
            "linear_drop",
            "struct Bad<T>(T); impl<T> D for Bad<T> { #[blaze::consumes] fn drop(&mut self) {} }",
            "let _b = Bad(open()); 0",
        },
        .{
            "linear_drop",
            owner ++
                "#[blaze::drop_with] trait With<C> { fn end(self, c: C); } struct Ctx<T>(T); impl<T> With<Ctx<T>> for Owner { fn end(self, c: Ctx<T>) {} }",
            "let _b = make(); 0",
        },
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

test "rust.ext_effects discarded closure arguments keep the obligations of the error" {
    try linear.run(&.{
        .{ null, owner ++ "enum Done { Exited(Owner), Failed }", "let _map = |_: Result<Done, i32>| 1; 0" },
        .{ null, "", "let _map = |_: i32| 1; 0" },
        .{ "linear_drop", "", "let _map = |_: Token| 1; 0" },
        .{ "unhandled", "", "let _map = |_: E| 1; 0" },
        .{ null, "", "let _map = |e: E| match e { E::Lost => 0, E::Busy(n) => n }; 0" },
    }, false);
}

test "rust.ext_effects releasing a buffer also requires ending its marked request" {
    const request = "#[blaze::linear] struct Request { buf: Token, at: i32 }";
    try linear.run(&.{
        .{ null, request ++ "fn discard(r: Request) { let Request { buf, at: _ } = r; consume(buf); }", "0" },
        .{ "linear_drop", request ++ "fn discard(r: Request) { let Request { buf, .. } = r; consume(buf); }", "0" },
        .{ "linear_drop", request ++ "fn discard(r: Request) { let Request { buf: _, at: _ } = r; }", "0" },
    }, false);
}

const alias_context =
    \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx: C); }
    \\struct Heap(i32);
    \\impl With<&Heap> for Token { fn end(self, _h: &Heap) { consume(self); } }
    \\
;

test "rust.ext_effects an alias of the allocator leaves one teardown context" {
    try linear.run(&.{
        .{
            null,
            alias_context ++ "fn rank(output: &Heap) { let ranks = { let alloc = output; Token(alloc.0) }; }",
            "0",
        },
    }, false);
    try @import("../flow/drops/audit.zig").expect(.{ .drop_with = 1 });
}

test "rust.ext_effects allocator aliases share one teardown context" {
    try linear.run(&.{
        .{ null, alias_context ++ "fn rank(output: &Heap) { let alloc = output; let ranks = Token(alloc.0); }", "0" },
        .{
            "linear_context",
            alias_context ++ "fn rank(output: &Heap, other: &Heap) { let alloc = output; let ranks = Token(alloc.0); }",
            "0",
        },
    }, false);
    try @import("../flow/drops/audit.zig").expect(.{ .drop_with = 1 });
}

/// A wrapper of this test, with nothing that the compiler knows it by.
const carrier =
    \\struct Carry<T> { #[blaze::consumes] value: T, n: i32 }
    \\fn carry<T>(value: T) -> Carry<T> { Carry { value, n: 1 } }
    \\impl<T> Carry<T> {
    \\    unsafe fn take(slot: &mut Carry<T>) -> T { loop {} }
    \\    unsafe fn copy(slot: &Carry<T>) -> T { loop {} }
    \\    unsafe fn leave(slot: &mut Carry<T>) {}
    \\    unsafe fn look(slot: &Carry<T>) -> i32 { slot.n }
    \\    fn touch(slot: &mut Carry<T>) {}
    \\}
    \\
;

test "rust.ext_effects a field that consumes is owed until unsafe code takes it out" {
    try linear.run(&.{
        .{ "linear_drop", carrier, "let c = carry(open()); c.n" },
        .{ null, carrier, "let c = carry(1i32); c.n" },
        .{
            "linear_drop",
            "enum Slot<T> { Empty, Full(#[blaze::consumes] T) }",
            "let mut s = Slot::Full(open()); s = Slot::Empty; 0",
        },
        .{ "linear_drop", carrier, "let mut c = carry(open()); c.value = open(); 0" },
        .{
            "linear_drop",
            "struct Two { #[blaze::consumes] a: Token, b: Token }",
            "let t = Two { a: open(), b: open() }; consume(t.a); 0",
        },
        // Moved out, it is owed as before.
        .{ null, carrier, "let c = carry(open()); consume(c.value); 0" },
        .{ "linear_drop", carrier, "let c = carry(open()); let _t = c.value; 0" },
        // Taken through a borrow, by a call whose author vouches for it.
        .{ null, carrier, "let mut c = carry(open()); let t = unsafe { Carry::take(&mut c) }; consume(t); 0" },
        .{ null, carrier, "let c = carry(open()); let t = unsafe { Carry::copy(&c) }; consume(t); 0" },
        .{ null, carrier, "let mut c = carry(open()); unsafe { Carry::leave(&mut c) }; 0" },
        .{ "linear_drop", carrier, "let mut c = carry(open()); let _t = unsafe { Carry::take(&mut c) }; 0" },
        .{ "linear_drop", carrier, "let c = carry(open()); unsafe { Carry::look(&c) }" },
        .{ "linear_drop", carrier, "let mut c = carry(open()); Carry::touch(&mut c); 0" },
        .{
            "linear_drop",
            carrier ++ "fn some(b: bool) { let mut c = carry(open()); if b { unsafe { Carry::leave(&mut c) }; } }",
            "some(true); 0",
        },
        // Only a field that says so. A borrow of a linear value alone lets nobody end it.
        .{ "linear_drop", "unsafe fn leave<T>(slot: &mut T) {}", "let mut t = open(); unsafe { leave(&mut t) }; 0" },
        .{
            "linear_drop",
            "struct Plain<T> { value: T } unsafe fn leave<T>(slot: &mut T) {}",
            "let mut p = Plain { value: open() }; unsafe { leave(&mut p) }; 0",
        },
    }, false);
}

test "rust.ext_effects an owner takes over what a field carries, and its drop must end it" {
    const guard = "struct Held { inner: Carry<Token> }\n";
    const drops =
        "impl D for Held { fn drop(&mut self) { let t = unsafe { Carry::take(&mut self.inner) }; consume(t); } }";
    try linear.run(&.{
        .{ null, carrier ++ guard ++ drops, "let _h = Held { inner: carry(open()) }; 0" },
        .{ null, carrier ++ guard ++ drops, "let mut h = Some(Held { inner: carry(open()) }); h = None; 0" },
        // A second name for the borrow changes nothing.
        .{
            null,
            carrier ++
                guard ++
                "impl D for Held { fn drop(&mut self) { let slot = &mut self.inner; let t = unsafe { Carry::take(slot) }; consume(t); } }",
            "let _h = Held { inner: carry(open()) }; 0",
        },
        .{ "linear_drop", carrier ++ guard ++ "impl D for Held { fn drop(&mut self) {} }", "0" },
        .{
            "linear_drop",
            carrier ++
                guard ++
                "impl D for Held { fn drop(&mut self) { let _t = unsafe { Carry::take(&mut self.inner) }; } }",
            "0",
        },
        .{
            "linear_drop",
            carrier ++
                guard ++
                "impl D for Held { fn drop(&mut self) { if self.inner.n == 0 { return; } let t = unsafe { Carry::take(&mut self.inner) }; consume(t); } }",
            "0",
        },
        .{ "linear_drop", carrier ++ guard, "let _h = Held { inner: carry(open()) }; 0" },
        // The marker of ownership beside the field speaks of the same value.
        .{
            null,
            carrier ++
                "struct Known { inner: Carry<Token>, owns: Owns<Token> } impl D for Known { fn drop(&mut self) { let t = unsafe { Carry::take(&mut self.inner) }; consume(t); } }",
            "let _k = Known { inner: carry(open()), owns: Owns }; 0",
        },
        .{
            "linear_drop",
            carrier ++
                "struct Known { inner: Carry<Token>, owns: Owns<Wrap> } impl D for Known { fn drop(&mut self) { let t = unsafe { Carry::take(&mut self.inner) }; consume(t); } }",
            "let _k = Known { inner: carry(open()), owns: Owns }; 0",
        },
        // It takes over nothing else.
        .{
            "linear_drop",
            carrier ++
                "struct Both { inner: Carry<Token>, t: Token } impl D for Both { fn drop(&mut self) { let t = unsafe { Carry::take(&mut self.inner) }; consume(t); } }",
            "let _b = Both { inner: carry(open()), t: open() }; 0",
        },
    }, false);
}

test "rust.ext_effects a generic owner's drop is judged in each instance" {
    const guard =
        "struct Guarded<T> { inner: Carry<T>, n: i32 } fn guard<T>(value: T) -> Guarded<T> { Guarded { inner: carry(value), n: 0 } }\n";
    try linear.run(&.{
        .{ "linear_drop", carrier ++ "fn forget<T>(x: T) { let _ = carry(x); }", "forget(open()); 0" },
        .{ null, carrier ++ "fn forget<T>(x: T) { let _ = carry(x); }", "forget(1i32); 0" },
        .{ null, carrier ++ guard ++ "impl<T> D for Guarded<T> { fn drop(&mut self) {} }", "let g = guard(1i32); g.n" },
        .{
            "linear_drop",
            carrier ++ guard ++ "impl<T> D for Guarded<T> { fn drop(&mut self) {} }",
            "let g = guard(open()); g.n",
        },
        .{
            null,
            carrier ++
                guard ++
                "impl<T> D for Guarded<T> { fn drop(&mut self) { unsafe { Carry::leave(&mut self.inner) } } }",
            "let g = guard(open()); g.n",
        },
    }, true);
}
