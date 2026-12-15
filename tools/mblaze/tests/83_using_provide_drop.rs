use core::cell::Cell;

#[blaze::provide]
trait Provide<'a, C> {
    fn provide(&'a self) -> C;
}

#[derive(Clone, Copy)]
struct Alloc<'a> { drops: &'a Cell<u32> }
struct Arena { drops: Cell<u32> }

impl<'a> Provide<'a, Alloc<'a>> for Arena {
    fn provide(&'a self) -> Alloc<'a> { Alloc { drops: &self.drops } }
}

impl<'a> Provide<'a, u32> for Arena {
    fn provide(&'a self) -> u32 { self.drops.get() }
}

#[blaze::drop_with]
trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

#[blaze::linear]
struct Token { id: u32 }
impl Token {
    fn inspect(&self) { assert_eq!(self.id, 9u32); }
    fn finish(self) using alloc: Alloc<'_> { assert_eq!(self.id, 8u32); }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        alloc.drops.set(alloc.drops.get() * 10u32 + self.id);
    }
}

impl<'a> DropWith<Alloc<'a>> for Token {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

fn count() -> u32 using alloc: Alloc<'_> { alloc.drops.get() }

fn early(token: Token) -> u32 using alloc: Alloc<'_> {
    let local = Token { id: 1u32 };
    return count();
}

fn propagate(value: Option<u32>) -> Option<u32> using alloc: Alloc<'_> {
    let local = Token { id: 3u32 };
    let n = value?;
    Some(n)
}

fn exits() using alloc: Alloc<'_> {
    assert_eq!(early(Token { id: 2u32 }), 0u32);
    assert_eq!(count(), 12u32);
    assert!(propagate(None).is_none());
    assert_eq!(count(), 123u32);
    let mut n = 4u32;
    loop {
        let local = Token { id: n };
        if n == 4u32 {
            n += 1u32;
            continue;
        }
        break;
    }
    assert_eq!(count(), 12345u32);
    {
        let (a, b) = (Token { id: 7u32 }, Token { id: 6u32 });
    }
    assert_eq!(count(), 1234567u32);
    let t = Token { id: 8u32 };
    t.finish();
    assert_eq!(count(), 12345678u32);
    Token { id: 9u32 }.inspect();
    assert_eq!(count(), 123456789u32);
}

fn check(other: &Arena) using alloc: Alloc<'_> {
    assert_eq!(count(), 21u32);
    with alloc = other {
        assert_eq!(count(), 0u32);
        let t = Token { id: 3u32 };
        t.free();
        assert_eq!(count(), 3u32);
    }
    assert_eq!(count(), 21u32);
}

fn main() {
    let audit = Arena { drops: Cell::new(0u32) };
    with alloc = &audit { exits() }
    let outer = Arena { drops: Cell::new(0u32) };
    let inner = Arena { drops: Cell::new(0u32) };
    with alloc: Alloc<'_> = outer.provide() {
        let first = Token { id: 1u32 };
        let second = Token { id: 2u32 };
        assert_eq!(count(), 0u32);
    }
    let using alloc = &outer;
    check(&inner);
    {
        let using n: u32 = outer.provide();
        assert_eq!(n, 21u32);
    }
    assert_eq!(inner.drops.get(), 3u32);
    {
        let using alloc: Alloc<'_> = &inner;
        assert_eq!(alloc.drops.get(), 3u32);
        assert_eq!(count(), 3u32);
    }
    let last = Token { id: 4u32 };
    let cx: Alloc<'_> = outer.provide();
    last.drop_with(cx);
    assert_eq!(count(), 214u32);
    let release = || {
        let token = Token { id: 5u32 };
    };
    release();
    assert_eq!(count(), 2145u32);
    {
        let _ = Token { id: 6u32 };
        Token { id: 7u32 };
        assert_eq!(count(), 214567u32);
        let mut t = Token { id: 8u32 };
        let _ = t;
        assert_eq!(count(), 214567u32);
        t = Token { id: 9u32 };
        assert_eq!(count(), 2145678u32);
        drop(t);
    }
    assert_eq!(count(), 21456789u32);
}
