#[derive(Clone, Copy)]
struct Alloc<'a> { id: &'a u32 }

trait Score {
    fn score(&self, n: u32) -> u32 using alloc: Alloc<'_>, scale: u32;
    fn pair(&self, input: [u32; 2]) -> [u32; 2] using alloc: Alloc<'_>, weights: [u32; 2];
    fn doubled(&self, n: u32) -> u32 using (scale: u32, alloc: Alloc<'_>) {
        self.score(n) * 2u32
    }
}

struct Offset { base: u32 }

trait Scaled<T = u32> {
    fn scale(&self) -> u32 using factor: T;
}
impl Scaled for Offset {
    fn scale(&self) -> u32 using factor: u32 { self.base * factor }
}
fn scaled(s: &dyn Scaled) -> u32 using factor: u32 { s.scale() }

impl Score for Offset {
    fn score(&self, n: u32) -> u32 using alloc: Alloc<'_>, scale: u32 {
        self.base + n * scale + *alloc.id
    }
    fn pair(&self, input: [u32; 2]) -> [u32; 2] using alloc: Alloc<'_>, weights: [u32; 2] {
        [self.base + input[0] * weights[1], *alloc.id + input[1] * weights[0]]
    }
}

fn dynamic(s: &dyn Score) -> u32 using (scale: u32, alloc: Alloc<'_>) {
    // The vtable thunk forwards result storage before self. Distinct inputs
    // expose any exchange of the ordinary and hidden array parameters.
    let using weights = [3u32, 7u32];
    let pair = s.pair([5u32, 9u32]);
    assert_eq!(pair[0], 37u32);
    assert_eq!(pair[1], 38u32);
    s.score(5u32)
}

fn generic<T: Score>(s: &T) -> u32 using alloc: Alloc<'_>, scale: u32 {
    let direct = <T as Score>::score(s, 5u32);
    direct + s.doubled(5u32)
}

struct Ticket<T> { value: T }

fn infer<T: Copy>() -> T using ticket: &Ticket<T> { ticket.value }

fn recurse<T: Copy>(n: u32) -> T using ticket: &Ticket<T> {
    if n == 0u32 { ticket.value } else { recurse::<T>(n - 1u32) }
}

fn weighted(n: u32) -> [u32; 2] using weights: [u32; 2] {
    [n * weights[0], n * weights[1]]
}

fn pointer() -> fn(u32, [u32; 2]) -> [u32; 2] { weighted }

fn array_calls() {
    let using weights = [3u32, 7u32];
    let direct = weighted(2u32);
    let raw = pointer();
    let indirect = raw(5u32, [11u32, 13u32]);
    let mut callback = Some(raw);
    let Some(borrowed) = callback.as_mut() else { panic!("missing callback") };
    let through_mut = borrowed(2u32, [3u32, 4u32]);
    let shared = &borrowed;
    let through_shared = shared(3u32, [7u32, 8u32]);
    let forward = |n: u32| using weights: [u32; 2] { weighted(n) };
    let via_closure = forward(4u32);
    assert_eq!(direct[0], 6u32);
    assert_eq!(indirect[0], 55u32);
    assert_eq!(indirect[1], 65u32);
    assert_eq!(through_mut[0], 6u32);
    assert_eq!(through_shared[1], 24u32);
    assert_eq!(via_closure[1], 28u32);
}

fn main() {
    array_calls();
    let id = 11u32;
    let using alloc = Alloc { id: &id };
    let using scale = 3u32;
    let s = Offset { base: 2u32 };
    assert_eq!(generic(&s), 84u32);
    assert_eq!(dynamic(&s), 28u32);
    with factor = scale { assert_eq!(scaled(&s), 6u32); }
    let a = Ticket { value: 37u8 };
    let b = Ticket { value: 10000000001u64 };
    with ticket = &a {
        let inferred = infer();
        assert_eq!(inferred, 37u8);
        assert_eq!(recurse::<u8>(3u32), 37u8);
        with ticket = &b {
            assert_eq!(recurse::<u64>(2u32), 10000000001u64);
        }
        assert_eq!(recurse::<u8>(1u32), 37u8);
    }
}
