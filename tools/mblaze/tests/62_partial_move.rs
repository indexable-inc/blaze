struct Tracker { count: *mut u32 }

impl Drop for Tracker {
    fn drop(&mut self) {
        unsafe { *self.count += 1; }
    }
}

struct Pair { a: Tracker, b: Tracker }
struct Nested { pair: Pair }

fn branch(take_a: bool) {
    let mut a = 0u32;
    let mut b = 0u32;
    {
        let pair = Pair { a: Tracker { count: &mut a as *mut u32 }, b: Tracker { count: &mut b as *mut u32 } };
        _ = pair.b;
        if take_a {
            let x = pair.a;
            core::mem::drop(x);
            assert_eq!(a, 1u32);
        } else {
            assert_eq!(a, 0u32);
        }
        assert_eq!(b, 0u32);
    }
    assert_eq!(a, 1u32);
    assert_eq!(b, 1u32);
}

fn main() {
    branch(true);
    branch(false);
    let mut a = 0u32;
    let mut b = 0u32;
    {
        let pair = Pair { a: Tracker { count: &mut a as *mut u32 }, b: Tracker { count: &mut b as *mut u32 } };
        let x = pair.a;
        core::mem::drop(x);
        assert_eq!(a, 1u32);
        assert_eq!(b, 0u32);
    }
    assert_eq!(a, 1u32);
    assert_eq!(b, 1u32);
    let mut c = 0u32;
    {
        let mut n = Nested {
            pair: Pair { a: Tracker { count: &mut a as *mut u32 }, b: Tracker { count: &mut b as *mut u32 } }
        };
        let x = n.pair.a;
        n.pair.a = Tracker { count: &mut c as *mut u32 };
        assert_eq!(a, 1u32);
        core::mem::drop(x);
        assert_eq!(a, 2u32);
        assert_eq!(c, 0u32);
    }
    assert_eq!(a, 2u32);
    assert_eq!(b, 2u32);
    assert_eq!(c, 1u32);
    {
        let mut pair = Pair { a: Tracker { count: &mut a as *mut u32 }, b: Tracker { count: &mut b as *mut u32 } };
        let x = pair.a;
        (pair.a, pair.b) = (x, Tracker { count: &mut c as *mut u32 });
        assert_eq!(a, 2u32);
        assert_eq!(b, 3u32);
    }
    assert_eq!(a, 3u32);
    assert_eq!(b, 3u32);
    assert_eq!(c, 2u32);
}
