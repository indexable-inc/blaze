use core::cmp::Ordering;
use core::mem::DropGuard;

mod sync {
    pub struct DropGuard<T, F> {
        token: T,
        rollback: F,
    }

    impl<T, F> DropGuard<T, F> {
        pub fn new(token: T, rollback: F) -> Self {
            Self { token, rollback }
        }

        pub fn dismiss(self) -> (T, F) {
            (self.token, self.rollback)
        }
    }
}

enum Flags {
    Mode { signed: bool },
}

trait CopyBytes {
    fn copy_bytes(&self) -> [u8; 3];
    fn into_bytes(self) -> [u8; 3];
}

impl CopyBytes for [u8; 3] {
    fn copy_bytes(&self) -> [u8; 3] {
        *self
    }

    fn into_bytes(self) -> [u8; 3] {
        self
    }
}

fn shadows() {
    let _guard = DropGuard::new(1u8, |n| assert_eq!(n, 1u8));
    let _guard = DropGuard::new(2u8, |n| assert_eq!(n, 2u8));
    let _guard = DropGuard::new(3u8, |n| assert_eq!(n, 3u8));
}

struct Capture<'a> {
    drops: &'a mut u32,
    expected: u8,
}

impl<'a> Drop for Capture<'a> {
    fn drop(&mut self) {
        *self.drops += 1;
    }
}

fn dismiss_owned(drops: &mut u32) {
    let owned = Capture { drops, expected: 3u8 };
    let guard = DropGuard::new(7u8, move |n| assert_eq!(n, owned.expected));
    let value = DropGuard::dismiss(guard);
    assert_eq!(value, 7u8);
}

fn record(count: &mut u32) {
    *count += 1;
}

fn unit_guard(count: &mut u32) {
    {
        let _guard = DropGuard::new((), |()| record(count));
    }
    assert_eq!(*count, 1u32);
    let guard = DropGuard::new(record(count), |()| record(count));
    let () = DropGuard::dismiss(guard);
}

fn explicit_operator_len(byte: u8, mut at: usize) -> usize {
    let explicit = match byte {
        b'>' => Some((true, 2)),
        b'=' => Some((false, 1)),
        _ => None,
    };
    match explicit {
        Some((_, len)) => {
            at += len;
        }
        None => {}
    }
    at
}

fn ordering_predicates(order: Ordering, expected: [bool; 6]) {
    assert_eq!(order.is_eq(), expected[0]);
    assert_eq!(order.is_ne(), expected[1]);
    assert_eq!(order.is_lt(), expected[2]);
    assert_eq!(order.is_le(), expected[3]);
    assert_eq!(order.is_gt(), expected[4]);
    assert_eq!(order.is_ge(), expected[5]);
}

fn main() {
    shadows();
    let guard = sync::DropGuard::new(5u32, 7u8);
    let (token, rollback) = sync::DropGuard::dismiss(guard);
    assert_eq!(token, 5u32);
    assert_eq!(rollback, 7u8);
    let mut drops = 0u32;
    dismiss_owned(&mut drops);
    assert_eq!(drops, 1u32);
    let mut count = 0u32;
    unit_guard(&mut count);
    assert_eq!(count, 2u32);
    let flags = Flags::Mode { signed: true };
    match flags {
        Flags::Mode { signed } => assert!(signed),
    }

    let bytes = [11u8, 22u8, 33u8];
    let copied = bytes.copy_bytes();
    assert!(bytes.into_bytes() == copied);
    assert_eq!(copied[0], 11u8);
    assert_eq!(copied[1], 22u8);
    assert_eq!(copied[2], 33u8);

    assert_eq!(explicit_operator_len(b'>', 5usize), 7usize);
    assert_eq!(explicit_operator_len(b'=', 5usize), 6usize);
    assert_eq!(explicit_operator_len(b'x', 5usize), 5usize);

    ordering_predicates(Ordering::Less, [false, true, true, true, false, false]);
    ordering_predicates(Ordering::Equal, [true, false, false, true, false, true]);
    ordering_predicates(Ordering::Greater, [false, true, false, false, true, true]);
}
