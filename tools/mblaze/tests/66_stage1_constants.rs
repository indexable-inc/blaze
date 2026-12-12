use core::cell::RefCell;

struct Shelf { slots: [Option<u32>; 3] }
impl Shelf {
    const fn new() -> Self { Shelf { slots: [const { None }; 3] } }
}

thread_local! {
    static SHELF: RefCell<Shelf> = const { RefCell::new(Shelf::new()) };
}

const fn fits(n: u64) -> bool { n <= i32::MAX as u64 }
const FITS: bool = fits(2000);
const ALIGNED: usize = 13usize.next_multiple_of(8);
const EXACT: usize = 16usize.next_multiple_of(8);

fn main() {
    assert!(FITS);
    assert_eq!(ALIGNED, 16usize);
    assert_eq!(EXACT, 16usize);
    SHELF.with(|s| assert!(s.borrow().slots[2].is_none()));
    let mut backwards = "aé中".char_indices().rev();
    assert_eq!(backwards.next().unwrap().0, 3usize);
    assert_eq!(backwards.next().unwrap().0, 1usize);
}
