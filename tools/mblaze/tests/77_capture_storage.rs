use core::cell::Cell;
struct State { count: Cell<u32> }
struct Queue { len: usize }
impl Queue {
    fn enqueue(&mut self) { self.len += 1; }
}
fn visit(mut f: impl FnMut()) { f(); }
fn maybe_visit(run: bool, f: impl FnOnce()) { if run { f(); } }

fn main() {
    let state = State { count: Cell::new(0u32) };
    visit(|| state.count.set(1u32));
    assert_eq!(state.count.get(), 1u32);
    let mut marker = Marker { armed: true };
    maybe_visit(false, || assert!(marker.armed));
    marker.armed = false;
    let mut queue = Queue { len: 0 };
    let mut slots = [0u32; 2];
    visit(|| {
        queue.enqueue();
        slots[0] = 3;
        visit(|| queue.enqueue());
    });
    assert_eq!(queue.len, 2usize);
    assert_eq!(slots[0], 3u32);
}

struct Marker { armed: bool }
impl Drop for Marker {
    fn drop(&mut self) { assert!(!self.armed); }
}
