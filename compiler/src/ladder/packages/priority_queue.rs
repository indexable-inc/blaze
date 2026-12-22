//! priority-queue = "=2.7.0"
use priority_queue::{DoublePriorityQueue, PriorityQueue};
fn main() {
    let mut q = PriorityQueue::new(); for i in 0..40u32 { q.push(i, i * 17 % 41); } println!("{:?}", q.peek()); println!("{:?} {:?} {:?}", q.push(3, 100), q.push_increase(3, 50), q.change_priority(&9, 101)); println!("{:?}", q.remove(&20)); q.change_priority_by(&5, |p| *p += 200); println!("{:?} {:?}", q.pop(), q.get_priority(&3)); println!("{} {:?}", q.len(), q.clone().into_sorted_vec()); q.retain(|i, _| i % 4 == 0); println!("{:?}", q.into_sorted_iter().collect::<Vec<_>>());
    let mut d: DoublePriorityQueue<&str, i32> = [("a", 5), ("b", 1), ("c", 9), ("d", 3)].into_iter().collect(); println!("{:?}", d.peek_min()); println!("{:?}", d.pop_max()); println!("{:?}", d.push("b", 7)); println!("{:?}", d.into_ascending_sorted_vec());
}
