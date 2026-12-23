//! lockfree-object-pool = "=0.1.6"
use lockfree_object_pool::LinearObjectPool;

fn main() {
    let pool = LinearObjectPool::new(Vec::<u8>::new, Vec::clear);
    let mut first = pool.pull();
    first.extend_from_slice(b"held");
    {
        let mut second = pool.pull();
        second.push(42);
        println!("{:?} {:?}", first.as_slice(), second.as_slice());
    }
    let next = pool.pull();
    println!("{:?} {}", first.as_slice(), next.is_empty());
}
