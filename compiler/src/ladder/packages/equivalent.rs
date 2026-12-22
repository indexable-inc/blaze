//! equivalent = "=1.0.3"
use equivalent::{Comparable, Equivalent};
struct Id(u32);
struct Row { id: u32, size: i32 }
impl Equivalent<Row> for Id { fn equivalent(&self, row: &Row) -> bool { self.0 == row.id } }
fn size<Q: ?Sized + Equivalent<Row>>(q: &Q, rows: &[Row]) -> Option<i32> { rows.iter().find(|r| q.equivalent(r)).map(|r| r.size) }
fn same<Q: ?Sized + Equivalent<K>, K: ?Sized>(q: &Q, k: &K) -> bool { q.equivalent(k) }
fn main() {
    let rows = [Row { id: 4, size: 10 }, Row { id: 9, size: 254 }];
    println!("{:?} {:?} {:?}", size(&Id(4), &rows), size(&Id(9), &rows), size(&Id(5), &rows));
    println!("{} {} {} {}", same(&7, &8), same("key", "key"), same("key", "kez"), same("key", &"key".to_string()));
    println!("{:?} {:?}", "b".compare(&"a".to_string()), 3.compare(&3));
}
