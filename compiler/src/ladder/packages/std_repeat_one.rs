struct D(u32);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); self.0 = 0; } }
fn next(s: String) -> String { println!("next {s}"); s + "!" }
fn main() {
    let mut arr = [D(42); 1];
    unsafe { std::ptr::drop_in_place(&raw mut arr) };
    println!("{}", arr[0].0);
    println!("{:?}", [next("a".to_string()); 1]);
    println!("{:?}", [next(next("b".to_string())); 0]);
    println!("{:?}", [[Some(next("c".to_string())); 1]; 1]);
}
