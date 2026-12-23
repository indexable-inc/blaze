use std::ops::Deref;
struct W<T> { value: T }
impl<T> Deref for W<T> { type Target = T; fn deref(&self) -> &T { &self.value } }
fn call(f: impl Fn(usize)) { f(0); f(1) }
fn par<T, F: Fn(usize) -> T>(v: &mut [Option<T>], task: F) {
    let ptr = W { value: v.as_mut_ptr() };
    call(move |index| unsafe { ptr.add(index).write(Some(task(index))); });
}
fn main() {
    let mut v = [None, None]; par(&mut v, |i| i * 7); println!("{v:?}");
    let w = W { value: -3i32 }; call(|_| println!("{}", w.abs())); println!("{}", w.value);
    let r = std::rc::Rc::new(4i32); call(move |i| println!("{}", r.pow(i as u32)));
}
