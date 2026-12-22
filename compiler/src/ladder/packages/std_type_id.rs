use std::any::{Any, TypeId};
fn main() {
    println!("{}", TypeId::of::<for<'a> fn(&'a u8, &'static u8)>() == TypeId::of::<for<'a> fn(&'static u8, &'a u8)>());
    println!("{}", TypeId::of::<for<'a, 'b> fn(&'a u8, &'b u8, &'a u8)>() == TypeId::of::<for<'a, 'b> fn(&'a u8, &'b u8, &'b u8)>());
    println!("{}", TypeId::of::<for<'a, 'b> fn(&'a u8, &'b u8)>() == TypeId::of::<for<'b, 'a> fn(&'a u8, &'b u8)>());
    println!("{}", TypeId::of::<dyn for<'a> Fn(&'a u8, &'static u8)>() == TypeId::of::<dyn for<'a> Fn(&'static u8, &'a u8)>());
    println!("{}", TypeId::of::<fn(for<'a> fn(&'a u8))>() == TypeId::of::<for<'a> fn(fn(&'a u8))>());
    println!("{}", TypeId::of::<for<'a> fn(&'a u8) -> &'a u8>() == TypeId::of::<for<'a> fn(&'a u8) -> &'static u8>());
    let f: for<'a> fn(&'a u8, &'static u8) = |_, _| (); let b: Box<dyn Any> = Box::new(f);
    println!("{}", b.downcast_ref::<for<'a> fn(&'static u8, &'a u8)>().is_some());
    println!("{}", b.downcast_ref::<for<'a> fn(&'a u8, &'static u8)>().is_some());
}
