//! static_assertions = "=1.1.0"
use static_assertions::*;
const_assert!(3 > 2); const_assert_eq!(std::mem::size_of::<u64>(), 8); assert_impl_all!(String: Send, Sync, Clone); assert_not_impl_any!(std::rc::Rc<u8>: Send, Copy); assert_eq_size!([u8; 4], u32); assert_type_eq_all!(u8, u8); assert_obj_safe!(std::fmt::Debug); assert_eq_align!(u32, f32);
fn main() { println!("ok {}", std::mem::size_of::<(u8, u32)>()); }
