//! erased-serde = "=0.4.12"
//! serde_core = "=1.0.230"
use erased_serde::{Deserializer, Serialize};
fn main() { let v: Vec<Box<dyn Serialize>> = vec![Box::new(5u8), Box::new("x"), Box::new(vec![1.5, 2.0]), Box::new(Some((1, 'c')))]; println!("{}", v.len()); let mut d = serde_core::de::value::U32Deserializer::<serde_core::de::value::Error>::new(7); let mut e: Box<dyn Deserializer> = Box::new(<dyn Deserializer>::erase(d2())); println!("{:?}", erased_serde::deserialize::<String>(&mut e).map_err(|e| e.to_string())); let _ = &mut d; } fn d2() -> serde_core::de::value::StrDeserializer<'static, serde_core::de::value::Error> { serde_core::de::IntoDeserializer::into_deserializer("hey") }
