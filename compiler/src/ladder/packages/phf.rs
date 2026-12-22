//! phf = { version = "=0.14.0", default-features = false }
//! phf_shared = "=0.14.0"
//! phf_generator = "=0.14.0"
fn main() { let keys = ["red", "green", "blue", "cyan", "grey"]; let s = phf_generator::generate_hash(&keys); let entries: &'static [(&'static str, usize)] = Box::leak(s.map.iter().map(|&i| (keys[i], i)).collect()); let m = phf::Map { key: s.key, disps: Box::leak(s.disps.into_boxed_slice()), entries }; println!("{} {:?} {:?} {}", m.len(), m.get("blue"), m.get("pink"), m.contains_key("grey")); println!("{:?}", m.entries().collect::<Vec<_>>()); println!("{:?}", m.get_entry("red")); }
