//! phf_generator = "=0.14.0"
fn main() { let k: Vec<String> = (0..50).map(|i| format!("key{i}")).collect(); let s = phf_generator::generate_hash(&k); println!("{:x} {:?} {:?}", s.key, s.disps, s.map); let mut m = s.map.clone(); m.sort(); println!("{}", m == (0..50).collect::<Vec<_>>()); }
