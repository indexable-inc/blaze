//! smol_str = "=0.3.7"
use smol_str::{format_smolstr, SmolStr, SmolStrBuilder, StrExt, ToSmolStr};
fn main() {
    for t in ["", "short", "exactly twenty-three by", "twenty-four bytes long..", "\n\n\n      ", "a much longer string that lives on the heap"] { let s = SmolStr::new(t); println!("{s:?} {} {} {}", s.is_heap_allocated(), s.len(), s.clone() == t); println!("{:?} {:?}", s.to_uppercase_smolstr(), s.replace_smolstr("e", "3")); }
    let mut b = SmolStrBuilder::new(); for i in 0..9 { b.push_str("ab"); b.push(char::from(b'0' + i)); } println!("{} {:?}", b.finish(), format_smolstr!("{}-{:?}", 1, "x")); println!("{:?} {:?}", 3.5.to_smolstr(), ["b", "a"].map(SmolStr::new).iter().max()); println!("{} {:?}", std::mem::size_of::<SmolStr>(), String::from(SmolStr::new_static("st")));
}
