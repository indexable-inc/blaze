//! stringprep = "=0.1.5"
fn main() { for s in ["I\u{ad}X", "user", "USER", "\u{aa}", "\u{2168}", "\u{7}", "\u{627}1", "\u{627}1\u{628}"] { println!("{:?} {:?} {:?}", stringprep::saslprep(s).map_err(|e| e.to_string()), stringprep::nameprep(s).map_err(|e| e.to_string()), stringprep::nodeprep(s).is_ok()); } }
