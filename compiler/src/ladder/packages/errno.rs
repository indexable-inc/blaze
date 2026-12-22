//! errno = "=0.3.15"
use errno::{Errno, errno, set_errno};
fn main() { for n in [1, 2, 13, 22, 9999] { set_errno(Errno(n)); let e = errno(); println!("{} {e} {e:?} {:?}", e.0, std::io::Error::from(e).kind()); } println!("{}", i32::from(Errno(4)) + 1); }
