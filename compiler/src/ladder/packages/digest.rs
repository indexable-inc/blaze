//! digest = { version = "=0.11.3", features = ["alloc"] }
use digest::{Digest, FixedOutput, HashMarker, Output, OutputSizeUser, Reset, Update, consts::U4};
#[derive(Clone, Default)] struct Sum(u32);
impl HashMarker for Sum {} impl OutputSizeUser for Sum { type OutputSize = U4; } impl Reset for Sum { fn reset(&mut self) { self.0 = 0 } }
impl Update for Sum { fn update(&mut self, d: &[u8]) { for b in d { self.0 = self.0.rotate_left(5) ^ *b as u32 } } } impl FixedOutput for Sum { fn finalize_into(self, o: &mut Output<Self>) { o.copy_from_slice(&self.0.to_be_bytes()) } } impl digest::FixedOutputReset for Sum { fn finalize_into_reset(&mut self, o: &mut Output<Self>) { o.copy_from_slice(&self.0.to_be_bytes()); self.0 = 0 } }
fn of<D: Digest>(parts: &[&str]) -> Vec<u8> { let mut d = D::new(); for p in parts { d.update(p) } d.finalize().to_vec() }
fn main() { println!("{:?} {:?} {}", of::<Sum>(&["ab", "c"]), of::<Sum>(&["abc"]), <Sum as Digest>::output_size()); let mut s = Sum::new_with_prefix("x"); Digest::update(&mut s, b"y"); println!("{:?} {:?}", s.finalize_reset(), s.finalize()); println!("{:?}", <Sum as Digest>::digest("hello")); }
