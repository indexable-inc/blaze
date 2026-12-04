//! 2040 proof-carrying verification showcase: inline refinement types, inline `#[blaze::synthesize]`
//! CEGIS spec-to-code synthesis, proof-carrying `#[blaze::proof(P)] unsafe`, and constant-time
//! 2-safety `#[blaze::secret]` non-interference, all certified in-process via Blaze's CDCL+LRAT
//! kernel and `BLAZE-PCC-V1`.
//! expect: accept
#![feature(blaze_verify)]

fn half_2040(x: u32 where x % 2 == 0) -> (r: u32 where r * 2 == x) {
    x / 2
}

#[blaze::synthesize]
fn max_2040(x: u8, y: u8) -> (r: u8 where r >= x && r >= y && (r == x || r == y)) {
    todo!()
}

fn checked_idx(i: u32 where i < 16) -> u32 {
    #[blaze::proof(i < 16)]
    unsafe {
        i
    }
}

fn ct_mask(pub_bit: u32, #[blaze::secret] secret: u32) -> u32 {
    if (pub_bit & 1) == 0 {
        secret
    } else {
        secret ^ 1
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = half_2040(84);
    let b = checked_idx(3);
    let c = ct_mask(1, 7);
    (a + b + c) as i32
}
