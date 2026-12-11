use core::mem::MaybeUninit;

fn main() -> i32 {
    let mut slot = MaybeUninit::<[u8; 3]>::uninit();
    let value = slot.write([4u8, 8, 15]);
    if value[0] == 4 && value[2] == 15 { 0 } else { 1 }
}
