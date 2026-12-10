fn make_buf(n: usize) -> &mut [u64] using (alloc: &mut MbBumpAlloc) {
    let buf: &mut [u64] = alloc.alloc_u64(n);
    let mut i: usize = 0;
    while i < buf.len() {
        let k: u64 = (i as u64) + 1u64;
        buf[i] = k * k;
        i += 1;
    }
    buf
}

fn sum_slice(xs: &[u64]) -> u64 {
    let mut total: u64 = 0u64;
    let mut i: usize = 0;
    while i < xs.len() {
        total += xs[i];
        i += 1;
    }
    total
}

fn sum_squares(n: usize) -> u64 using (alloc: &mut MbBumpAlloc) {
    let buf: &mut [u64] = make_buf(n);
    sum_slice(buf)
}

fn main() {
    let mut alloc: MbBumpAlloc = MbBumpAlloc::new();
    let s5: u64 = sum_squares(5);
    let s6: u64 = sum_squares(6);
    let bytes: usize = alloc.used();
    alloc.free();
    println!("s5 = {}, s6 = {}, used = {}", s5, s6, bytes);
}
