// In isolation idx is the same lossless widening as blaze_int::idx.
mod blaze_int {
    pub const fn idx(x: u32) -> usize {
        x as usize
    }
}

mod bit_col;

fn main() {
    let mut words = [0u64; 4096];
    for i in 0..4096 {
        words[i] = i as u64 + 1;
    }
    let mut sum = 0usize;
    let mut rounds = 100000;
    while rounds > 0 {
        rounds -= 1;
        words[0] ^= 1;
        sum += bit_col::bit_count_ones_in(&words, 4096 * 64);
    }
    println!("{}", sum);
}
