fn main() {
    let inputs = ["HEAD", "refs/heads/main", "refs//bad", "refs/tags/v2.1.0", "refs/heads/..", "refs/heads/feature/log", "refs/heads/bad name", "refs/.hidden"];
    let mut sum = 0u64;
    for i in 0usize..2000000 {
        let k = i & 7;
        if ref_name_safe(inputs[k]) { sum += 1u64 << k; }
    }
    println!("{}", sum);
}
