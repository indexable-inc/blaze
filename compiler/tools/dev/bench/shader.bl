fn main() {
    let inputs = ["", "fn main() {}\n", "struct Color {\n    value: f32,\n}\n", "// RGB\nfn shade() {\n    return;\n}"];
    let mut sum = 0u64;
    for i in 0usize..2000000 {
        let k = i & 3;
        sum += (count_newlines(inputs[k]) as u64) << k;
    }
    println!("{}", sum);
}
