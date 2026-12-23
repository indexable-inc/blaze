//! uint = "=0.10.2"
uint::construct_uint! {
    pub struct U256(4);
}

fn main() {
    let a = U256::from(u128::MAX) + U256::one();
    let b = U256::from_dec_str("18446744073709551617").unwrap();
    let product = a * b;
    println!(
        "{} {} {}",
        product,
        product / b,
        product % (b + U256::one())
    );
    println!(
        "{}",
        U256::from_big_endian(&product.to_big_endian()) == product
    );
    println!("{:?}", U256::MAX.overflowing_add(U256::one()));
}
