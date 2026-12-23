//! rust_decimal = { version = "=1.43.0", default-features = false, features = ["std"] }
use rust_decimal::Decimal;

fn main() {
    let tax = Decimal::new(825, 4);
    for text in ["19.95", "0.005", "0.015", "-1.225", "1.2.3"] {
        match text.parse::<Decimal>() {
            Ok(amount) => {
                let total = amount + amount * tax;
                let restored = Decimal::deserialize(total.serialize());
                println!("{} {} {}", amount.round_dp(2), total.round_dp(2), restored == total);
            }
            Err(_) => println!("invalid {text}"),
        }
    }
    println!(
        "{:?} {:?}",
        Decimal::MAX.checked_add(Decimal::ONE),
        Decimal::ONE.checked_div(Decimal::ZERO)
    );
}
