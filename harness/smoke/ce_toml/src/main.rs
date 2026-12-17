//! Parses a Cargo manifest (blaze's, 9.6 KB) 10 times with basic-toml at run time and, with the
//! feature `const`, in a constant too, which the program checks against what it computes.

use serde_json::Value;

const MANIFEST: &str = include_str!("../manifest.toml");

fn entries(value: &Value) -> usize {
    match value {
        Value::Object(map) => map.len() + map.values().map(entries).sum::<usize>(),
        Value::Array(items) => items.len() + items.iter().map(entries).sum::<usize>(),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => 0,
    }
}

fn parse() -> Result<usize, basic_toml::Error> {
    let mut total = 0;
    for _ in 0..10 {
        let value = basic_toml::from_str::<Value>(MANIFEST)?;
        total += entries(&value);
    }
    Ok(total)
}

#[cfg(feature = "const")]
const AT_COMPILE_TIME: Option<usize> = match parse() {
    Ok(total) => Some(total),
    Err(_) => None,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let at_run_time = parse()?;
    #[cfg(feature = "const")]
    assert_eq!(AT_COMPILE_TIME, Some(at_run_time), "the constant is not what the program computes");
    assert!(at_run_time > 0, "the manifest did not parse");
    println!("parsed 10 manifests: {at_run_time} entries");
    Ok(())
}
