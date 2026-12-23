pub const KEYS: &str = env!("JSON5_KEYS");

#[test]
fn parser_ran_in_build_script() {
    assert_eq!(KEYS, "2");
}
