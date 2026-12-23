#[test]
fn construct_object() {
    let value = serde_json::json!({"a": 1});
    assert_eq!(value["a"], 1);
}

#[test]
fn serialize_object() {
    let text = serde_json::to_string(&serde_json::json!({"a": 1})).unwrap();
    assert_eq!(text, r#"{"a":1}"#);
}
