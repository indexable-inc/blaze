//! serde_json = "=1.0.145"
use serde_json::{Value, json};
const TEXT: &str = r#"{"name":"Zoë","n":[1,-2,3.5,1e3,18446744073709551615],"ok":true,"none":null,"deep":{"a":{"b":["x\ny","\u00e9\ud83d\ude00"]}}}"#;
fn main() {
    let v: Value = serde_json::from_str(TEXT).unwrap();
    println!("{v}\n{}", serde_json::to_string_pretty(&v).unwrap());
    println!("{} {:?} {:?}", v["n"][3], v["deep"]["a"]["b"][1].as_str(), v.pointer("/deep/a/b/0"));
    println!("{}", v["n"].as_array().unwrap().iter().filter_map(Value::as_f64).sum::<f64>());
    let mut w = json!({"b": 1, "a": [true, null, {"k": 2.5}]});
    w["c"] = json!("new");
    println!("{w} {}", w == serde_json::from_str::<Value>(&w.to_string()).unwrap());
    for bad in ["{", "[1,]", "{\"a\" 1}", "nul", "\"\\q\"", "01"] { println!("{}", serde_json::from_str::<Value>(bad).unwrap_err()); }
}
