//! tinytemplate = "=1.2.1"
//! serde_json = "=1.0.157"
use serde_json::json; use tinytemplate::TinyTemplate;
fn main() { let mut t = TinyTemplate::new(); t.add_template("a", "Hi {name}! {{ for x in xs }}{{ if @first }}[{{ else }}, {{ endif }}{x.v}{{ if @last }}]{{ endif }}{{ endfor }} {{ with o as p }}{p.q | up}{{ endwith }} \\{").unwrap(); t.add_formatter("up", |v, o| { o.push_str(&v.as_str().unwrap().to_uppercase()); Ok(()) }); println!("{}", t.render("a", &json!({"name": "<b>", "xs": [{"v": 1}, {"v": 2.5}], "o": {"q": "z"}})).unwrap()); println!("{:?} {:?}", t.render("a", &json!({})).map_err(|e| e.to_string()), t.add_template("b", "{{ if x }}").map_err(|e| e.to_string())); }
