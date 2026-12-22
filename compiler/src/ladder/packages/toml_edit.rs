//! toml_edit = "=0.25.22"
use toml_edit::*;
fn main() {
    let t = "# top\ntitle = \"T\\u00e9\" # c\nn = 0xf_f\nf = [1.5, -inf, 1e3,\n  nan]\nd = 1979-05-27T07:32:00.5-07:00\nl = 07:32:00\nm = '''\nraw\\n'''\ni.j.k = true\n\n[a.b]\nx = {p = 1, q = 'z'}\n[[arr]]\nv = 1\n[[arr]]\nv = 2\n";
    let mut d = t.parse::<DocumentMut>().unwrap();
    println!("{d}"); println!("{:?} {:?} {:?} {:?}", d["title"].as_str(), d["n"].as_integer(), d["f"][0].as_float(), d["d"].as_datetime().map(|d| d.to_string()));
    println!("{:?} {:?}", d["i"]["j"]["k"].as_bool(), d["arr"][1]["v"].as_integer());
    d["a"]["b"]["x"]["r"] = value(3.0); d["new"]["tab"] = value("q\"uo\nte"); d["f"].as_array_mut().unwrap().push(9); d.remove("m"); d["arr"][0]["w"] = value(Array::from_iter([1, 2])); d["z"] = Item::Table(Table::new()); d["z"]["e"] = value(false);
    println!("{d}"); println!("{:?}", d.iter().map(|(k, v)| (k, v.type_name())).collect::<Vec<_>>());
    for b in ["a = ", "a = 1\na = 2", "[t\n", "x = 0xfg", "s = \"\\q\"", "d = 2020-13-01", "k = 1 2", "= 1", "a = 1_", "a.b = 1\n[a]\nc = 1"] { println!("{}", b.parse::<DocumentMut>().map(|d| d.to_string()).unwrap_or_else(|e| format!("{e} {:?}", e.span()))); }
    println!("{:?} {:?}", "\"a b\".c".parse::<Value>().is_err(), Key::parse("a.\"b c\".d").unwrap().iter().map(|k| k.get().to_owned()).collect::<Vec<_>>());
}
