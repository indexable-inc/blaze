//! serde = { version = "=1.0.230", features = ["derive"] }
//! serde_json = "=1.0.157"
//! toml = "=0.8.23"
//! thiserror = "=2.0.21"
//! anyhow = "=1.0.105"
//! strum = { version = "=0.27.2", features = ["derive"] }
//! derive_more = { version = "=2.1.1", features = ["full"] }
use {anyhow::Context, serde::{Deserialize, Serialize}, std::collections::BTreeMap, strum::{EnumString, IntoEnumIterator}};
#[derive(Serialize, Deserialize, Debug, PartialEq, Clone, Default)] #[serde(rename_all = "camelCase", deny_unknown_fields)] struct Config { the_name: String, #[serde(default = "seven")] count: u8, #[serde(skip_serializing_if = "Option::is_none")] note: Option<String>, #[serde(default)] table: BTreeMap<String, Shape>, #[serde(with = "text")] #[serde(default)] ratio: f32 }
#[derive(Serialize, Deserialize, Debug, PartialEq, Clone)] #[serde(tag = "kind", rename_all = "snake_case")] enum Shape { RoundOne { r: f64 }, Box { w: i8, h: i8 }, Empty }
#[derive(Serialize, Deserialize, Debug)] #[serde(untagged)] enum Any<'a> { N(i64), F(f64), #[serde(borrow)] S(&'a str), L(Vec<Any<'a>>), P { x: u8, y: Option<u8> } }
fn seven() -> u8 { 7 }
mod text { use serde::{Deserialize, Deserializer, Serializer, de::Error}; pub fn serialize<S: Serializer>(x: &f32, s: S) -> Result<S::Ok, S::Error> { s.collect_str(x) } pub fn deserialize<'d, D: Deserializer<'d>>(d: D) -> Result<f32, D::Error> { String::deserialize(d)?.parse().map_err(D::Error::custom) } }
#[derive(thiserror::Error, Debug)] enum Fault { #[error("bad {0:?} at {at}", at = .1 + 1)] Bad(char, usize), #[error("number")] Number(#[from] std::num::ParseIntError), #[error(transparent)] Other(#[from] anyhow::Error) }
#[derive(strum::EnumIter, strum::Display, EnumString, strum::IntoStaticStr, Debug, Clone, Copy, PartialEq)] #[strum(serialize_all = "kebab-case")] enum Mode { FastPath, #[strum(serialize = "slow", to_string = "sloow")] Slow }
#[derive(derive_more::Add, derive_more::Display, derive_more::From, derive_more::Into, derive_more::Sum, derive_more::Debug, Clone, Copy)] #[display("<{x},{y}>")] #[debug("{x}/{}", y * 2)] struct V { x: i32, y: i32 }
fn read(s: &str) -> Result<i32, Fault> { if let Some(i) = s.find('!') { return Err(Fault::Bad('!', i)); } if s.is_empty() { Err(anyhow::anyhow!("empty")).context("reading")?; } Ok(s.parse()?) }
fn main() -> anyhow::Result<()> {
    let c: Config = serde_json::from_str(r#"{"theName":"a","table":{"q":{"kind":"round_one","r":2},"b":{"h":-3,"kind":"box","w":4},"e":{"kind":"empty"}},"ratio":"0.25"}"#)?; println!("{c:?}"); println!("{}", serde_json::to_string(&c)?); let t = toml::to_string(&c)?; println!("{t}"); println!("{}", toml::from_str::<Config>(&t)? == c);
    for bad in [r#"{"theName":1}"#, r#"{"theName":"a","x":0}"#, r#"{"theName":"","table":{"q":{"kind":"none"}}}"#, r#"{"count":300}"#, r#"{"theName":"","ratio":"x"}"#, "{}"] { println!("{}", serde_json::from_str::<Config>(bad).unwrap_err()); } println!("{:?}", toml::from_str::<Config>("count = 'x'").map_err(|e| e.to_string())); println!("{:?}", serde_json::from_str::<Vec<Any>>(r#"[1,2.5,"s",[{"x":1,"y":null},-9]]"#)?); println!("{:?}", serde_json::from_str::<Any>("true").map_err(|e| e.to_string()));
    for s in ["12", "a!", "x", ""] { match read(s) { Ok(n) => println!("{n}"), Err(e) => println!("{e} | {e:?} | {:?}", std::error::Error::source(&e).map(|e| e.to_string())) } } println!("{:#}", read("").context("outer").unwrap_err()); println!("{:?}", Mode::iter().map(|m| (m.to_string(), <&str>::from(m), m.to_string().parse::<Mode>() == Ok(m))).collect::<Vec<_>>()); println!("{:?}", "slow".parse::<Mode>()); let v: V = [(1, 2).into(), V::from((3, 4))].into_iter().sum(); println!("{v} {v:?} {:?}", <(i32, i32)>::from(v)); Ok(())
}
