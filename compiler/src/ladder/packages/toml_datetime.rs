//! toml_datetime = "=1.1.3"
use toml_datetime::{Date, Datetime, Offset, Time};
fn main() { for s in ["1979-05-27T07:32:00Z", "1979-05-27 00:32:00.999999-07:30", "2000-02-29", "2001-02-29", "07:32:00.5", "24:00:00", "1979-05-27T07:32", "x", "1979-13-01"] { println!("{s} {:?}", s.parse::<Datetime>().map(|d| (d.to_string(), d)).map_err(|e| e.to_string())) } println!("{}", Datetime { date: Some(Date { year: 7, month: 2, day: 3 }), time: None::<Time>, offset: None::<Offset> }); }
