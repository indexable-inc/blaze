//! chrono = { version = "=0.4.46", default-features = false, features = ["std", "alloc"] }
use chrono::{format::StrftimeItems, *};
fn main() {
    let d = NaiveDate::from_ymd_opt(2024, 2, 29).unwrap(); println!("{d} {:?} {:?} {} {:?}", d.weekday(), d.iso_week(), d.ordinal(), d.with_year(2023)); println!("{:?} {}", d.checked_add_months(Months::new(12)), d - NaiveDate::from_ymd_opt(1970, 1, 1).unwrap());
    let t = d.and_hms_milli_opt(23, 59, 59, 1_250).unwrap(); println!("{t} {:?}", t + TimeDelta::milliseconds(900)); let z = FixedOffset::east_opt(5 * 3600 + 1800).unwrap(); let x = Utc.with_ymd_and_hms(2001, 9, 9, 1, 46, 40).unwrap(); println!("{} {} {} {}", x.timestamp(), x.with_timezone(&z).to_rfc2822(), x.with_timezone(&z).to_rfc3339(), x.to_rfc3339_opts(SecondsFormat::Millis, true));
    println!("{}", x.format("%a %b %e %T %Y | %j %U %V %G | %I:%M %p | %-d/%-m/%y | %s | %.3f %% %+")); println!("{:?}", DateTime::parse_from_rfc3339("2020-12-31T23:59:60.5-08:00")); println!("{:?}", DateTime::parse_from_str("5 Jul 1999 07:08 PM +0130", "%d %b %Y %I:%M %p %z")); println!("{:?} {:?}", NaiveDate::parse_from_str("2023-02-30", "%F"), "12:61:00".parse::<NaiveTime>().map_err(|e| e.to_string())); println!("{:?}", StrftimeItems::new("%Q %Y").collect::<Vec<_>>());
    println!("{:?}", d.iter_weeks().take(3).map(|d| d.to_string()).collect::<Vec<_>>()); println!("{:?} {:?}", NaiveDate::MAX.succ_opt(), TimeDelta::try_days(i64::MAX)); println!("{:?} {}", x.duration_trunc(TimeDelta::hours(6)), x.duration_round(TimeDelta::minutes(15)).unwrap()); println!("{}", TimeDelta::seconds(-3601) + TimeDelta::nanoseconds(5)); println!("{:?}", (d..).step_by_months());
}
trait Months12 { fn step_by_months(self) -> Vec<String>; }
impl Months12 for std::ops::RangeFrom<NaiveDate> { fn step_by_months(self) -> Vec<String> { (0..4).filter_map(|n| self.start.checked_sub_months(Months::new(n * 5))).map(|d| d.format("%B %d").to_string()).collect() } }
