//! time = { version = "=0.3.55", default-features = false, features = ["std", "formatting", "parsing"] }
use time::{ext::*, format_description::{parse_borrowed, well_known::{Rfc2822, Rfc3339}}, *};
fn main() {
    let d = Date::from_calendar_date(2024, Month::February, 29).unwrap(); println!("{d} {} {} {:?} {:?} {}", d.weekday(), d.ordinal(), d.to_iso_week_date(), d.next_day(), d.to_julian_day()); println!("{:?} {:?}", Date::from_calendar_date(2023, Month::February, 29).map_err(|e| e.to_string()), Date::from_ordinal_date(2023, 366).is_err());
    let t = d.with_hms_nano(23, 59, 59, 123_456_789).unwrap().assume_offset(UtcOffset::from_hms(5, 30, 0).unwrap()); println!("{t} {} {}", t.unix_timestamp_nanos(), t.to_offset(UtcOffset::UTC)); println!("{} {}", t.format(&Rfc3339).unwrap(), t.format(&Rfc2822).unwrap()); println!("{} {}", t + 1.seconds(), t - 400.days());
    let f = parse_borrowed::<2>("[weekday repr:short], [day padding:space] [month repr:long] [year] [hour repr:12]:[minute] [period] [subsecond digits:3] [offset_hour sign:mandatory]").unwrap(); println!("{}", t.format(&f).unwrap());
    for s in ["1985-04-12T23:20:50.52Z", "1990-12-31T23:59:60Z", "2024-02-30T00:00:00Z", "bad"] { println!("{:?}", OffsetDateTime::parse(s, &Rfc3339).map_err(|e| e.to_string())); }
    println!("{} {}", Duration::new(90061, -5), 1.5.hours() + 3.weeks()); println!("{:?}", (0..12).map(|i| Date::from_julian_day(2_400_000 + i * 9973).unwrap().to_string()).collect::<Vec<_>>());
}
