//! humantime = "=2.4.0"
use humantime::*;
use std::time::{Duration, UNIX_EPOCH};
fn main() {
    for s in ["1h 30m", "2years 3months 4days", "15ms 3us 2ns", "1.5h", "10", "5parsecs", "", "99999999999999999999s", "1w1d", "0s", "1day -2"] { println!("{:?}", parse_duration(s).map_err(|e| e.to_string())); }
    for d in [0, 1, 999, 1_000_000_007, 86_400_000_000_000, 40_000_000_000_000_000, u64::MAX] { println!("{} {}", format_duration(Duration::from_nanos(d)), format_duration(Duration::from_secs(d >> 8))); }
    for s in ["2018-02-14T00:28:07Z", "2018-02-14T00:28:07.133Z", "2000-02-29T23:59:60Z", "2001-02-29T00:00:00Z", "1969-01-01T00:00:00Z", "2018-02-14 00:28:07", "x"] { println!("{:?} {:?}", parse_rfc3339(s).map(|t| t.duration_since(UNIX_EPOCH).unwrap()).map_err(|e| e.to_string()), parse_rfc3339_weak(s).is_ok()); }
    let t = UNIX_EPOCH + Duration::new(1_518_563_312, 789_654_321); println!("{} {} {} {}", format_rfc3339(t), format_rfc3339_seconds(t), format_rfc3339_millis(t), format_rfc3339_micros(t));
}
