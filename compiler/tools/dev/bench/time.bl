fn main() {
    let mut total = 0i64;
    for i in 0i64..1000000i64 {
        let ns = i * 7201234567890i64 - 3600000000000000000i64;
        let dt = DateTime::from_unix_nanos(i128::from(ns)).unwrap();
        total += i64::from(dt.date.year()) * 10000 + i64::from(dt.date.month()) * 100 + i64::from(dt.date.day());
        total += i64::from(dt.time.hour()) * 3600 + i64::from(dt.time.minute()) * 60 + i64::from(dt.time.second());
    }
    println!("{}", total);
}
