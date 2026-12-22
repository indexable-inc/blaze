//! regex = "=1.12.2"
use regex::{Captures, Regex, RegexSet};
const LOG: &str = "2024-02-29 12:01:07 WARN disk /dev/sda1 at 91%\n2024-03-01 00:00:00 INFO boot\n2023-12-31 23:59:59 ERROR disk /dev/sdb2 at 100%\n";
fn main() {
    let line = Regex::new(r"(?m)^(?P<y>\d{4})-(\d\d)-(\d\d) (\S+) (?P<level>[A-Z]+) (.*)$").unwrap();
    for c in line.captures_iter(LOG) { println!("{} {} {:?}", &c["y"], &c["level"], c.get(6).map(|m| (m.range(), m.as_str()))); }
    println!("{}", Regex::new(r"(\d+)%").unwrap().replace_all(LOG, |c: &Captures| format!("{} of 100", &c[1])));
    println!("{:?}", Regex::new(r"[\s:/-]+").unwrap().split("a:b / c--d  e").collect::<Vec<_>>());
    println!("{:?}", Regex::new(r"\b\p{Lu}\w*\b").unwrap().find_iter("Ære være Åse and élan Émile").map(|m| m.as_str()).collect::<Vec<_>>());
    println!("{} {}", Regex::new(r"(?i)^(a|b)*c$").unwrap().is_match(&"aB".repeat(200)), Regex::new(r"(?i)^(a|b)*c$").unwrap().is_match("ABabC"));
    println!("{:?}", RegexSet::new([r"disk", r"boot$", r"^\d+$"]).unwrap().matches("disk 7 boot").into_iter().collect::<Vec<_>>());
    println!("{}", Regex::new(r"a(b").unwrap_err());
}
