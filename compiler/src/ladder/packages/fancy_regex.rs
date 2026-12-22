//! fancy-regex = { version = "=0.22.0", default-features = false, features = ["std", "unicode"] }
use fancy_regex::Regex;
fn main() {
    for (r, t) in [(r"(\w)\1", "hello  bookkeeper"), (r"(?<=\$)\d+(?!\d|\.)", "$12 $3.4 $56"), (r"(?<!a)b+", "ab bb cbb"), (r"(?>a+)ab", "aaab"), (r"^(?=.*\d)(?=.*[a-z]).{4,}$", "abc1"), (r"(?<y>\d{4})-(?<m>\d\d)", "on 2024-05 and 1999-12"), (r"(a|b)*?c\1", "abcb"), (r"x(?i)Y\b", "xy xY xyz")] {
        let re = Regex::new(r).unwrap(); println!("{r} {:?} {:?}", re.is_match(t).unwrap(), re.find_iter(t).map(|m| { let m = m.unwrap(); (m.start(), m.end()) }).collect::<Vec<_>>());
        if let Some(c) = re.captures(t).unwrap() { println!("{:?}", c.iter().map(|m| m.map(|m| m.as_str().to_string())).collect::<Vec<_>>()); }
    }
    println!("{}", Regex::new(r"(?<a>\w+) (?<b>\w+)").unwrap().replace_all("one two three four", "$b ${a}")); for b in ["(", r"(?<n>a)(?<n>b)", "a{2,1}", r"\8", "[z-a]"] { println!("{:?}", Regex::new(b).map(|_| ()).map_err(|e| e.to_string())); }
}
