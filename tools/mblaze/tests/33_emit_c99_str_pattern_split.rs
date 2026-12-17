struct Relative<'a>(&'a str);

impl<'a> Relative<'a> {
    fn segments(&self) -> core::str::Split<'a, char> {
        self.0.split('/')
    }
}

fn main() {
    let separators = ['/', '猫'];
    let (left, right) = "é猫a/b".split_once(separators).unwrap();
    assert_eq!(left, "é");
    assert_eq!(right, "a/b");
    let (left, right) = "a/b猫é".rsplit_once(&separators).unwrap();
    assert_eq!(left, "a/b");
    assert_eq!(right, "é");
    assert!("猫a".starts_with(separators));
    assert!("a猫".ends_with(['/', '猫']));
    assert!(!"".ends_with(separators));
    assert!(!"a".starts_with('š'));
    assert_eq!("aé猫".find(separators), Some(3usize));
    assert_eq!("aé猫".rfind(|c| c == 'é'), Some(1usize));
    assert_eq!("é/猫".split_once(|c| c == '/').unwrap().1, "猫");
    assert_eq!("a猫b".rsplit_once("").unwrap().0, "a猫b");
    assert_eq!("a猫b".split_once("").unwrap().1, "a猫b");
    let path = Relative("a/b/c.txt");
    let mut parts = path.segments();
    assert_eq!(parts.next(), Some("a"));
    assert_eq!(parts.next(), Some("b"));
    assert_eq!(parts.next(), Some("c.txt"));
    assert_eq!(parts.next(), None);

    let pattern = "--";
    let mut split = "--a----b--".split(pattern);
    assert_eq!(split.next(), Some(""));
    assert_eq!(split.next(), Some("a"));
    assert_eq!(split.next(), Some(""));
    assert_eq!(split.next(), Some("b"));
    assert_eq!(split.next(), Some(""));
    assert_eq!(split.next(), None);
    assert_eq!(split.next(), None);

    assert!("a--bb".split(pattern).all(|part: &str| part.len() > 0usize));
    assert!("a--bb".split(pattern).any(|part: &str| part.len() == 2usize));

    let mut reverse = "baaa".rsplit("aa");
    assert_eq!(reverse.next(), Some(""));
    assert_eq!(reverse.next(), Some("ba"));
    assert_eq!(reverse.next(), None);

    let mut inclusive = "a--b--tail".split_inclusive(pattern);
    assert_eq!(inclusive.next(), Some("a--"));
    assert_eq!(inclusive.next(), Some("b--"));
    assert_eq!(inclusive.next(), Some("tail"));
    assert_eq!(inclusive.next(), None);

    let sep = '猫';
    let mut kept = "é猫猫b猫".split_inclusive(move |ch: char| ch == sep);
    assert_eq!(kept.next_back(), Some("b猫"));
    assert_eq!(kept.next(), Some("é猫"));
    assert_eq!(kept.next_back(), Some("猫"));
    assert_eq!(kept.next(), None);

    let mut fields = "猫a猫猫".split_terminator(move |ch: char| ch == sep).rev();
    assert_eq!(fields.next(), Some(""));
    assert_eq!(fields.next(), Some("a"));
    assert_eq!(fields.next(), Some(""));
    assert_eq!(fields.next(), None);

    let expected = ["é", "猫", ""];
    let mut count = 0usize;
    for part in "é💥猫💥".split("💥") {
        assert_eq!(part, expected[count]);
        count += 1;
    }
    assert_eq!(count, 3usize);

    let expected = ["é💥", "猫💥"];
    let mut count = 0usize;
    for part in "é💥猫💥".split_inclusive("💥") {
        assert_eq!(part, expected[count]);
        count += 1;
    }
    assert_eq!(count, 2usize);

    let mut split = "é".split("");
    assert_eq!(split.next(), Some(""));
    assert_eq!(split.next(), Some("é"));
    assert_eq!(split.next(), Some(""));
    assert_eq!(split.next(), None);

    let mut reverse = "é猫".rsplit("");
    assert_eq!(reverse.next(), Some(""));
    assert_eq!(reverse.next(), Some("猫"));
    assert_eq!(reverse.next(), Some("é"));
    assert_eq!(reverse.next(), Some(""));
    assert_eq!(reverse.next(), None);

    let mut inclusive = "é".split_inclusive("");
    assert_eq!(inclusive.next(), Some(""));
    assert_eq!(inclusive.next(), Some("é"));
    assert_eq!(inclusive.next(), None);
    assert_eq!("".split_inclusive("--").next(), None);
}
