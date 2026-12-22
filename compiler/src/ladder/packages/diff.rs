//! diff = "=0.1.13"
fn main() { for d in diff::lines("a\nb\nc\nd", "b\nx\nd\ne") { match d { diff::Result::Left(l) => println!("-{l}"), diff::Result::Both(l, _) => println!(" {l}"), diff::Result::Right(r) => println!("+{r}") } } println!("{:?}", diff::chars("kitten", "sitting")); println!("{:?}", diff::slice(&[1, 2, 3], &[2, 3, 4])); }
