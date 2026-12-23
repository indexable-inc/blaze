fn main() {
    let commands = b"\x1b[0m\x1b[1;31m\x1b[39m\x1b[38;2;235;123;60m\x1b[0m\x1b[2K\x1b[3A\x1b[12;34H\x1b[?25l\x1b[?25h\x1b]0;build output\x07\x1b]8;;https://example.com\x1b\\\x1b]8;;\x1b\\\x1b[32m\x1b[0m\x1b[K";
    let mut sum = 0usize;
    for i in 0usize..2000000 {
        let mut at = (i % 2) * 4;
        while at < commands.len() {
            at += scan_escape_len(&commands[at..], EscapeMode::Sanitize);
            sum += at;
        }
    }
    println!("{}", sum);
}
