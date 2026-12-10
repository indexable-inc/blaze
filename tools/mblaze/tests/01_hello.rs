/* Stage-0 test 01: hello world /* with nested block comment */ */
const GREETING: &str = "hello from mblaze";
const ANSWER: i64 = 42;

fn main() {
    println!("{}!", GREETING);
    print!("answer = ");
    println!("{}, ok = {}", ANSWER, true);
}
