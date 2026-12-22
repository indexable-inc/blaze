"""python3 src/rust/flow/oracle.py checks the source column of test.zig."""
from pathlib import Path
import re
import subprocess
import tempfile

cases = re.findall(r'\.\{ \.\w+, "(fn f[^"]+)", (\d+), (\d+) \}', Path(__file__).with_name("test.zig").read_text())
cases.extend((source, "0", result) if source.startswith("fn f()") else (source, result, None) for source, result in re.findall(
    r'\.\{ "(fn f[^"]+)", (\d+) \}', Path(__file__).with_name("test.zig").read_text()))
assert cases
with tempfile.TemporaryDirectory() as root:
    for source, code, result in cases:
        target = Path(root) / "fixture"
        main = "" if int(code) or result is None else 'fn main(){println!("{}",f());}'
        proc = subprocess.run(["rustc", "--edition=2024", "-Awarnings", "--crate-type",
                               "lib" if not main else "bin", "-", "-o", target],
                              input=source + main, capture_output=True, text=True)
        if int(code):
            errors = re.findall(r"error\[E(\d+)\]", proc.stderr)
            assert proc.returncode and list(map(int, errors)) == [int(code)], proc.stderr
        else:
            assert proc.returncode == 0, proc.stderr
            if result is not None:
                assert subprocess.check_output([target], text=True).strip() == result, source
        print(source, "E%04d" % int(code) if int(code) else result or "accepted")

    # Match the parameter identities and both exits in the cleanup graph test.
    drop_source = """
struct Marker(u8);
impl Drop for Marker {
    fn drop(&mut self) { print!("{}", self.0); }
}
fn f(_a: Marker, _b: Marker, value: i32) -> i32 { value + 2 }
fn main() {
    assert_eq!(f(Marker(1), Marker(2), 1), 3);
    print!(" ");
    std::panic::set_hook(Box::new(|_| {}));
    assert!(std::panic::catch_unwind(|| f(Marker(1), Marker(2), i32::MAX)).is_err());
}
"""
    subprocess.run(["rustc", "--edition=2024", "-Coverflow-checks=yes", "-Cpanic=unwind",
                    "-", "-o", target], input=drop_source, text=True, check=True)
    order = subprocess.check_output([target], text=True)
    assert order == "21 21", order
    print("parameter destruction on return and unwind", order)
