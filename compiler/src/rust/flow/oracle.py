"""python3 src/rust/flow/oracle.py checks the source column of test.zig."""
from pathlib import Path
import re
import subprocess
import tempfile

cases = re.findall(r'\.\{ \.\w+, "(fn f[^"]+)", (\d+), (\d+) \}', Path(__file__).with_name("test.zig").read_text())
cases.extend((source, "0", result) for source, result in re.findall(
    r'\.\{ "(fn f[^"]+)", (\d+) \}', Path(__file__).with_name("test.zig").read_text()))
assert cases
with tempfile.TemporaryDirectory() as root:
    for source, code, result in cases:
        target = Path(root) / "fixture"
        main = "" if int(code) else 'fn main(){println!("{}",f());}'
        proc = subprocess.run(["rustc", "--edition=2024", "-Awarnings", "--crate-type",
                               "lib" if int(code) else "bin", "-", "-o", target],
                              input=source + main, capture_output=True, text=True)
        if int(code):
            errors = re.findall(r"error\[E(\d+)\]", proc.stderr)
            assert proc.returncode and list(map(int, errors)) == [int(code)], proc.stderr
        else:
            assert proc.returncode == 0, proc.stderr
            assert subprocess.check_output([target], text=True).strip() == result, source
        print(source, "E%04d" % int(code) if int(code) else result)
