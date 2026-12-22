"""python3 src/rust/flow/oracle.py checks the source column of tests/flow.zig."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

RUSTC = str(Path(__file__).resolve().parents[4] / "tools/pinned-rustc")

fixtures = (Path(__file__).parents[1] / "tests/flow.zig").read_text()
cases = re.findall(r'\.\{ \.\w+, "(fn f(?:[^"\\]|\\.)+)", (\d+), (\d+) \}', fixtures)
executed = re.search(r"sources\(true.*?\n    \}\);", fixtures, re.S).group()
cases.extend((source, "0", result) if source.startswith("fn f()") and f'"{source}"' in executed else (source, result, None) for source, result in re.findall(
    r'\.\{ "((?:fn f|impl<)(?:[^"\\]|\\.)+)", (\d+) \}', fixtures))
cases.extend((source, code, None) for source, code in re.findall(
    r'\.\{ \.refused, "((?:fn f)(?:[^"\\]|\\.)+)", (\d+) \}', fixtures))
rows = [line for line in fixtures.splitlines() if line.lstrip().startswith(".{") and ('"fn f' in line or '"impl<' in line)
        and '" ++ ' not in line]  # The items added to these stand in for the library.
assert rows and len(cases) == len(rows), "unrecognized flow oracle row"
# Use the real traits for the drop and receiver-activation fixtures.
cases.extend([
    ("struct R(i32); struct Locked(R); impl Drop for Locked {fn drop(&mut self){}} fn invalid(x:Locked)->R{x.0}", "509", None),
    ("struct R(i32); struct Pair(R,R); impl Drop for R {fn drop(&mut self){}} fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}", "0", None),
    ("trait Set {fn set(&mut self,y:i32)->i32;} impl Set for i32 {fn set(&mut self,y:i32)->i32{*self=y;y}} fn f(mut x:i32)->i32{x.set(x)}", "0", None),
    ("trait Set {fn set(&mut self,y:&i32)->i32;} impl Set for i32 {fn set(&mut self,y:&i32)->i32{*self=*y;*y}} fn f(mut x:i32)->i32{x.set(&x)}", "502", None),
])
with tempfile.TemporaryDirectory() as root:
    for source, code, result in cases:
        source = json.loads('"' + source + '"')
        # A fixture declares its own `Copy`, named `C`.
        source = re.sub(r"impl C for (.*)\{\}", r"impl Copy for \1{} impl Clone for \1{fn clone(&self)->Self{loop{}}}", source)
        # Its `Drop` is `D`, with the method `release`.
        source = re.sub(r"\bD for (.*?)\{fn release\(", r"Drop for \1{fn drop(", source)
        target = Path(root) / "fixture"
        main = "" if int(code) or result is None else 'fn main(){println!("{}",f());}'
        proc = subprocess.run([RUSTC, "-Ccodegen-units=1", "--edition=2024", "-Awarnings", "--crate-type",
                               "lib" if not main else "bin", "-", "-o", target],
                              input=source + main, capture_output=True, text=True)
        if code == "1":
            assert proc.returncode and "error: lifetime may not live long enough" in proc.stderr, proc.stderr
            print(source, "lifetime")
            continue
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
    subprocess.run([RUSTC, "-Ccodegen-units=1", "--edition=2024", "-Coverflow-checks=yes", "-Cpanic=unwind",
                    "-", "-o", target], input=drop_source, text=True, check=True)
    order = subprocess.check_output([target], text=True)
    assert order == "21 21", order
    print("parameter destruction on return and unwind", order)

    scope_source = """
struct M(i32);
impl Drop for M { fn drop(&mut self) {print!("D");} }
fn f(x:M) -> i32 {
    if let 1 = {x}.0 {1} else {print!("E"); 2}
}
fn main() {assert_eq!(f(M(2)),2);}
"""
    for edition, expected in [("2021", "ED"), ("2024", "DE")]:
        subprocess.run([RUSTC, "-Ccodegen-units=1", "--edition=" + edition, "-", "-o", target],
                       input=scope_source, text=True, check=True)
        order = subprocess.check_output([target], text=True)
        assert order == expected, order
        print(edition, "if let destruction and else", order)

print(f"{len(cases)} cases, {sum(int(c) > 1 for _, c, _ in cases)} coded errors, "
      f"{sum(c == '1' for _, c, _ in cases)} lifetime errors, "
      f"{sum(r is not None and int(c) == 0 for _, c, r in cases)} executed results")
