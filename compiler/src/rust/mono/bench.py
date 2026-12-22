"""From compiler/ after zig build -Doptimize=ReleaseFast, run python3 src/rust/mono/bench.py.

One process per cold compile. No generated executable runs. Every branch
demands the same leaf so that counts check deduplication as well as speed.
"""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def tree(levels: int) -> str:
    entry = Path(__file__).with_name("entry.rs").read_text()
    call = "leaf() }"
    if entry.count(call) != 1:
        raise ValueError("entry.rs needs one leaf call")
    lines = [entry.replace(call, "branch0() }")]
    for i in range(2**levels - 1):
        expr = "leaf()"
        if i < 2 ** (levels - 1) - 1:
            expr = f"if true {{ branch{2*i+1}() }} else {{ branch{2*i+2}() }}"
        lines.append(f"fn branch{i}() -> i32 {{ {expr} }}\n")
    return "".join(lines)


def main() -> None:
    with TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / "tree.rs"
        for levels in (5, 9, 12):
            source.write_text(tree(levels))
            output = subprocess.check_output(
                ["zig-out/bin/blaze", "mono", source, "-o", root / "tree"],
                text=True, timeout=30,
            )
            result = re.search(r"(\d+) instances, .*longest demand chain (\d+),", output)
            if not result or tuple(map(int, result.groups())) != (2**levels + 1, levels + 2):
                raise ValueError(output)
            print(f"{source.stat().st_size} bytes, {output}", end="")


if __name__ == "__main__":
    main()
