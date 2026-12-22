"""Audit dispatch keys and candidate gaps in complete names reports (--top=10000 --failures)."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess


def inventory(root):
    marker = r"^\s*#\[rustc_builtin_macro(?:\((\w+)[^\]]*\))?\]"
    matches = subprocess.check_output(
        ["rg", "--no-heading", "--color=never", "-n", "-g", "*.rs", marker, "."],
        cwd=root, text=True,
    )
    files = {}
    for hit in matches.splitlines():
        path, line, attr = hit.split(":", 2)
        if path not in files:
            files[path] = (root / path).read_text().splitlines()
        for index in range(int(line), len(files[path])):
            source = files[path][index]
            if re.match(marker, source):
                raise ValueError(hit)
            declaration = re.match(r"^\s*(?:pub\s+)?(?:macro_rules!|macro)\s+(\w+)", source)
            if declaration:
                name = declaration[1]
                break
        else:
            raise ValueError(hit)
        yield re.match(marker, attr)[1] or name, name, str(Path(path)), int(line)


def dispatch():
    folder = Path(__file__).parent
    for file in ("../builtin", "derive", "attributes", "special"):
        source = (folder / (file + ".zig")).read_text()
        enum = re.search(r"const Key = enum \{([^}]+)\}", source)[1]
        for key in re.findall(r"\w+", enum):
            yield key.removesuffix("_")


def audit(report, names):
    counts = Counter()
    text = report.read_text()
    if not re.search(r"(?m)^names: \d+/\d+ crates", text) or not re.search(r"(?m)^wall ", text):
        raise ValueError(f"{report} has no names summary")
    root = None
    details = Counter()
    for line in text.splitlines():
        package = re.match(r"^(/.+): \d+/\d+$", line)
        if package:
            root = Path(package[1]).name
        detail = re.match(r"^  (\d+) (?:gap|unresolved_macro|no_rule_matched): (\w+)\b(.*)", line)
        if root and detail and detail[2] in names:
            details[root, detail[2] + detail[3]] += int(detail[1])
        hit = re.search(r"(\d+) faults: (?:gap|unresolved_macro|no_rule_matched): (\w+)\b", line)
        if hit and hit[2] in names:
            counts[hit[2]] += int(hit[1])
    if details:
        if sum(details.values()) != sum(counts.values()):
            raise ValueError(f"{report} has truncated clusters, increase --top")
        for (root, reason), count in sorted(details.items()):
            print(f"  {root} {count} {reason}")
    print(report, "candidate gaps", sum(counts.values()), *(
        f"{key}={counts[key]}" for key in sorted(counts)
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("reports", nargs="*", type=Path)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    rows = sorted(inventory(args.library))
    if args.list:
        for row in rows:
            print(*row, sep="\t")
    keys = {row[0] for row in rows}
    missing = keys.difference(dispatch())
    print(len(keys), "declared keys,", len(missing), "missing dispatch keys", *sorted(missing))
    for report in args.reports:
        audit(report, keys.union(row[1] for row in rows))
    raise SystemExit(bool(missing))
