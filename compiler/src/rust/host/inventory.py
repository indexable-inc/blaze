"""python3 -I inventory.py HELPER [CORPUS]

Inventory all unpacked versions, with a separate count for ranked roots.
A build dependency (even unconditional) does not prove a compiler is invoked.
No features or target predicates are evaluated. Requires Python 3.11+.
"""
import argparse
from collections import Counter
from pathlib import Path
import stat
import tomllib


def regular(path):
    try:
        return stat.S_ISREG(path.lstat().st_mode)
    except FileNotFoundError:
        return False


def dependencies(table, helper, predicate="*"):
    for key in ("build-dependencies", "build_dependencies"):
        for alias, spec in table.get(key, {}).items():
            details = spec if isinstance(spec, dict) else {}
            if details.get("package", alias) == helper:
                yield (alias, predicate, "optional" if details.get("optional") else "required")


def inventory(root, helper):
    with (root / "top5000.tsv").open() as rows:
        roots = {f"{name}-{version.strip()}" for name, _, _, version in
                 (row.split("\t") for row in rows)}
    counts = Counter()
    ranked = Counter()
    for folder in sorted((root / "src").iterdir()):
        if folder.is_symlink() or not folder.is_dir():
            continue
        name = folder.name
        manifest = folder / "Cargo.toml"
        if not regular(manifest):
            raise ValueError(f"missing regular manifest for {name!r}")
        with manifest.open("rb") as source:
            data = tomllib.load(source)
        implicit = regular(folder / "build.rs")
        build = data.get("package", data.get("project", {})).get("build", implicit)
        lib = data.get("lib", {})
        macro = lib.get("proc-macro", lib.get("proc_macro", False))
        matches = list(dependencies(data, helper))
        for predicate, table in data.get("target", {}).items():
            matches.extend(dependencies(table, helper, predicate))
        flags = dict(packages=1, root_build_rs=int(implicit), scripts=int(bool(build)),
                     macros=int(macro), direct_helper=int(bool(matches)),
                     scripts_with_helper=int(bool(matches and build)))
        counts.update(flags)
        if name in roots:
            ranked.update(flags)
            roots.remove(name)
        if implicit != bool(build) or isinstance(build, str) and build != "build.rs":
            print(f"build-path\t{name!r}\troot={implicit}\tbuild={build!r}")
        for alias, predicate, mode in matches:
            print(f"dependency\t{name!r}\t{alias!r}\t{predicate!r}\t{mode}")
    for label, summary in (("all", counts), ("ranked", ranked)):
        print(label, *(f"{key}={value}" for key, value in summary.items()))
    if roots:
        raise ValueError(f"missing ranked roots: {sorted(roots)!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper")
    parser.add_argument("corpus", type=Path, nargs="?", default=Path.home() / ".blaze/corpus")
    args = parser.parse_args()
    inventory(args.corpus, args.helper)
