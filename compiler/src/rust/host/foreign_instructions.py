"""Records the instructions of other processors that the pinned compiler refuses: foreign_instructions.py RUSTC DIR.
DIR/x86_64.txt and DIR/aarch64.txt have a name a line. Each was refused by rustc on that processor as no instruction's
name. A name that is in neither file says nothing: LLVM has aliases that no table of names shows."""
import json, os, subprocess, sys, tempfile

# A name that one table of LLVM has. Each table is sorted, and has a length before each name.
MARKS = {"x86_64": b"\x0avzeroupper", "aarch64": b"\x05zipq1", "arm": b"\x05wlstp"}
HEAD = """#![feature(no_core, lang_items, rustc_attrs, decl_macro)]
#![no_core]
#![allow(internal_features)]
#[lang = "pointee_sized"] pub trait PointeeSized {}
#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
#[lang = "sized"] pub trait Sized: MetaSized {}
#[lang = "copy"] pub trait Copy {}
#[rustc_builtin_macro] pub macro asm("assembly template", $(operands,)* $(options($(option),*))?) {}
"""


def table(data, mark):
    at = data.index(mark)
    assert data.find(mark, at + 1) < 0, "two tables have the name"
    i, out = data.rindex(b"\0", 0, at) + 1, []
    while data[i]:
        out.append(data[i + 1 : i + 1 + data[i]].decode("ascii"))
        i += 1 + data[i]
    assert out == sorted(set(out)) and len(out) > 500, "no table"
    return out


def refused(rustc, cpu, words):
    """The error shows the statement that it is about, so a name is counted only for its own error."""
    with tempfile.TemporaryDirectory() as d:
        with open(d + "/a.rs", "w") as f:
            f.write(HEAD + "\n".join('#[no_mangle] unsafe fn f%d() { asm!("%s"); }' % x for x in enumerate(words)))
        args = [rustc, "--edition=2021", "--crate-type=lib", "--target", cpu + "-unknown-linux-gnu", "--error-format=json", "--out-dir", d, d + "/a.rs"]
        said = subprocess.run(args, stderr=subprocess.PIPE, text=True).stderr
    out = set()
    for line in said.splitlines():
        error = json.loads(line)
        if "instruction mnemonic" in error["message"]:
            out |= {w.strip() for c in error["children"] + [error] for s in c["spans"] for w in [t["text"] for t in s["text"]]}
    return sorted(out & set(words))


rustc, to = sys.argv[1:]
root = subprocess.run([rustc, "--print", "sysroot"], stdout=subprocess.PIPE, text=True, check=True).stdout.strip()
with open(root + "/lib/libLLVM.dylib", "rb") as f:
    data = f.read()
names = {cpu: table(data, mark) for cpu, mark in MARKS.items()}
for cpu in ("x86_64", "aarch64"):
    others = sorted({w for other in names if other != cpu for w in names[other]} - set(names[cpu]))
    found = refused(rustc, cpu, others)
    with open(os.path.join(to, cpu + ".txt"), "w") as f:
        f.write("\n".join(found) + "\n")
    print(cpu, len(others), "names of others,", len(found), "refused, not:", *[w for w in others if w not in set(found)][:40])
