# Tiny build scripts and procedural macros on macOS

[Blaze 0.20261222.2](https://github.com/indexable-inc/blaze/commit/383e7f5fbb64feb04d624d967d9d57f57949ca17), Apple M5 Max (18 cores), macOS 27.2.1, AC power, 2026-12-23.
Each cell gives minimum / median / maximum wall milliseconds across three runs of `blaze run`. Resolution 10 ms.
Other work ran on the host. Time includes compilation and execution, excludes writing the source.

| Host input | Requested workers | First | Repeat | Edit |
|---|---:|---:|---:|---:|
| build.rs | 1 | 210/220/240 | 20/20/30 | 220/220/240 |
| build.rs | 4 | 210/210/250 | 20/20/20 | 200/210/230 |
| build.rs | 18 | 230/240/280 | 20/30/30 | 220/250/340 |
| Proc macro | 1 | 220/220/220 | 20/100/150 | 210/220/220 |
| Proc macro | 4 | 220/220/230 | 20/20/60 | 210/210/230 |
| Proc macro | 18 | 220/230/230 | 10/20/20 | 200/220/220 |

First means a fresh project and a new host source. The shared store and OS caches persisted.
A separate pass with other constants primed the compiler. Its first build script took 4.02 s.
These samples cannot predict a fresh installation or establish a fastest worker count.

Only the generator changes. The script writes a constant to `OUT_DIR`, the macro emits a literal.
All 54 commands exited successfully and printed the expected number. The compiler reported
compiling the generator on all 36 first or edited runs and none of the 18 repeats.
For edits, median retired instructions ranged from 2.19 to 2.23 billion, median cycles
from 874 to 937 million and the largest peak memory footprint was 101.5 MiB.

## Repeat

Use the shipped compiler with its sandbox and no extra grants. On a Mac on AC power,
run this block twice, replacing `45680000` with a different unused base on each pass.
Keep the second pass. Check the compilation messages as well as the numbers.
`slot` varies the source and rotates the order of the requested worker counts.

```sh
nice -n 15 /bin/sh <<'RUN'
set -eu
base=$(mktemp -d)
echo "$base"
blaze="$HOME/.blaze/bin/blaze-0.20261222.2"
"$blaze" --version
for slot in 1 4 18 118 104 101 204 201 218; do
  jobs=$((slot % 100))
  export BLAZE_JOBS="$jobs"
  for kind in script macro; do
    project="$base/$kind-$slot"
    mkdir -p "$project/src"
    cd "$project"
    printf '[package]\nname="tiny_%s"\nversion="1.0.0"\nedition="2021"\n' "$kind" > Cargo.toml
    if [ "$kind" = script ]; then
      cat > src/main.rs <<'RS'
include!(concat!(env!("OUT_DIR"), "/made.rs"));
fn main() { println!("{}", MADE); }
RS
    else
      mkdir -p maker/src
      printf '[dependencies]\nmaker={path="maker"}\n' >> Cargo.toml
      printf '[package]\nname="maker"\nversion="1.0.0"\nedition="2021"\n[lib]\nproc-macro=true\n' > maker/Cargo.toml
      echo 'fn main() { let n: u64 = maker::made!(); println!("{}", n); }' > src/main.rs
    fi
    for stage in first repeat edit; do
      if [ "$stage" != repeat ]; then
        n=$((45680000 + 10 * slot))
        if [ "$stage" = edit ]; then n=$((n + 1)); fi
        if [ "$kind" = script ]; then
          cat > build.rs <<RS
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let dir = std::env::var("OUT_DIR").unwrap();
    std::fs::write(std::path::Path::new(&dir).join("made.rs"), "pub const MADE: u64 = $n;").unwrap();
}
RS
        else
          cat > maker/src/lib.rs <<RS
#[proc_macro]
pub fn made(_: proc_macro::TokenStream) -> proc_macro::TokenStream {
    "$n".parse().unwrap()
}
RS
        fi
      fi
      echo "$kind $jobs $stage $n"
      /usr/bin/time -l "$blaze" run > actual
      printf '%s\n' "$n" | cmp - actual
    done
  done
done
RUN
```
