"""Measure posix_spawn through the first byte from a confined Rust entry."""
import os
from pathlib import Path
import statistics
import sys
import time

root = Path(sys.argv[1])
argv = [str(root / name) for name in ("worker", "script.dylib", "src", "out")]
argv.insert(1, "5,67108864,5000000000,900000000000,268435456")
samples = []
for _ in range(21):
    read, write = os.pipe()
    actions = [(os.POSIX_SPAWN_DUP2, write, 1)]
    start = time.monotonic_ns()
    pid = os.posix_spawn(argv[0], argv + ["CASE=ready"], {}, file_actions=actions)
    os.close(write)
    byte = os.read(read, 1)
    elapsed = time.monotonic_ns() - start
    os.close(read)
    if os.waitpid(pid, 0)[1] or byte != b"R":
        raise RuntimeError("worker never reached the Rust entry")
    samples.append(elapsed)
print(f"first launch {samples[0]} ns, median warm {statistics.median(samples[1:]):.0f} ns")
