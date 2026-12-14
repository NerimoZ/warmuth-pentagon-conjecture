"""Exercise the public encoder and compare the two decoder implementations."""
from itertools import product
from pathlib import Path
from random import Random
import re
import sys
from check_pentagon_three import decode as geometric, SUBSETS

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pentagon as code


def check():
    source = (Path(__file__).resolve().parents[1] / "PentagonCode.lean").read_text(
        encoding="utf-8")
    orient = source.split("def orient (flag", 1)[1].split("table.getD", 1)[0]
    tables = re.findall(r"\[([0-9, ]+)\]", orient)
    assert len(tables) == 2
    for flag, row in zip((True, False), tables, strict=True):
        assert list(map(int, row.split(","))) == [code.orient(flag, i) for i in range(32)]
    print("Both Lean orientation tables agree with Python on all 64 entries.")
    rng = Random(181112471)
    messages = 0
    for m in range(4):
        for a in product(range(32), repeat=m):
            oracle = geometric([SUBSETS[u] for u in a])
            assert tuple(SUBSETS[g] for g in code.decode(a)) == tuple(oracle)
            messages += 1
    print("Decoder agreement on every message through three copies", messages)
    trials = 0
    for m in (1, 2, 3, 4, 5, 6, 8, 11, 64, 256, 4096, 32001):
        for k in range(min(1000, 100000 // m)):
            sample = []
            for _ in range(m):
                h = rng.choice(sorted(code.H))
                d = 31 if k % 3 == 0 else rng.randrange(32)
                sample.append((d, h & d))
            a = code.encode(tuple(sample))
            assert len(a) == m and sum(u.bit_count() for u in a) <= 2*m+1
            g = code.decode(a)
            assert all((u & d) == u and (y & d) == s
                       for (d,s),u,y in zip(sample,a,g,strict=True))
            trials += 1
    print("Seeded samples, largest m = 32001, total", trials)
    for bad in ((0,1), (31,31), (31,0), (32,0)):
        try:
            code.encode((bad,))
        except ValueError:
            continue
        raise AssertionError("Invalid sample accepted")
    print("Four malformed or unrealizable inputs rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
