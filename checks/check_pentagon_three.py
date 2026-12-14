"""Cross-check the decoder of PentagonCode.tex, commit 4671991.

Run with Python 3.10+. No imports from the repository. Enumerate each
unlabeled message and mark every partial sample it can reconstruct.
The minimum reported budget applies only to this fixed decoder at m=3.
"""
from functools import cache
from itertools import product


B = frozenset(range(5))
INTERVAL = {frozenset((i, (i+1) % 5, (i+2) % 5)): i for i in B}
PAIR = {frozenset((i, (i+2) % 5)): i for i in B}
NEG = {B - j for j in PAIR}
SUBSETS = [frozenset(i for i in B if u >> i & 1) for u in range(32)]


def occurs(h):
    return any(tuple((j+i) % 5 in h for i in range(4)) == (1, 0, 0, 1)
               for j in B)


H = [h for h in SUBSETS if occurs(h)]
ROWS = list({(d, d & h) for h in H for d in SUBSETS})


def decode(anchors):
    p = sum(u in INTERVAL for u in anchors)
    n = sum(u in NEG for u in anchors)
    dense = any(len(u) >= 4 for u in anchors)
    invert = (p == 1 and n == 0) or (p == 0 and n > 0)
    for u in anchors:
        if u in NEG:
            yield B - u
        elif not dense:
            yield B - u if invert and u not in INTERVAL else u
        elif len(u) == 4:
            start = (next(iter(B - u)) + 1) % 5
            table = INTERVAL if n else PAIR
            yield next(g for g, k in table.items() if k == start)
        elif not u or len(u) == 5:
            yield frozenset()
        else:
            (i,) = [i for arc, i in INTERVAL.items() if i in u and u <= arc]
            yield frozenset([i, (i+1) % 5, (i+2) % 5]) - (u - {i})


@cache
def hits(u, g):
    return [i for i, (d, t) in enumerate(ROWS) if u <= d and g & d == t]


@cache
def mask(u, g):
    return sum(1 << i for i in hits(u, g))


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert set(H) == set(INTERVAL) | set(PAIR)
    assert len(ROWS) == 176
    # Each cell stores a bitset of possible third rows for a fixed pair.
    covers = [[0] * len(ROWS) for _ in ROWS]
    for cost in range(8):
        for a in product(SUBSETS, repeat=3):
            if sum(map(len, a)) != cost:
                continue
            x, y, z = decode(a)
            c = mask(a[2], z)
            if c:
                ys = hits(a[1], y)
                for i in hits(a[0], x):
                    row = covers[i]
                    for j in ys:
                        row[j] |= c
        total = sum(bits.bit_count() for line in covers for bits in line)
        print("budget", cost, "covered", total, "of", len(ROWS)**3)
        if cost == 6:
            assert total < len(ROWS)**3
    assert total == len(ROWS)**3


if __name__ == "__main__":
    verify()
