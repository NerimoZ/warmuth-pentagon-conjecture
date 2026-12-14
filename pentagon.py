"""Deterministic unlabeled compression of powers of the 1001 cycle.

Python 3.10+; no external packages.  A sample is a tuple of pairs of
integer masks (observed domain, observed ones); an anchor is a tuple of
domain masks. No extra bits or presentation order are used. Runs as a
standalone verifier or can be imported for encode/decode.
"""
from itertools import combinations_with_replacement, product
from math import comb


def rot(x, i):
    return ((x << i) | (x >> (5-i))) & 31


def orbit(x):
    return {rot(x, i) for i in range(5)}


def subsets(d):
    return [a for a in range(32) if not a & ~d]


H = {h for h in range(32) if any(rot(h, j) & 15 == 9 for j in range(5))}
P = orbit(7)
N = orbit(11)
W = {0: 0}
for i in range(5):
    for a, g in ((1, 7), (3, 5), (5, 3), (7, 1)):
        W[rot(a, i)] = rot(g, i)

ROWS = sorted({(d, h & d) for d in range(32) for h in H})
BASIC = {}
for d, x in ROWS:
    legal = [a for a in subsets(d) if a in W and W[a] & d == x]
    BASIC[d, x] = min(legal, key=lambda a: (a.bit_count(), a))

MARK = {rot(5, i): rot(15, i) for i in range(5)}
MARK.update({rot(7, i): rot(15, i) for i in range(5)})


def orient(flag, a):
    if a in N:
        return 31 ^ a
    if a.bit_count() == 4:
        i = next(i for i in range(5) if a == rot(15, i))
        return rot(7 if flag else 5, i)
    return W.get(a, 0)


def decode(anchor):
    """Fixed total decoder. No labels or sample metadata supplied."""
    a = sum(u in P for u in anchor)
    b = sum(u in N for u in anchor)
    if any(u.bit_count() >= 4 for u in anchor):
        return tuple(orient(b > 0, u) for u in anchor)
    z = (a == 1 and not b) or (not a and b > 0)
    return tuple(u if u in P else 31 ^ u if z or u in N else u
                 for u in anchor)


def choice(c):
    """Branch and index, computed solely from local positive/negative counts."""
    m = len(c)
    p = sum(x for x, _ in c)
    q = sum(y for _, y in c)
    A = [i for i, (x, _) in enumerate(c) if x == 3]
    B = [i for i, (_, y) in enumerate(c) if y == 3]
    if not A:
        return 'positive', None
    if not B:
        return 'one_P', A[0]
    if q <= 2*m+1:
        return 'negative', None
    if len(A) == 1:
        j = B[0]
        if sum(c[j]) == 5:
            return ('four_B' if p >= 2*m+1 else 'one_N'), j
        return 'one_N', B[1]
    if p <= 2*m+1:
        return 'positive', None
    full_B = [i for i in B if sum(c[i]) == 5]
    if full_B:
        return 'four_B', full_B[0]
    return 'four_A', next(i for i in A if sum(c[i]) == 5)


def encode(sample):
    """Deterministic linear scan. Input may contain empty blocks."""
    if not all(row in BASIC for row in sample):
        raise ValueError('nonrealizable row')
    pos = [x for d, x in sample]
    neg = [d ^ x for d, x in sample]
    kind, i = choice([(x.bit_count(), y.bit_count()) for x, y in zip(pos, neg)])
    if kind == 'positive':
        return tuple(pos)
    if kind == 'negative':
        return tuple(neg)
    if kind == 'one_P':
        neg[i] = pos[i]
        return tuple(neg)
    if kind == 'one_N':
        pos[i] = neg[i]
        return tuple(pos)
    a = [BASIC[r] for r in sample]
    if kind == 'four_A':
        for j, u in enumerate(neg):
            if u in N:
                a[j] = u
    a[i] = MARK[pos[i]]
    return tuple(a)


def check(sample):
    a = encode(sample)
    assert len(a) == len(sample)
    assert sum(u.bit_count() for u in a) <= 2*len(sample)+1
    for (d, x), u, g in zip(sample, a, decode(a)):
        assert u & d == u and g & d == x


def verify():
    assert len(H) == 10 and len(ROWS) == 176
    assert P | N == {d for d in range(32) if d.bit_count() == 3}
    assert not P & N
    for d in range(32):
        traces = {h & d for h in H}
        if d.bit_count() in (2, 3):
            assert len(traces) == (4 if d.bit_count() == 2 else 7)
    for d, x in ROWS:
        y = d ^ x
        assert x.bit_count() <= 3 and y.bit_count() <= 3
        assert (x in P) == (x.bit_count() == 3) and x not in N
        assert (y in N) == (y.bit_count() == 3) and y not in P
        u = BASIC[d, x]
        assert u not in N and u.bit_count() <= min(3, 4-x.bit_count())
        for t in (False, True):
            assert orient(t, u) & d == x
        if y in N and d != 31:
            assert x.bit_count() + y.bit_count() <= 4
            assert orient(True, y) & d == x
        if d == 31:
            assert MARK[x].bit_count() == 4 and orient(x in P, MARK[x]) == x
    print('C5: 10 functions, 176 partial rows; all local checks passed')
    print('oriented decoder, N absent:', [orient(False, i) for i in range(32)])
    print('oriented decoder, N present:', [orient(True, i) for i in range(32)])
    total = 0
    for m in range(3):
        for sample in product(ROWS, repeat=m):
            check(sample)
            total += 1
    print('all ordered samples, m=0,1,2:', total)

    # This regression deliberately chooses adversarial orders for B,
    # since the proof allows any first and second negative-triple blocks.
    types = {}
    for d, x in ROWS:
        types[x.bit_count(), (d^x).bit_count()] = (d, x)
    seen = set()
    n = 0
    for m in range(1, 9):
        for c in combinations_with_replacement(sorted(types), m):
            for order in (c, c[::-1]):
                kind, _ = choice(order)
                seen.add(kind)
                check(tuple(types[row] for row in order))
                n += 1
    assert n == 2 * (comb(len(types)+8, 8) - 1)
    assert seen == {'positive', 'negative', 'one_P', 'one_N', 'four_A', 'four_B'}
    print('count-profile checks m=1..8:', n, sorted(seen))
    print('The all-m theorem is in Lean, not inferred from these regressions.')


if __name__ == '__main__':
    verify()
