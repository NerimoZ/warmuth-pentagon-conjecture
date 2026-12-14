"""Independent finite and symbolic checks for the decoder in the paper.

The local alphabet is generated from 1001. The proof of coverage below
uses no executable encoder and no limit on the number of copies. It checks
a sufficient collection of choices. An integer solution of the negation
would expose a gap in these choices, not a lower bound against all codes.
"""
from itertools import combinations
import z3
from check_pentagon_three import B, H, ROWS, SUBSETS, NEG, INTERVAL, PAIR, decode


def local():
    assert len(ROWS) == 176 and len(H) == 10
    for k in (2, 3):
        for d in map(frozenset, combinations(B, k)):
            assert (len({d & h for h in H}) == 2**k) == (k == 2)
    # Force each decoding convention by adding remote markers. An
    # ordinary unmarked block is read according to the global mode.
    four = frozenset(range(4))
    marker = next(iter(NEG))
    types = set()
    for d, s in ROWS:
        t = d - s
        p, q = len(s), len(t)
        types.add((p, q))
        assert p <= 3 and q <= 3
        assert (s in INTERVAL) == (p == 3) and s not in NEG
        assert (t in NEG) == (q == 3) and t not in INTERVAL
        # These checks also cover each possible marker independently
        # of the ordinary global convention.
        assert next(decode([s, *list(INTERVAL)[:2]])) & d == s
        assert next(decode([t, marker])) & d == s
        if p == 3:
            assert next(decode([s])) & d == s
        if q == 3:
            assert next(decode([t, next(iter(INTERVAL))])) & d == s
            assert next(decode([t, four])) & d == s
        # A local anchor for dense mode works with either flag.
        assert any(u <= d and len(u) <= 3 and u not in NEG and len(u)+p <= 4
                   and all(next(decode([u, four]+flag)) & d == s
                           for flag in ([], [marker])) for u in SUBSETS)
        if d == B:
            assert any(len(u) == 4 and next(decode([u]+([marker] if p == 3 else []))) == s
                       for u in SUBSETS)
    print("Local obligations passed for all", len(ROWS), "partial rows and", len(types), "count types.")
    return sorted(types)


def global_check(types):
    # Every histogram is an arbitrary nonnegative integer vector.
    xs = {(p,q): z3.Int(f"n_{p}_{q}") for p,q in types}
    m = sum(xs.values())
    P = sum(p*x for (p,q),x in xs.items())
    Q = sum(q*x for (p,q),x in xs.items())
    A = sum(x for (p,q),x in xs.items() if p == 3)
    C = sum(x for (p,q),x in xs.items() if q == 3)
    # Each option describes a recognizable message and an upper cost.
    options = [
        (A != 1, P),                              # all positives
        (C >= 1, Q),                              # all negatives
        (z3.And(A >= 1, C == 0), 2*m+1),          # one positive marker
        (xs[2,3] >= 1, 4*m-P+2),                  # four-set read as pair
        (z3.And(xs[3,2] >= 1, C > xs[2,3]), 4*m-P+3),  # four-set as interval
    ]
    for p in (0,1,2):
        # Send positives but replace one block by its three negatives.
        options.append((z3.And(A >= 1, xs[p,3] >= 1), P-p+3))
    def solve(bound):
        solver = z3.SolverFor("QF_LIA")
        solver.add(m >= 1, *(x >= 0 for x in xs.values()))
        solver.add(*(z3.Or(z3.Not(ok), cost > bound) for ok,cost in options))
        return solver.check()
    assert solve(2*m) == z3.sat  # control for this list of upper bounds
    assert solve(2*m+1) == z3.unsat
    print("Z3", z3.get_version_string(), "no positive m and no histogram violates the 2m+1 bound.")
    print("Control at 2m admits a gap in the sufficient options.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    global_check(local())
