"""Slow explicit expansion: no core compression, jumps, training or marker updates.

Compare the *order*, not just the set.  Also check exact combinatorial charges
on each selected input; these checks do not replace the asymptotic proof.
"""
import json
from collections import Counter
from exhaustive import Plan, graphs


def cube(entry, leave, A):
    mask = set(entry)
    if not A:
        assert not mask and not leave
        yield set()
        return
    diff = [v for v in entry if v not in leave] + [v for v in leave if v not in entry]
    extra = [v for v in A if v not in diff]
    path = [0, 1] if len(diff) == 1 else [0, 1, 3, 2, 6, 4, 5, 7]
    assert len(diff) in (1, 3)
    for i, b in enumerate(path):
        off = {v for j, v in enumerate(diff) if (b >> j) & 1}
        for j in range(1 << len(extra)):
            y = j if i % 2 == 0 else (1 << len(extra)) - 1 - j
            gray = y ^ (y >> 1)
            yield mask ^ off ^ {v for h, v in enumerate(extra) if (gray >> h) & 1}


def arm(child, x, t, hood, entry, goal):
    # Directly examine the final constant run, instead of learning it.
    sets = [{v for v in hood if v != t and T[v] == t} for T in child]
    last = len(child) - 1
    while last and sets[last - 1] == sets[-1]:
        last -= 1
    beta = (len(goal) + len(sets) - last) % 2 if sets[-1] else 0
    A = [v for v in hood if v in sets[0]]
    for i, T in enumerate(child):
        assert set(A) == sets[i]
        if i + 1 == len(child):
            stop = goal
        else:
            left, right = sets[i], sets[i + 1]
            pos = int(bool(left) and len(entry) % 2 == 0)
            if left == right:
                stop = enter = A[:pos]
                nextA = A
            else:
                u, = left ^ right
                if u in left:
                    nextA = [v for v in A if v != u]
                    enter = nextA[:beta]
                    stop = enter + [u] * (len(enter) ^ pos)
                else:
                    nextA = A + [u]
                    stop = A[:pos]
                    enter = stop + [u] * (len(stop) ^ beta)
        for bits in cube(entry, stop, A):
            y = list(T)
            y[x] = t
            for v in bits:
                y[v] = x
            yield tuple(y)
        if i + 1 < len(child):
            entry, A = enter, nextA


def dense(n, order, later):
    fwd = rev = [tuple(range(n))]
    bills = []
    for x in order[-2::-1]:
        hood = [y for y in order if y in later[x]]
        d, m = len(hood), len(fwd)
        first = next(t for t in hood if all(v == t or rev[0][v] != t for v in hood))
        seq = [first] + [v for v in hood if v != first]
        terminal = fwd[-1] if d % 2 else rev[-1]
        end = [v for v in hood if v != seq[-1] and terminal[v] == seq[-1]][:m % 2]
        old = (fwd, rev)
        def listing(sign):
            for i in range(d) if sign == 0 else reversed(range(d)):
                ini = end if sign == 1 and i == d - 1 else []
                fin = end if sign == 0 and i == d - 1 else []
                yield from arm(old[(i + sign) % 2], x, seq[i], hood, ini, fin)
        fwd = list(listing(0))
        rev = list(listing(1))
        assert len(fwd) == len(rev)
        assert fwd[0] == rev[-1] and rev[0] == fwd[-1]
        if d > 1:
            widths = [sum(T[x] == t for T in fwd) for t in seq]
            assert all((d + 1) * z <= 2 * len(fwd) for z in widths)
            assert 3 * (len(fwd) - widths[0]) >= len(fwd)
            bills.append((d, len(fwd), m))
    return fwd, rev, bills[::-1]


def compare(n, order, later, p):
    fwd, rev, bills = dense(n, order, later)
    for sign, prior in enumerate((fwd, rev)):
        stream = p.output(not sign)
        u = list(next(stream))
        assert tuple(u) == prior[0]
        for T in prior[1:]:
            x, a, b = next(stream)
            assert u[x] == a
            u[x] = b
            assert tuple(u) == T
        assert next(stream, None) is None
    k, trees = len(bills), len(fwd)
    assert k == p.k and (1 << k) <= trees
    # The strict primitive event conservation identity and setup sum.
    setup = primitive = observed = 0
    calls = 1
    for j, (d, m, h) in enumerate(bills):
        assert d <= k - j + 1
        assert (h & 1) == p.odd[j]
        setup += calls * d * d
        primitive += calls * (d - 1 + m - d * h)
        observed += h
        calls *= d
    assert primitive == trees - 1
    assert setup <= 6 * trees
    assert observed <= trees - 1
    return Counter(cases=1, trees_per_direction=trees, primitive_edges=primitive,
                   setup_charge=setup, training_charge=observed)


def interval(right, r):
    n = len(right)
    order = list(range(r)) + list(range(n - 1, r, -1)) + [r]
    later = [[v for v in order[i + 1:] if max(v, x) <= right[min(v, x)]]
             for i, x in enumerate(order)]
    return compare(n, order, dict(zip(order, later)), Plan(right, r))


def known_peo(n, later):
    order = list(range(n))
    p = Plan.__new__(Plan)
    p.connected = True
    p._prepare(order, later)
    return compare(n, order, later, p)


def examples():
    total = Counter()
    for n in range(1, 7):
        for right in graphs(n):
            if all(right[i] > i for i in range(n - 1)):
                for r in range(n):
                    total.update(interval(right, r))
    # Long chains of unary gaps, adjacent triangles and overlapping cliques.
    for n in (8, 10, 12):
        right = [min(i + 2, n - 1) for i in range(n)]
        for r in (0, n // 2, n - 1):
            total.update(interval(right, r))
    for n in (12, 27, 80):
        box = [min(i + 1, n - 1) for i in range(n)]
        for i in [0, n // 2 - 1, n - 3]:
            box[i] = i + 2
        total.update(interval(box, n // 2))
    for k in (4, 6, 8):
        # Windmill of k triangles, arbitrary branching so not a proper interval test.
        later = [[i + 1, 2*k] if not i % 2 else [2*k] for i in range(2*k)] + [[]]
        total.update(known_peo(2*k + 1, later))
        # k twin simplicial vertices hooked to the same final edge.
        twin = [[k, k + 1] for _ in range(k)] + [[k + 1], []]
        total.update(known_peo(k + 2, twin))
    # No recursive overhead proportional to a long unary path.
    n = 25000
    p = Plan.from_edges(n, ((i, i + 1) for i in range(n - 1)), n // 2)
    assert p.c == p.k == 0 and len(list(p.output())) == 1
    total['unary_path_vertices'] = n
    return total


if __name__ == '__main__':
    assert __debug__
    print(json.dumps(examples(), indent=2))
