"""Independent oracle via Prüfer decoding of the full labelled tree set."""
from itertools import combinations_with_replacement, product
from pathlib import Path
from collections import Counter
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from interval_pivot import Plan, flips


def prufer(n):
    if n == 1:
        yield ()
        return
    for s in product(range(n), repeat=n - 2):
        degree = [1] * n
        for v in s:
            degree[v] += 1
        edges = []
        for v in s:
            u = degree.index(1)
            edges.append(tuple(sorted((u, v))))
            degree[u] -= 1
            degree[v] -= 1
        edges.append(tuple(i for i in range(n) if degree[i]))
        assert len(edges[-1]) == 2
        yield tuple(sorted(edges))


def oracle(edges, root):
    nbrs = [[] for _ in range(len(edges) + 1)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    trail = [root]
    parent = [None] * len(nbrs)
    parent[root] = root
    for v in trail:
        for u in nbrs[v]:
            if parent[u] is None:
                parent[u] = v
                trail.append(u)
    assert None not in parent
    return tuple(parent)


def check(plan, root, wanted, forward):
    stream = plan.output(forward)
    if not wanted:
        assert next(stream, None) is None
        return
    pending = wanted.copy()
    first = next(stream)
    pending.remove(first)
    row = list(first)
    for u, old, new in stream:
        assert u != root and row[u] == old and old != new
        row[u] = new
        pending.remove(tuple(row))
    assert not pending and tuple(row) == plan.endpoint(not forward)


def graphs(n):
    for right in combinations_with_replacement(range(n), n):
        if all(i <= v for i, v in enumerate(right)):
            yield right


def cube_check():
    total = 0
    for n in range(1, 9):
        A = list(range(n))
        masks = [[i for i in A if (j >> i) & 1] for j in range(1 << n) if j.bit_count() <= 2]
        for start in masks:
            for end in masks:
                if not (len(start) + len(end)) % 2:
                    continue
                u = sum(1 << i for i in start)
                seen = {u}
                for i in flips(start, end, A):
                    u ^= 1 << i
                    assert u not in seen
                    seen.add(u)
                assert u == sum(1 << i for i in end)
                assert len(seen) == 1 << n
                total += 1
    return total


def exhaustive(big=7):
    assert __debug__
    total = Counter()
    by_size = {}
    for n in range(1, big + 1):
        counts = Counter()
        labelled = list(prufer(n))
        assert len(set(labelled)) == len(labelled) == n ** max(0, n - 2)
        for right in graphs(n):
            trees = [edges for edges in labelled if all(v <= right[u] for u, v in edges)]
            counts['ordered_graphs'] += 1
            counts['connected'] += int(bool(trees))
            for r in range(n):
                p = Plan(right, r)
                counts['rooted_inputs'] += 1
                counts['disconnected_rooted'] += int(not trees)
                counts['trees_each_direction'] += len(trees)
                counts['pivots_each_direction'] += max(len(trees) - 1, 0)
                if 0 < r < n - 1:
                    counts['interior_root_trees'] += len(trees)
                wanted = {oracle(edges, r) for edges in trees}
                assert len(wanted) == len(trees)
                for direction in (True, False):
                    try:
                        check(p, r, wanted, direction)
                    except Exception:
                        print('Error:', right, r, direction, file=sys.stderr)
                        raise
        by_size[n] = dict(counts)
        total.update(counts)
        print(f'n={n}: {counts["trees_each_direction"]} trees per direction', file=sys.stderr)
    return {'exhaustive': dict(total), 'by_n': by_size, 'cube_paths': cube_check()}


if __name__ == '__main__':
    print(json.dumps(exhaustive(), indent=2))
