"""All labelled graphs through six vertices. No elimination-order oracle."""
from collections import Counter
from itertools import combinations
import json
import sys
from exhaustive import check, oracle, prufer, Plan


def induced_cycle(n, edges):
    # Enumerate induced subgraphs and test directly for a connected
    # 2-regular graph with at least four vertices.
    for m in range(4, n + 1):
        for S in combinations(range(n), m):
            nbrs = {u: [] for u in S}
            for u, v in edges:
                if u in nbrs and v in nbrs:
                    nbrs[u].append(v)
                    nbrs[v].append(u)
            if all(len(adj) == 2 for adj in nbrs.values()):
                seen = {S[0]}
                todo = [S[0]]
                for u in todo:
                    for v in nbrs[u]:
                        if v not in seen:
                            seen.add(v)
                            todo.append(v)
                if len(seen) == m:
                    return True
    return False


def check_size(n):
    all_edges = tuple(combinations(range(n), 2))
    limit = 2 ** len(all_edges)
    parent = []
    ids = [[] for _ in range(limit)]
    for k, tree in enumerate(prufer(n)):
        parent.append([oracle(tree, r) for r in range(n)])
        mask = sum(1 << all_edges.index(e) for e in tree)
        rest = limit - 1 - mask
        part = rest
        while True:
            ids[part | mask].append(k)
            if not part:
                break
            part = (part - 1) & rest
    counts = Counter()
    for mask in range(limit):
        E = [e for i, e in enumerate(all_edges) if (mask >> i) & 1]
        bad = induced_cycle(n, E)
        counts['labelled_graphs'] += 1
        counts['chordal'] += not bad
        counts['connected_chordal'] += bool(ids[mask]) and not bad
        for r in range(n):
            counts['rooted_inputs'] += 1
            if bad and ids[mask]:
                try:
                    Plan.from_edges(n, E, r)
                except ValueError:
                    counts['rejected_connected_nonchordal'] += 1
                    continue
                raise AssertionError((n, E, r))
            p = Plan.from_edges(n, E, r)
            counts['disconnected_roots'] += not bool(ids[mask])
            assert p.connected == bool(ids[mask])
            wanted = {parent[k][r] for k in ids[mask]}
            assert len(wanted) == len(ids[mask])
            counts['trees_per_direction'] += len(wanted)
            counts['pivots_per_direction'] += max(len(wanted) - 1, 0)
            for fw in (True, False):
                check(p, r, wanted, fw)
    return counts


if __name__ == '__main__':
    assert __debug__
    total, by_n = Counter(), {}
    for n in range(1, 7):
        c = check_size(n)
        print(n, c, file=sys.stderr)
        total.update(c)
        by_n[n] = c
    print(json.dumps(dict(total=total, by_n=by_n), indent=2))
