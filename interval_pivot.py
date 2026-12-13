"""Arbitrary-root pivot paths in bidirected chordal graphs.

An input right[i] lists the greatest neighbour to the right of i, or i
if none; indices are 0-based in an umbrella order.  The output stream
begins with the entire parent tuple (root points to itself as padding).
Each subsequent item is one (vertex, old_parent, new_parent) triple.
Use generate_chordal(n, edges, root) for unordered chordal graphs.
A disconnected input yields no items.  This uses standard Python only.
"""


def forest_parity(adj, start):
    """Product mod 2 of tree counts of components of the indicated suffix."""
    size = len(adj)
    seen = [False] * size
    for x in range(start, size):
        if seen[x]:
            continue
        block = [x]
        seen[x] = True
        for u in block:
            for v in range(start, size):
                if not seen[v] and adj[u][v]:
                    block.append(v)
                    seen[v] = True
        # Delete one row and column of this component's Laplacian.
        mat = [[sum(adj[i][z] for z in block) % 2 if i == j else int(adj[i][j])
                for j in block[1:]] for i in block[1:]]
        for j in range(len(mat)):
            i = next((i for i in range(j, len(mat)) if mat[i][j]), None)
            if i is None:
                return 0
            mat[j], mat[i] = mat[i], mat[j]
            for row in mat[j + 1:]:
                if row[j]:
                    for h in range(j, len(mat)):
                        row[h] ^= mat[j][h]
    return 1


class Plan:
    """Read-only geometry and endpoint tables, plus one-time run metadata."""

    def __init__(self, right, root):
        right = tuple(right)
        n = len(right)
        if not 0 <= root < n or any(
                not (i <= v < n) or (i and right[i - 1] > v)
                for i, v in enumerate(right)):
            raise ValueError("expected an umbrella right-endpoint array and a valid root")
        self.connected = all(v > i for i, v in enumerate(right[:-1]))
        if not self.connected:
            return
        order = list(range(root)) + list(range(n - 1, root, -1)) + [root]
        pos = [0] * n
        for i, v in enumerate(order):
            pos[v] = i
        later = [[] for _ in right]
        for i, hi in enumerate(right):
            for u in range(i + 1, hi + 1):
                a, b = (i, u) if pos[i] < pos[u] else (u, i)
                later[a].append(b)
        self._prepare(order, later)

    @classmethod
    def from_edges(cls, n, edges, root):
        """Simple undirected edge list, each edge supplied just once."""
        if not 0 <= root < n:
            raise ValueError("invalid root")
        adj = [[] for _ in range(n)]
        for u, v in edges:
            if not (0 <= u < n and 0 <= v < n and u != v):
                raise ValueError("invalid edge")
            adj[u].append(v)
            adj[v].append(u)
        marks = [-1] * n
        for u, row in enumerate(adj):
            for v in row:
                if marks[v] == u:
                    raise ValueError("duplicate edge")
                marks[v] = u
        plan = cls.__new__(cls)
        # Maximum cardinality search from the prescribed root; discard stale
        # entries lazily. Each edge creates at most one additional entry.
        score = [0] * n
        buckets = [[] for _ in range(n)]
        buckets[0].append(root)
        high = 0
        search = []
        later = [[] for _ in range(n)]
        for _ in range(n):
            while True:
                if not buckets[high]:
                    if high == 0:
                        plan.connected = False
                        return plan
                    high -= 1
                    continue
                x = buckets[high].pop()
                if score[x] == high:
                    break
            search.append(x)
            score[x] = -1
            for u in adj[x]:
                if score[u] < 0:
                    later[x].append(u)
                else:
                    score[u] += 1
                    buckets[score[u]].append(u)
                    high = max(high, score[u])
        plan.connected = True
        plan._prepare(search[::-1], later)
        return plan

    def _prepare(self, order, later):
        n = len(order)
        branching = [x for x in order if len(later[x]) >= 2]
        keep = [False] * n
        for x in branching:
            keep[x] = True
            for u in later[x]:
                keep[u] = True
        self.label = [u for u in order if keep[u]]
        self.k = k = len(branching)
        self.c = c = len(self.label)
        assert c <= 3 * k
        index = [c] * n
        for i, v in enumerate(self.label):
            index[v] = i
        self.x = [index[v] for v in branching]
        self.N = [sorted(index[u] for u in later[x]) for x in branching]
        self.inc = [[False] * c for _ in branching]
        for j, hood in enumerate(self.N):
            for u in hood:
                self.inc[j][u] = True
        adj = [[False] * c for _ in range(c)]
        for i, v in enumerate(self.label):
            for w in later[v]:
                if index[w] < c:
                    adj[i][index[w]] = adj[index[w]][i] = True
        if any(u != v and not adj[u][v] for hood in self.N for u in hood for v in hood):
            raise ValueError("the connected graph is not chordal")
        self.odd = [forest_parity(adj, x + 1) for x in self.x]
        # Outside-core targets of fixed unary labels are represented by c.
        self.fixed = [hood[0] if hood else i for i, hood in enumerate(later)]
        self.F = [None] * k + [[index[self.fixed[v]] for v in self.label]]
        self.L = [None] * k + [self.F[k][:]]
        self.arms = [None] * k
        self.end = [None] * k
        for j in reversed(range(k)):
            hood, x = self.N[j], self.x[j]
            f, l = self.F[j + 1], self.L[j + 1]
            first = next(t for t in hood if not any(u != t and l[u] == t for u in hood))
            self.arms[j] = [first] + [u for u in hood if u != first]
            last = self.arms[j][-1]
            self.F[j] = f[:]
            self.F[j][x] = first
            self.L[j] = final = (l if len(hood) % 2 else f)[:]
            final[x] = last
            self.end[j] = []
            if self.odd[j]:
                for u in hood:
                    if u != last and final[u] == last:
                        final[u] = x
                        self.end[j] = [u]
                        break
        self.tails = [None] * k

    def endpoint(self, forward=True):
        row = self.fixed[:]
        for u, v in enumerate(self.F[0] if forward else self.L[0]):
            if v != self.c:
                row[self.label[u]] = self.label[v]
        return tuple(row)

    def output(self, forward=True):
        if not self.connected:
            return
        if not forward and self.k and self.tails[0] is None:
            raise ValueError("a reverse replay needs a completed first forward pass")
        yield self.endpoint(forward)
        for u, a, b in Engine(self).stream(0, forward):
            yield self.label[u], self.label[a], self.label[b]


def flips(base, goal, active):
    """A binary cube path with symmetric difference of size 1 or 3."""
    diff = [i for i in base if i not in goal] + [i for i in goal if i not in base]
    assert len(diff) in (1, 3)
    rest = [i for i in active if i not in diff]
    skeleton = (0,) if len(diff) == 1 else (0, 1, 0, 2, 1, 0, 1)
    # The reflected cube's flip word is its own reverse.
    for step in range(len(skeleton) + 1):
        m = len(rest)
        focus = list(range(m + 1))
        while True:
            j, focus[0] = focus[0], 0
            if j == m:
                break
            focus[j], focus[j + 1] = focus[j + 1], j + 1
            yield rest[j]
        if step < len(skeleton):
            yield diff[skeleton[step]]


class Counter:
    """One parity counter per relevant target, updated at most twice per event."""

    def __init__(self, plan, j):
        self.row = plan.inc[j]
        self.last = [0] * plan.c
        self.seen = 1

    def observe(self, u, a, b):
        if self.row[u]:
            if self.row[a]:
                self.last[a] = self.seen
            if self.row[b]:
                self.last[b] = self.seen
        self.seen ^= 1

    def finish(self, odd):
        assert self.seen == odd
        return [odd ^ bit for bit in self.last]


class Train:
    """Measure the two directed terminal runs while the first arm is live."""

    def __init__(self, plan, j):
        self.plan, self.j = plan, j
        self.plus, self.minus = Counter(plan, j), Counter(plan, j)
        self.child = plan.x[j + 1] if j + 1 < plan.k else None
        self.done = self.child is None
        self.shadow = None

    def observe(self, u, a, b):
        self.plus.observe(u, a, b)
        if self.done:
            return
        if self.shadow is None and u == self.child:
            assert self.plan.tails[self.j + 1] is not None
            self.shadow = Engine(self.plan).stream(self.j + 1, False)
        if self.shadow is not None:
            for _ in range(3):
                event = next(self.shadow, None)
                if event is None:
                    self.shadow = None
                    self.done = True
                    break
                self.minus.observe(*event)

    def finish(self):
        assert self.done
        odd = self.plan.odd[self.j]
        self.plan.tails[self.j] = self.plus.finish(odd), self.minus.finish(odd)


class Frame:
    """One reusable activation record per branching layer."""

    def __init__(self, c):
        self.flags = [False] * c
        self.active = []
        self.before = [-1] * c
        self.t = self.train = self.beta = self.entry = None


class Engine:
    """Delta-event router. Stack depths increase from outer to inner layers."""

    def __init__(self, plan):
        self.p = plan
        self.frame = [Frame(plan.c) for _ in range(plan.k)]
        self.top = [[-1] * plan.c for _ in range(plan.c)]
        # Intrusive list of nonempty or observed layers; k is a deep sentinel.
        self.prev = [-1] * (plan.k + 1)
        self.nxt = [-1] * plan.k

    def attach(self, j, above):
        earlier = self.prev[above]
        assert earlier < j < above
        self.prev[j], self.nxt[j], self.prev[above] = earlier, above, j
        if earlier >= 0:
            self.nxt[earlier] = j

    def detach(self, j):
        a, b = self.prev[j], self.nxt[j]
        self.prev[b] = a
        if a >= 0:
            self.nxt[a] = b

    def stream(self, first, forward):
        # Explicit dispatcher: no forwarding a yield through every recursion frame.
        stack = [self.walk(first, forward)]
        while stack:
            item = next(stack[-1], None)
            if item is None:
                stack.pop()
            elif isinstance(item, tuple):
                yield item
            else:
                stack.append(item)

    def walk(self, j, forward):
        p = self.p
        if j == p.k:
            return
        f = self.frame[j]
        arms = p.arms[j]
        steps = range(len(arms)) if forward else reversed(range(len(arms)))
        for i in steps:
            t = arms[i]
            child = (i % 2 == 0) == forward
            enter = p.F[j + 1] if child else p.L[j + 1]
            leave = p.L[j + 1] if child else p.F[j + 1]
            f.entry = p.end[j] if not forward and i + 1 == len(arms) else []
            goal = p.end[j] if forward and i + 1 == len(arms) else []
            for u in f.entry:
                f.flags[u] = True
            f.t = t
            f.active = [u for u in p.N[j] if u != t and enter[u] == t]
            for u in p.N[j]:
                f.before[u], self.top[u][t] = self.top[u][t], j
            if p.tails[j] is None:
                assert forward and i == 0
                f.train = Train(p, j)
            f.beta = 0
            if any(u != t and leave[u] == t for u in p.N[j]):
                assert p.tails[j] is not None
                f.beta = len(goal) ^ p.tails[j][int(not child)][t]
            if f.active or f.train:
                self.attach(j, p.k)
            yield self.walk(j + 1, child)
            if f.train:
                f.train.finish()
            if f.active:
                yield self.flush(j, goal)
            else:
                assert not goal and not f.entry
            if f.active or f.train:
                self.detach(j)
            f.train = None
            for u in p.N[j]:
                assert self.top[u][t] == j
                self.top[u][t] = f.before[u]
            for u in goal:
                f.flags[u] = False
            nxt = i + (1 if forward else -1)
            if 0 <= nxt < len(arms):
                yield self.emit(j, p.x[j], t, arms[nxt], False)

    def flush(self, j, goal):
        f, x = self.frame[j], self.p.x[j]
        for u in flips(f.entry, goal, f.active):
            a, b = (x, f.t) if f.flags[u] else (f.t, x)
            f.flags[u] = not f.flags[u]
            yield self.emit(j, u, a, b, True)
        assert all(f.flags[u] == (u in goal) for u in f.active)

    def emit(self, source, u, a, b, internal):
        p = self.p
        ceiling = source if internal else p.k
        # A new target equal to the emitting vertex can only occur earlier.
        cur = (self.frame[source].before[u] if internal and b != p.x[source]
               else self.top[u][b])
        while True:
            j = max(self.prev[ceiling], cur)
            if j < 0:
                yield (u, a, b)
                return
            assert j < ceiling
            f, x = self.frame[j], p.x[j]
            linked = self.prev[ceiling] == j
            if f.train:
                f.train.observe(u, a, b)
            if cur == j:
                assert f.t == b and p.inc[j][u]
                cur = f.before[u]
            drop = p.inc[j][u] and a == f.t
            gain = p.inc[j][u] and b == f.t
            assert (u in f.active) == drop
            out = 1 - (len(f.entry) % 2) if f.active else 0
            if drop:
                small = [v for v in f.active if v != u]
                right = small[:1] if f.beta else []
                left = right + ([u] if out != len(right) else [])
            elif gain:
                left = f.active[:1] if out else []
                right = left + ([u] if f.beta != out else [])
            else:
                left = right = f.active[:1] if out else []
            if f.active:
                yield self.flush(j, left)
            if drop:
                f.active = small
            elif gain:
                f.active.append(u)
            for v in left:
                f.flags[v] = False
            for v in right:
                f.flags[v] = True
            f.entry = right
            if f.active or f.train:
                if not linked:
                    self.attach(j, ceiling)
                ceiling = j
            elif linked:
                self.detach(j)
            if u in left:
                a = x
            if u in right:
                b = x
                cur = self.top[u][x]
            assert a != b


def generate(right, root):
    """Yield a full first parent tuple, followed only by pivot edits."""
    yield from Plan(right, root).output()

def generate_chordal(n, edges, root):
    """Use a list of unordered pairs of distinct vertices labelled 0 through n-1."""
    yield from Plan.from_edges(n, edges, root).output()
