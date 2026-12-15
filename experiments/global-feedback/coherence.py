"""Finite adversaries for the uniform graph construction in issue 117.

Run with python3.12 -B experiments/global-feedback/coherence.py.
"""
from functools import cache
from itertools import combinations, permutations, product


def require(ok, why):
    if not ok:
        raise ValueError(why)


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for row in product((0, 1), repeat=len(pairs)):
        yield frozenset((x, y) for (i, j), bit in zip(pairs, row)
                        if bit for x, y in ((i, j), (j, i)))


def arrow(inputs_fit, same_input, outputs_fit, same_output):
    return not inputs_fit or (outputs_fit and (not same_output or same_input))


def paths():
    # Two copies of a discrete support. Up to identification and naming,
    # all free coherence choices lie between the two unshared parts.
    def trace(p, q, edges):
        def coh(x, y):
            return x == y or (x, y) in edges or (y, x) in edges

        p_steps = set(zip(p, p[1:]))
        q_steps = set(zip(q, q[1:]))
        fits = all(arrow(coh(a, c), a == c, coh(b, d), b == d)
                   for (a, b), (c, d) in product(p_steps, q_steps))
        last = arrow(coh(p[0], q[0]), p[0] == q[0], coh(p[-1], q[-1]), p[-1] == q[-1])
        return arrow(fits, p_steps == q_steps, last, p[0] == q[0] and p[-1] == q[-1])

    count = 0
    for n in range(1, 5):
        p = tuple(range(n))
        for m in range(1, n):
            require(not trace(p, p[:m], set()), 'prefix fails to distinguish lengths')
        for k in range(n + 1):
            for places in combinations(p, k):
                for targets in permutations(p, k):
                    shared = dict(zip(places, targets))
                    new = iter(range(n, 2*n))
                    q = tuple(shared[i] if i in shared else next(new) for i in p)
                    cross = tuple(product(set(p)-set(q), set(q)-set(p)))
                    for mask in product((0, 1), repeat=len(cross)):
                        edges = {e for e, bit in zip(cross, mask) if bit}
                        require(trace(p, q, edges), 'nonuniform path')
                        count += 1
    print('PASS', count, 'two-copy tests on discrete path supports of size 1..4')


def ports():
    trials = broken = 0
    for edges in graphs(3):
        for r, x, s, y in product(range(6), range(3), range(6), range(3)):
            same = r == s and x == y
            labels_fit = arrow(r//2 == s//2, r//2 == s//2, r%2 == s%2, r%2 == s%2)
            b_fit = arrow(labels_fit, r == s, same, same)
            xy = x == y or (x, y) in edges
            expect = (r ^ 1) != s or xy
            require(arrow(b_fit, same, xy, same) == expect, 'port mismatch')
            broken += arrow(b_fit, same, xy, x == y) != expect
            trials += 1
    require(broken > 0, 'missing negative control')
    print('PASS', trials, 'port comparisons, failures without role in output', broken)


# Direct source webs with five shapes. Each tuple lists all presentations.
def tokens(n, edges):
    yield 0, ((),)
    for i in range(n):
        yield 1, ((i,),)
    for x, y in combinations(range(n), 2):
        if (x, y) in edges:
            yield 2, ((x, y), (y, x))
        else:
            yield 3, ((x, y),)
            yield 3, ((y, x),)
            yield 4, ((x, y), (y, x))


def source(a, b, edges):
    # Invariant under renaming, exchange of tokens and allowed permutations.
    i, xs = a
    j, ys = b
    x, y = xs[0], ys[0]
    common = len(set(x) & set(y))
    links = sum((u, v) in edges for u, v in product(x, y))
    directed = i == j == 3 and x[0] == y[0]
    return a == b or directed or (i + j + common + 2*links) % 3 == 1


def forbidden():
    # Enumerate all pairs via the graph on their union (at most four points).
    out = [set() for _ in range(5)]
    for n in range(5):
        for edges in graphs(n):
            for a, b in product(tokens(n, edges), repeat=2):
                i, xs = a
                j, ys = b
                if i <= j and not source(a, b, edges):
                    for x, y in product(xs, ys):
                        grid = tuple((p, q, u == v, u == v or (u, v) in edges)
                                     for (p, u), (q, v) in product(enumerate(x), enumerate(y)))
                        out[j].add((i, grid))
    return out


def code(t, bad):
    # Inner fields (position, literal, vertex), sorted by the outer set.
    # Literal 0/1 tests inequality/equality and 2/3 tests nonedge/edge.
    j, ys = t
    fields = set()
    for y in ys:
        left = {(-1, -1, None)}
        left.update((p, mode, v) for p, v in enumerate(y) for mode in range(4))
        fields.add((0, j, frozenset(left)))
        for i, grid in bad[j]:
            right = {(p, mode, y[q]) for p, q, eq, adj in grid for mode in (int(eq), 2+adj)}
            fields.add((1, i, frozenset(right)))
    return frozenset(fields)


def matching(edges):
    # Evaluate the two nested packs. A matching inner comparison must
    # make the *outer* negated tokens incompatible.
    def literal(mode, x, y):
        yes = x == y if mode < 2 else x == y or (x, y) in edges
        return yes == bool(mode % 2)

    @cache
    def match(left, right):
        return all(literal(t, x, y) for p, t, x in left for q, u, y in right
                   if p == q and t == u)

    def fits(a, b):
        return not any(match(left, right) for s, i, left in a | b if s == 0
                       for r, j, right in a | b if r == 1 and i == j)
    return fits


@cache
def renamed(rows, f):
    return frozenset((p, t, f[x] if x is not None else None) for p, t, x in rows)


def rename(c, f):
    return frozenset((s, i, renamed(rows, f)) for s, i, rows in c)


def diagrams():
    bad = forbidden()

    @cache
    def encode(t):
        return code(t, bad)

    pairs = moves = 0
    for n in range(5):
        for edges in graphs(n):
            fits = matching(edges)
            table = {t: encode(t) for t in tokens(n, edges)}
            require(len(set(table.values())) == len(table), 'collision')
            for a, b in product(table, repeat=2):
                require(fits(table[a], table[b]) == source(a, b, edges), 'wrong edge')
                pairs += 1
            for f in permutations(range(n+1), n):
                for (i, xs), c in table.items():
                    images = tuple(tuple(f[v] for v in x) for x in xs)
                    require(rename(c, f) == encode((i, images[::-1])), 'renaming')
                    moves += 1
    print('PASS', sum(map(len, bad)), 'forbidden diagrams,', pairs, 'edges,', moves, 'renamings')


def candidates():
    # Finite test of the implication on handlers only. The four possible
    # j : Z -> A are inputs to s. Arbitrary functions here, not web maps.
    maps = tuple(product(range(2), repeat=2))
    subsets = tuple(frozenset(i for i in range(2) if m >> i & 1) for m in range(4))
    for pointed in (False, True):
        allowed = tuple(r for r in subsets if not pointed or 0 in r)

        def passes(s, a, y):
            return all(s[i] in y for q in allowed for i, j in enumerate(maps)
                       if all(j[x] in a for x in q))

        failures = trials = 0
        for a, b, y in product(allowed, repeat=3):
            for f, s in product(maps, product(range(2), repeat=4)):
                if f[0] and pointed:
                    continue
                pre = tuple(s[maps.index((f[j[0]], f[j[1]]))] for j in maps)
                trials += 1
                failures += passes(s, b, y) and not passes(pre, a, y)
        require((failures > 0) == pointed, 'wrong effect of excluding empty')
        print('PASS', trials, 'handler cases, pointed', pointed, 'failures', failures)


def copies():
    # F and its renamed copy must be compatible in Z -> A so that
    # demanding F for a fixed Y output fails the outer arrow test.
    cases = broken = 0
    for z, a in product(graphs(2), repeat=2):
        points = [frozenset(i for i in range(2) if mask >> i & 1)
                  for mask in range(4) if mask != 3 or z]
        entries = tuple(product(points, range(2)))

        def compatible(t, u, cross=None):
            p, x = t
            q, y = u
            if cross is None:
                fit, same = (len(p | q) < 2 or bool(z)), p == q
            else:
                fit, same = (not p or not q or cross), not p and not q
            return arrow(fit, same, x == y or (x, y) in a, x == y)

        for k in range(1, len(entries) + 1):
            for demand in combinations(entries, k):
                if not any(p for p, _ in demand) or not all(
                        compatible(t, u) for t, u in combinations(demand, 2)):
                    continue
                cases += 1
                require(all(compatible(t, u, False) for t, u in product(demand, repeat=2)),
                        'disjoint copies conflict')
                broken += not all(compatible(t, u, True) for t, u in product(demand, repeat=2))
    require(cases == broken > 0, 'missing cross-edge control')
    print('PASS', cases, 'compatible disjoint demands, conflicts with cross edges', broken)


def observations():
    # Direct graph on the continuation tokens. Each token is a nonempty
    # finite family of mutually incompatible demands. Compare the observer
    # with independently formed evaluation cliques, including the empty web.
    def subsets(xs):
        return [frozenset(c) for n in range(len(xs)+1) for c in combinations(xs, n)]

    total = tests = 0
    for n in range(4):
        for edges in graphs(n):
            points = [s for s in subsets(range(n)) if all(p in edges for p in permutations(s, 2))]
            compatible = {(p, q) for p, q in product(points, repeat=2) if p | q in points}
            tokens = [s for s in subsets(points) if s and
                      all(pair not in compatible for pair in combinations(s, 2))]
            # Same result token forces conflict in the demands. Distinct
            # incoherent results then also have a conflicting pair.
            ok = {(s, t) for s, t in combinations(tokens, 2)
                  if any(p != q and (p, q) in compatible for p, q in product(s, t))}
            values = [s for s in subsets(tokens) if all((x, y) in ok or (y, x) in ok
                       for x, y in combinations(s, 2))]
            obs = {v: frozenset(t for t in tokens if any(s <= t for s in v)) for v in values}
            require(len(set(obs.values())) == len(values), 'observer collision')
            eta = {a: frozenset(frozenset([p]) for p in points if p <= a) for a in points}
            direct = {a: frozenset(t for t in tokens if any(p <= a for p in t)) for a in points}
            require(all(obs[eta[a]] == direct[a] for a in points), 'eta disagrees with observer')
            for candidate in subsets(points):
                pointed = frozenset() in candidate
                if candidate and not pointed:
                    continue  # one unrestricted answer test per graph
                xs = candidate if pointed else points
                allowed = {direct[a] for a in xs}
                expected = {eta[a] for a in xs}
                if pointed:
                    allowed.add(frozenset())
                    expected.add(frozenset())
                require({v for v in values if obs[v] in allowed} == expected, 'wrong preimage')
                tests += 1
            total += len(values)
    print('PASS', total, 'continuation cliques and', tests, 'answer tests')


def pointed_example():
    # A trace at a complete three-vertex web. One outer singleton input
    # (empty demand, x) and one inner singleton input x for each vertex x.
    vertices = range(3)
    rows = tuple((frozenset(), x) for x in vertices)
    trace = [(frozenset([row]), (frozenset([x]), x)) for row, x in zip(rows, vertices)]
    choices = {frozenset(), frozenset([0, 1]), frozenset([1, 2])}
    const = frozenset(rows[1:])
    require(all(frozenset(x for p, x in const if p <= a) in choices for a in choices),
            'bad constant function')
    z = frozenset([0, 1])
    result = frozenset(x for f, (p, x) in trace if f <= const and p <= z)
    require(z in choices and result == {1} and result not in choices, 'no pointed failure')
    print('PASS singleton-support trace fails the three-vertex pointed candidate')


if __name__ == '__main__':
    paths()
    ports()
    diagrams()
    candidates()
    copies()
    observations()
    pointed_example()
