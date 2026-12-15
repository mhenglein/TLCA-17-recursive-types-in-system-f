"""Falsifiers for the simultaneous G carrier. Python 3.12, no packages."""
from itertools import combinations, permutations, product

from coherence import arrow, graphs, require


def subsets(xs):
    return [frozenset(c) for n in range(len(xs)+1) for c in combinations(xs, n)]


def adj(edges, x, y):
    return x == y or (x, y) in edges


def fits(edges, p, q):
    return all(adj(edges, x, y) for x, y in product(p, q))


def agree(edges, a, b):
    (p, x), (q, y) = a, b
    return arrow(fits(edges, p, q), p == q, adj(edges, x, y), x == y)


def cliques(edges, rest):
    yield ()
    for i, a in enumerate(rest):
        tail = [b for b in rest[i+1:] if agree(edges, a, b)]
        for more in cliques(edges, tail):
            yield (a,) + more


def amalgams(n, edges):
    # First copy fixed. Identify an arbitrary induced subgraph with
    # part of the second copy. All remaining cross edges are free.
    ids = range(n)
    for k in range(n+1):
        for common in combinations(ids, k):
            for targets in permutations(ids, k):
                ren = dict(zip(common, targets))
                if any(adj(edges, x, y) != adj(edges, ren[x], ren[y])
                       for x, y in combinations(common, 2)):
                    continue
                fresh = iter(range(n, 2*n-k))
                f = tuple(ren[i] if i in ren else next(fresh) for i in ids)
                base = edges | {(f[i], f[j]) for i, j in edges}
                pairs = list(product(set(ids)-set(f), set(f)-set(ids)))
                for more in subsets(pairs):
                    yield f, base | more | {(j, i) for i, j in more}


def uniform(p, y, tests):
    for f, edges in tests:
        q = frozenset((frozenset(f[i] for i in d), f[j]) for d, j in p)
        if arrow(True, p == q, adj(edges, y, f[y]), y == f[y]):
            continue
        if all(agree(edges, a, b) for a, b in product(p, q)):
            return False
    return True


def rooted(n, edges, p, y):
    # Independent check by minimal finite iteration, with no copy tests.
    def reaches(q):
        x = set()
        for _ in range(n):
            x = {b for d, b in q if d <= x}
        return y in x
    return len(edges) == n*(n-1) and reaches(p) and not any(
        reaches(p-{a}) for a in p)


def supports():
    for n in range(1, 4):
        cases = good = 0
        for edges in graphs(n):
            ids = range(n)
            tests = list(amalgams(n, edges))
            inputs = [p for p in subsets(ids) if fits(edges, p, p)]
            for rows in cliques(edges, list(product(inputs, ids))):
                p = frozenset(rows)
                for y in ids:
                    if len({y}.union(*(d | {b} for d, b in p))) < n:
                        continue
                    given = uniform(p, y, tests)
                    require(given == rooted(n, edges, p, y), (edges, p, y))
                    good += given
                    cases += 1
        print('PASS support size', n, 'labelled tokens', good, 'of', cases)


# A rooted DAG is a topological list of child-index sets, root last.
# Canonicalize small subgraphs by trying every topological order.
def shape(d, root):
    live = {root}
    for i in reversed(range(root+1)):
        if i in live:
            live.update(d[i])
    orders = []
    for perm in permutations(live-{root}):
        order = perm + (root,)
        idx = {x: i for i, x in enumerate(order)}
        if all(idx[j] < idx[i] for i in order for j in d[i]):
            orders.append(tuple(tuple(sorted(idx[j] for j in d[i])) for i in order))
    return min(orders)


def beta(d):
    return frozenset(shape(d, i) for i in d[-1])


def alpha(children):
    rows, roots = [], []
    for child in sorted(children):
        offset = len(rows)
        rows.extend(tuple(j+offset for j in row) for row in child)
        roots.append(len(rows)-1)
    return tuple(rows + [tuple(roots)])


def rho(d):
    return frozenset(map(beta, beta(d)))


def sigma(z):
    return alpha(map(alpha, z))


def nested_demands(d):
    # Apply twice to the calibration algebra. Compute the least
    # continuation demands from truth tables, without beta or rho.
    labels = [shape(d, i) for i in range(len(d))]

    def observe(points):
        def value(a):
            vx = {i for i, p in enumerate(points) if p in a}
            return {i for i, req in enumerate(d) if set(req) <= vx}

        inputs = subsets(set(points))
        rows = [value(a) for a in inputs]
        out = []
        for i in range(len(d)):
            yes = [a for a, r in zip(inputs, rows) if i in r]
            least = frozenset.intersection(*yes)
            require(all((least <= a) == (i in r) for a, r in zip(inputs, rows)),
                    'missing least demand')
            out.append(least)
        return out

    return observe(observe(labels))[-1]


def calibration():
    cases = 0
    w = {shape(d, n-1) for n in range(1, 5)
         for d in product(*(subsets(range(i)) for i in range(n)))}
    lower = {d for d in w if len(d) < 4}
    # Appending two unary parents provides direct readback of a seed.
    for d in w:
        require(nested_demands(d) == rho(d), 'constructor disagrees on sharing')
        deck = d + ((len(d)-1,), (len(d),))
        rooted_at = [shape(deck, i) for i in range(len(deck))]
        for v in subsets(lower):
            nodes = {i for i, s in enumerate(rooted_at) if s in v}
            for i in range(2):
                nodes = {j for j, p in enumerate(deck) if set(p) <= nodes}
                require((len(d)+i in nodes) == (d in v), 'unary readback')
            require((len(d)-1 in nodes) == all(p <= v for p in rho(d)),
                    'two levels, including sharing')
            cases += 1
    require(len(set(map(beta, w))) < len(w), 'missing equal child sets')
    print('PASS', len(w), 'rooted shapes,', cases, 'two-step probes')


def split():
    # Restrict Z to all four labels built on one leaf. Use actual DAGs
    # for their section. Probe the empty, singleton and one binary output.
    z = subsets(subsets([((),)]))
    bset = subsets(z)
    cols = [frozenset(sigma(t) for t in b) for b in bset]
    demands = [frozenset(map(rho, p)) for p in cols]
    require(demands == bset, 'section failed')
    empty = frozenset()
    pair = frozenset((cols[1], cols[2]))
    merged = frozenset(map(rho, empty.union(*pair)))
    failures = count = 0
    for mask in range(1 << len(bset)):
        b = {s for i, s in enumerate(bset) if mask >> i & 1}
        q = {p for p, need in zip(cols, demands) if need in b}
        # Calculate C then read L from its singleton coordinates.
        out = {empty} | {frozenset([p]) for p in q}
        if pair <= q:
            out.add(pair)
        back = {s for s, p in zip(bset, cols) if frozenset([p]) in out}
        require(empty in out and back == b, 'marker or split')
        failures += (merged in b) != (pair in out)
        count += 1
    require(failures > 0, 'flat version should fail')
    for x in bset:
        b = set(subsets(x))
        for p in cols:
            require((frozenset(map(rho, p)) in b) == all(rho(d) in x for d in p),
                    'constructor on E(x)')
    print('PASS', count, 'raw inputs, flat failures at one pair', failures)


def constructor():
    from probe import all_t, arr, at, call, f, gen, lam, nf

    def handler(a, y):
        return all_t(lambda z: arr(arr(z, a), y))

    def g(a):
        return all_t(lambda y: arr(handler(a, y), y))

    o = all_t(lambda x: x)
    v = all_t(lambda x: arr(arr(x, x), x))
    t = all_t(lambda y: arr(arr(g(v), y), y))

    def h(u, a):
        def run(x, step):
            arg = gen(lambda z: lam(arr(z, v), lambda j:
                      call(step, at(call(j, at(u, z)), x, step))))
            return at(a, x, lam(g(v), lambda p: call(step, at(p, x, arg))))
        return gen(lambda x: lam(arr(x, x), lambda step: run(x, step)))

    def convert(q, lower):
        def invoke(y, s):
            def send(z, j):
                value = lam(o, lambda u: h(u, call(j, at(u, z))) if lower
                            else call(j, at(u, z)))
                return at(s, o, value)
            return at(q, y, gen(lambda z: lam(arr(z, t), lambda j: send(z, j))))
        return gen(lambda y: lam(handler(v if lower else t, y), lambda s: invoke(y, s)))

    c = lam(g(t), lambda q: gen(lambda y: lam(arr(g(v), y), lambda r:
            call(r, convert(q, True)))))
    erase = lam(g(t), lambda q: convert(q, False))
    for term, result in ((c, t), (erase, g(t))):
        require(f.alpha(f.infer(term, set(), {})) == f.alpha(arr(g(t), result)),
                'closed term')

    def packet(z):
        return gen(lambda y: lam(handler(t, y), lambda s:
            at(s, ('T', z), lam(('T', z), lambda _: ('v', 'a')))))

    for term, result, same in ((f.identity(g(t)), g(t), False), (erase, g(t), True),
                               (c, t, True)):
        outputs = []
        for z in ('X', 'U'):
            n = nf(call(term, packet(z)))
            require(f.alpha(f.infer(n, {z}, {'a': t})) == f.alpha(result), 'output')
            outputs.append(f.alpha(n))
        require((outputs[0] == outputs[1]) == same, 'hidden type collision')
    print('PASS closed constructor, distinct input normal forms, equal outputs')


if __name__ == '__main__':
    supports()
    calibration()
    split()
    constructor()
