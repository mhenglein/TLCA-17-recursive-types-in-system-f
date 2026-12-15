"""Two-source tests for notes/global-pass-parents.md. Python 3.11+."""
from itertools import product
from composition import Visits
from cps import Z, lift
from dependence import choices, distinct, small
from interfaces import leaf, top
from menu_game import demand, edges
from spines import all_t, arr, at, call, compare, ensure, f, gen, lam, readers


def joined(u, x, y):
    # Place X and Y on different spines enclosing U. Cut their mutual
    # dependence. Keep only paths entering U directly from either source.
    graph = choices(("all", x, arr(("all", y, arr(u, ("T", y))), ("T", x))))
    reach = [{0}, {1}]
    shared, out = set(), set()
    for j, (s, ps, _) in enumerate(graph[2:], 2):
        for indices in reach:
            if indices & ps:
                indices.add(j)
        if {0, 1} <= ps or shared & ps:
            shared.add(j)
        ensure((j in shared) == all(j in indices for indices in reach),
               (graph, j, "one common path"))
        if j in shared:
            out.add(s)
    return out


def together(u, x, y):
    # Compute each source separately on the same traversal. Ignore vacant
    # local binders and never treat a result alone as a child.
    signs = set()

    def visit(t, old, sign):
        here, children = set(), []
        while t[0] != "T":
            op, a, t = t
            if op == "all":
                here.add(a)
            else:
                children.append(a)
        tags = old | {b: 0 for b in here}
        for _ in range(len(here)):
            for vs in map(f.free, children):
                for dest in here & vs:
                    for key in vs:
                        tags[dest] |= tags.get(key, 0)
        if any(tags[b] == 3 for b in here):
            signs.add(sign)
        for d in children:
            visit(d, tags, -sign)
    visit(distinct(u), {x: 1, y: 2}, 1)
    return signs


def triples(t):
    available = set()
    for d in top(distinct(t)):
        graph = choices(d)
        available.update(-s for s, ps, _ in graph if any(graph[p][1] for p in ps))
    return available


def required(t):
    out = set()

    def visit(s, old, sign):
        local = set()
        while s[0] != "T":
            op, u, s = s
            if op == "all":
                local.add(u)
            else:
                for x in f.free(u) & old:
                    for y in f.free(u) & local:
                        out.update(-sign * z for z in joined(u, x, y))
                visit(u, old | local, -sign)
    visit(distinct(t), set(), 1)
    return out


def matrix():
    # Each proposed earlier record is one column. For each record choose
    # a pattern outside all the outputs possible at its own column.
    patterns = range(4)
    count = 0
    for proposal in product(patterns, repeat=6):
        table = [next(p for p in patterns if p not in proposal[2*j:2*j+2])
                 for j in range(3)]
        for record, buttons in product(range(3), product(range(2), repeat=3)):
            prediction = [proposal[2*record+buttons[col]] for col in range(3)]
            ensure(prediction != table, "diagonal")
            count += 1
    print("finite diagonal comparisons", count)


def cuts():
    # Simulate the subchain after fixing prior data. All settings of
    # the bits independent of the row, with the cut crossing k thresholds.
    count = 0
    for m in (0, 1, 2):
        k = 2**m
        for settings in product(range(k), repeat=k+1):
            a, b = next((i, j) for i in range(k) for j in range(i+1, k+1)
                        if settings[i] == settings[j])
            for polarity in (True, False):
                old = [bool(a > r) == polarity for r in range(k)]
                new = [bool(b > r) == polarity for r in range(k)]
                ensure(old != new and all((p <= q if polarity else q <= p)
                                           for p, q in zip(old, new)), "strict change")
                count += 1
    print("signed subchain comparisons", count)


def types():
    x, y = ("T", "x"), ("T", "y")
    count = useful = 0
    for n in range(1, 9):
        for u in small(n, (x, y)):
            s = ("all", x[1], arr(("all", y[1], arr(u, x)), x))
            signs = joined(u, "x", "y")
            ensure(signs == together(u, "x", "y"), (u, signs))
            if signs:
                ensure(signs <= required(s) <= triples(Z(s)), "identity")
                useful += 1
            count += 1
    print("two-source types, hits", count, useful)


def tests():
    q = all_t(lambda i: arr(all_t(lambda j: arr(arr(i, j), j)), i))
    u = lambda x, y: all_t(lambda c: arr(arr(x, c), arr(y, c), c))
    s = all_t(lambda x: arr(arr(q, q), all_t(lambda y: arr(u(x, y), x)), x))
    ensure(demand(s) == edges(s) == {1, -1}, "single signs")
    ensure(required(s) == {1} and not triples(s), "extra condition")
    ensure(required(s) <= triples(Z(s)), "identity")
    ensure(required(s) <= triples(leaf(s, "triple")), "late field")
    for joint in (True, False):
        t = readers(joint)[2]
        ensure(required(t) <= triples(Z(t)), "reader identity")
        print("reader triple requirements, available", required(t), triples(t))


def heights():
    def walk(parts):
        result = set()
        for sign, t in parts:
            paths = []
            for direction, parents, width in choices(t):
                length = 1 + max([0]+[paths[j] for j in parents])
                paths.append(length)
                result.add((length, direction*sign, width))
        best = max([0]+[l for l, _, _ in result])
        return best, {(s, w) for l, s, w in result if l == best}

    def check(s, t):
        h, left = walk([(1, s)])
        h0, right = walk([(-1, d) for d in top(distinct(t))])
        return (h, h0, h < h0 or (h == h0 and all(
            any(z == sgn and u >= w for z, u in right) for sgn, w in left)))

    count = strict = signs = 0
    for n in range(2, 11):
        for s in small(n):
            h, h0, ok = check(s, s)
            ensure(check(s, Z(s))[2], "identity")
            count += 1
            strict += h > h0
            signs += h == h0 and not ok
    print("heights, strict length, further last-group failures", count, strict, signs)


def heights_test():
    count = 0
    for n in range(1, 16, 2):
        for word in product((0, 1), repeat=n):
            height = 0
            p, q, changed = [], [], []
            for j, inside in enumerate(word):
                nxt = height + inside * (1 if j % 2 == 0 else -1)
                p.append(min(height, nxt))
                q.append(max(height, nxt))
                if inside:
                    changed.append(j)
                height = nxt
            ensure(p[0] == 0 and q[-1] == word[::2].count(1)-word[1::2].count(1),
                   "endpoints")
            ensure(p[1::2] == p[2::2] and q[::2][:-1] == q[1::2], "pair constraints")
            ensure(all(q[i] == p[i]+1 for i in changed), "uniform change")
            ensure(all(p[i] == q[i] for i in range(n) if i not in changed), "fixed")
            count += 1
    print("pin schedules", count)


class Gates(Visits):
    def __init__(self):
        super().__init__()
        self.links = set()

    def open(self, u, stack):
        start = len(self.assignments)
        super().open(u, stack)
        _, t, old = u.public
        scope = old.copy()
        while t[0] != "T":
            if t[0] == "all":
                scope[t[1]] = start
                start += 1
            else:
                slots = sorted(scope[k] for k in f.free(t[1]))
                self.links.update((x, y) for x in slots for y in slots if x < y)
            t = t[2]
        ensure(start == len(self.assignments), "gate count")


def transfers():
    def k(a):
        return all_t(lambda y: arr(arr(y, a), y, a))

    s = all_t(lambda a: arr(k(a), a))
    r = all_t(lambda b: arr(s, k(b), b))
    t = all_t(lambda a: arr(r, k(a), a))

    def adapt(a, g):
        return gen(lambda y: lam(arr(y, a), lambda l: lam(y, lambda u:
            at(g, y, lam(y, lambda w: call(l, w)), u))))

    def full(z):
        return gen(lambda a: lam(k(a), lambda g: at(z, a, adapt(a, g))))

    enc = lam(s, lambda z: gen(lambda a: lam(r, lambda run: lam(k(a), lambda g:
        at(run, a, full(z), adapt(a, g))))))
    run = gen(lambda a: lam(s, lambda z: lam(k(a), lambda g: at(z, a, adapt(a, g)))))
    dec = lam(t, lambda z: gen(lambda a: lam(k(a), lambda g: at(z, a, run, adapt(a, g)))))
    p, h = ("v", "p"), ("v", "h")
    source = lift(s, t, enc, p)
    body = lift(t, s, dec, h)
    compare("two successive transfers", f.sub(body, "h", source), p, Z(s), {"p": Z(s)})
    log = Gates()
    log.expose(log.start(body, Z(t), source), Z(s), p)
    acts = log.assignments
    ensure([c for _, c, _ in acts] == [0, 2, 2, 2, 3, 3, 3], acts)
    ensure(len({u for _, _, u in acts}) == 3, "answer X Y")
    ensure(log.links == {(1, 6), (2, 5), (3, 4)}, log.links)
    for a, b in log.links:
        ensure((-1)**len(acts[a][0]) == -(-1)**len(acts[b][0]), "counts")
    print("linked openings", [(acts[a][0], acts[b][0]) for a, b in sorted(log.links)])


if __name__ == "__main__":
    transfers()
    heights_test()
    heights()
    matrix()
    cuts()
    types()
    tests()
    print("checks", f.checks, "cached contractions", f.steps)
