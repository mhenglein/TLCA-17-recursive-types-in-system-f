"""Falsification probes for the uniform predicate test in issue 117.

Run with python3.12 -B experiments/global-feedback/uniform.py.
"""
from itertools import product

from probe import all_t, alpha, arr, at, call, ensure, f, gen, lam, nf


def bounded():
    # X is a completely arbitrary subset of graphs in a finite marker
    # cube containing bottom. Track which of f, g, h can leak p alone.
    # The hostile ν fires at [l]. On the positive side it suffices to
    # know that its firing bit propagates to supersets.
    for n in range(1, 4):
        size = 1 << (n + 1)
        subsets = [tuple(y for y in range(size) if bits >> y & 1)
                   for bits in range(1, 1 << size, 2)]
        found = []
        for stage in range(n + 1):
            good = []
            for xs in subsets:
                # low bit l, remaining bits b0,...,b(n-1)
                values = [(y >> 1, y & 1) for y in xs]
                leak_f = any(l and not bs for bs, l in values)
                leak_g = any(bs & ((1 << stage) - 1) for bs, _ in values)
                leak_h = not any(l for _, l in values)
                if not (leak_f or leak_g or leak_h):
                    good.append(xs)
            if stage < n:
                ensure((0, 1 | (2 << stage)) in good, 'wrong finite-stage witness')
            else:
                ensure(not good, 'a simultaneous X survived exhaustion')
            found.append(len(good))
        f.passed(len(subsets), 'candidates with', n, 'keys, legal by stage', found)


def hostile():
    # Test the *converse* reasoning independently. Enumerate positive
    # application tables at all inputs on a two-bit cube. Output 0 is
    # no marker, 1 is p alone and 2 includes q. In this quotient q is
    # absorbing. Check exactly which inputs legalize the hostile call.
    cube = range(4)
    monotone = [row for row in product(range(3), repeat=4)
                if all(row[x] <= row[y] for x, y in product(cube, repeat=2)
                       if x & y == x)]
    subsets = [tuple(y for y in cube if mask >> y & 1)
               for mask in range(1, 16, 2)]
    calls = escapes = 0
    for left, right, h in product(monotone, monotone, range(3)):
        # left evaluates f, right evaluates g and h is h(ν).
        want = left[1] >= 1 and right[2] >= 1 and h >= 1
        big = max(left[0], left[1], right[3], h) == 2
        for xs in subsets:
            calls += 1
            legal = all(left[y] != 1 and right[y] != 1 for y in xs)
            nu_passes = all(y & 1 == 0 for y in xs)
            legal = legal and (not nu_passes or h != 1)
            ensure(not (want and legal and not big), 'handler rejected legal inputs')
            if want and legal and right[3] < 2 and h < 2:
                escapes += 1
    ensure(escapes > 0, 'removing the f escape should break the handler')
    f.passed(calls, 'finite handler cases, failures without the f check', escapes)


def discriminate():
    # Finite abstraction of the stage selector, with a distinguished
    # missing limit n and passing upper n+1. Include both endpoints.
    n = 4
    values = range(1 << n)

    def pick(x, y):
        if y & ~x:
            return n + 1
        return next((i for i in range(n) if x & ~y & (1 << i)), n)

    for x, y in product(values, repeat=2):
        ensure((pick(x, y) != n) == (x != y), 'wrong exceptional point')
        for z in values:
            if y & z == y:
                ensure(pick(x, y) <= pick(x, z), 'nonmonotone point test')
    f.passed(len(values)**2, 'point tests with positive stage selection')

    # Try to break contravariance and exact recognition on every
    # bottom-containing predicate on a three-token cube.
    families = [frozenset(y for y in range(8) if mask >> y & 1)
                for mask in range(1, 256, 2)]
    tests = {a: frozenset(x for x in range(8)
                          if all(pick(x, y) != n for y in a)) for a in families}
    misses = 0
    for b, d in product(families, repeat=2):
        ensure((tests[b] <= tests[d]) == (d <= b), 'contravariant test')
        ensure((b <= d and tests[b] <= tests[d]) == (b == d), 'mixed test')
        if b < d:
            misses += 1
    f.passed(len(families)**2, 'candidate comparisons, forward-only misses', misses)


def reports():
    # A first-order check of the positive report tests. Each table row
    # contains neither bit, only 0, only 1 or both. Codes 0..3 are sets
    # of tokens in the observed graph. Every input varies independently.
    n = 2
    values = range(1 << n)

    def misses(bits, b, j, z, u, upper):
        # The bad limit needs every stage and no escape to the upper.
        enough = True
        for key in range(n):
            for off, xs in ((0, (b, z)), (n, (u, j))):
                cell = bits[off + key]
                if cell == 3:
                    return False
                if cell == 0:
                    enough = False
                if cell & 1 and any((x >> key) & 1 for x in xs):
                    return False
                required = xs[:1] if upper and off else xs
                if cell & 2 and not all((x >> key) & 1 for x in required):
                    enough = False
        return enough

    valid = set()
    count = 0
    for bits in product(range(4), repeat=2*n):
        table = [sum(int(bits[t + i] == 2) << i for i in range(n)) for t in (0, n)]
        complete = all(x in (1, 2) for x in bits)
        for b, j, z, u in product(values, repeat=4):
            for upper in (False, True):
                bad = misses(bits, b, j, z, u, upper)
                right = (u & j == j) if upper else (u == j)
                expect = complete and table == [z, u] and b == z and right
                ensure(bad == expect, 'bad or incomplete report')
                count += 1
                if bad:
                    valid.add((upper, b, j, z, u))
    ensure(len(valid) == 4*(4+9), 'missing exact or upper comparisons')
    f.passed(count, 'exact and upper report comparisons, including invalid codes')


def policies():
    # A second finite check, on all monotone maps of the powerset of
    # two keys. Compare a permitted extension with the output of a
    # handler presented the candidates separately.
    pts = range(4)
    maps = [u for u in product(pts, repeat=4)
            if all(u[i] & u[j] == u[i] for i, j in product(pts, repeat=2) if i & j == i)]
    sets = [set(x for x in pts if mask >> x & 1) for mask in range(1, 16, 2)]
    upper_only = cases = 0
    for goal in sets:
        legal = [[u for u in maps if {u[x] for x in q} <= goal] for q in sets]
        for j in maps:
            def supports(q):
                return any(all((a & b) == a for a, b in zip(j, u)) for u in legal[q])

            # Oracle-free handler effects for one choice. A matching
            # stream exists just when its named map can be supplied.
            e = sum(1 << i for i, row in enumerate(legal) if j in row)
            a = sum(1 << i for i in range(len(sets)) if supports(i))
            extensions = [u for u in maps if all(j[x] | u[x] == u[x] for x in pts)]
            exact = sum(1 << i for i, q in enumerate(sets) if all(j[x] in goal for x in q))
            upper = 0
            for u in extensions:
                upper |= sum(1 << i for i, q in enumerate(sets) if all(u[x] in goal for x in q))
            for menu in range(1 << len(sets)):
                cases += 1
                ensure(bool(menu & exact) == bool(menu & e), 'wrong exact menu')
                ensure(bool(menu & upper) == bool(menu & a), 'wrong upper menu')
                if menu & upper and not menu & exact:
                    upper_only += 1
    ensure(upper_only, 'control did not separate the tests')
    f.passed(cases, 'menu cases, only the upper test finds a map in', upper_only)


def fixed_points():
    # Bit masks for three optional values with one additional compulsory
    # bottom. Generate all monotone operations, one Boolean row per bit.
    masks = range(8)
    pairs = [(i, j) for i, j in product(masks, repeat=2) if i & j == i]
    rows = [p for p in product(range(2), repeat=8)
            if all(p[i] <= p[j] for i, j in pairs)]
    checked = 0
    for x, y, z in product(rows, repeat=3):
        image = [x[i] | (y[i] << 1) | (z[i] << 2) for i in masks]
        value = 0
        while image[value] != value:
            value = image[value]
        # A forbidden report needs both the identity test and N at
        # the chosen value to be legal at the same candidate.
        for bit in (1, 2, 4):
            forbidden = any(image[a] & ~a == 0 and not (a & bit) for a in masks)
            ensure(forbidden != bool(value & bit), 'report disagrees with iteration')
        checked += 1
    ensure(checked == 8000, 'monotone table coverage')
    # Negation of just one coordinate is nonmonotone.
    toggle = [i ^ 1 for i in masks]
    cap = 7
    for i in masks:
        if toggle[i] & ~i == 0:
            cap &= i
    ensure(toggle[cap] != cap, 'monotonicity control')
    f.passed(checked, 'monotone tables agree, nonmonotone control is not fixed')


def graph_fold():
    # Literal evaluation of finite arguments in the token model. A graph
    # is a query predicate on tokens. G = ground, (xs,t) is arr(xs,t).
    from functools import cache
    ground = 'G'

    def dom(a):
        return () if a == ground else a[0]

    def cod(a):
        return ground if a == ground else a[1]

    @cache
    def entails(a, b):
        if a == b:
            return True
        return (all(any(entails(v, u) for v in dom(b)) for u in dom(a))
                and entails(cod(a), cod(b)))

    def hull(ts):
        # Keep a finite generating set for the head of an application.
        return lambda a: any(entails(t, a) for t in ts)

    def apply(ts, arg):
        # For a union of principal graphs, a generator fires exactly
        # when its requirements hold, returning its codomain point.
        return tuple(cod(t) for t in ts if all(arg(u) for u in dom(t)))

    def abstract(body):
        return lambda a: body(dom(a))(cod(a))

    def approx(n, xs):
        if n == 0:
            return hull(())

        def run(y, s):
            def observe(z, j):
                pj = abstract(lambda x: approx(n-1, apply(j, hull(x))))
                return hull(apply(apply(s, hull(z)), pj))
            handler = abstract(lambda z: abstract(lambda j: observe(z, j)))
            return hull(apply(apply(xs, hull(y)), handler))

        return abstract(lambda y: abstract(lambda s: run(y, s)))

    def child(t):
        # A requirement on the output of j at an empty input.
        j = ((), t)
        s = ((), ((j,), ground))
        return ((), ((s,), ground))

    ts = [ground, ((), ground), ((ground,), ground)]
    for _ in range(2):
        ts = list(dict.fromkeys([ground] + [(req, t) for req in [(), *((u,) for u in ts)]
                                           for t in ts]))
    # Test the upper bound and increasing approximation on unrelated
    # token pairs, as well as a spine requiring one new stage per level.
    for a in ts:
        old = set()
        target = {b for b in ts if entails(a, b)}
        for n in range(4):
            query = approx(n, (a,))
            now = {b for b in ts if query(b)}
            ensure(old <= now <= target, 'approximation bounds')
            old = now
        ensure(old == target, 'round trip on short tokens')
    t = ground
    for i in range(8):
        ensure(not approx(i, (t,))(t), 'stage bound too weak')
        ensure(approx(i+1, (t,))(t), 'missing deep token')
        t = child(t)
    f.passed(len(ts)**2, 'token pairs at four stages and eight increasing depth witnesses')


def transport():
    # The two maps are ordinary finite System F fields. Check their
    # composite on fresh types and open functions before testing menus.
    o = all_t(lambda z: z)

    def h(r):
        return all_t(lambda x: arr(arr(x, r), arr(x, r), arr(arr(x, o), r), r))

    p = all_t(lambda r: arr(r, h(r), r))

    def typ(a, b, d, out):
        return arr(arr(b, a), arr(arr(b, p), a), arr(d, b), arr(arr(d, p), b), out)

    def build(which):
        def body(a, b, d):
            dom = arr(d, p) if which else d
            return lam(arr(b, a), lambda up: lam(arr(arr(b, p), a), lambda _:
                lam(arr(d, b), lambda i: lam(arr(arr(d, p), b), lambda j:
                    lam(dom, lambda x: call(up, call(j if which else i, x)))))))
        return gen(lambda a: gen(lambda b: gen(lambda d: body(a, b, d))))

    for which in (False, True):
        term = build(which)
        expected = all_t(lambda a: all_t(lambda b: all_t(lambda d:
            typ(a, b, d, arr(arr(d, p) if which else d, a)))))
        ensure(not f.free(term) and alpha(f.infer(term, set(), {})) == alpha(expected),
               'wrong transport type')
    f.passed('both open transports typecheck')

    # Keep c,d opaque. Expose exactly the instance of (1) at O -> P.
    t, x = ('T', 'T'), ('T', 'X')
    c, d, s, j = [('v', name) for name in ('c', 'd', 's', 'j')]
    r = arr(o, p)

    def test(y):
        return all_t(lambda z: arr(arr(z, t), y))

    ctx = {'c': all_t(lambda z: arr(arr(z, t), t)),
           'd': arr(t, all_t(lambda y: arr(test(y), y))),
           's': test(r), 'j': arr(x, t)}
    extend = lam(test(r), lambda a: lam(t, lambda w: at(call(d, w), r, a)))
    trial = call(extend, s, at(c, x, j))
    target = at(s, x, j)
    for term, ty in ((extend, arr(test(r), t, r)), (trial, r), (target, r)):
        ensure(alpha(f.infer(term, {'T', 'X'}, ctx)) == alpha(ty), 'extension typing')
    head = f.head(trial)
    ensure(alpha(head) == alpha(at(call(d, at(c, x, j)), r, s)), 'unexpected premise')
    ensure(alpha(nf(trial)) != alpha(nf(target)), 'head law must not be automatic')
    f.passed('open extension at O -> P exposes just (1), opaque programs do not reduce')


if __name__ == '__main__':
    bounded()
    hostile()
    discriminate()
    transport()
    reports()
    policies()
    fixed_points()
    graph_fold()
    print('PASS', f.checks, 'checks')
