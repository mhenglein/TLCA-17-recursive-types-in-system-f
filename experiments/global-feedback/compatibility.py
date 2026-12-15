"""Issue 117. Test the open transports and the compatibility obstruction."""
from itertools import product
from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam


def view(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b))


def handler(a):
    return all_t(lambda x: arr(arr(x, view(a)), a))


N = all_t(lambda a: arr(handler(a), a))


def move(a, b, up, down, v):
    # V(b) -> V(a)
    return gen(lambda y: lam(arr(y, a), lambda i: lam(arr(a, y), lambda p:
        at(v, y, lam(y, lambda z: call(down, call(i, z))),
           lam(b, lambda z: call(p, call(up, z)))))))


def restrict(a, b, up, down, k):
    # K(a) -> K(b)
    return gen(lambda x: lam(arr(x, view(b)), lambda t:
        call(down, at(k, x, lam(x, lambda z: move(a, b, up, down, call(t, z)))))))


def lift(a, k, t):
    return gen(lambda b: lam(arr(b, a), lambda i: lam(arr(a, b), lambda p:
        at(t, b, restrict(a, b, i, p, k)))))


C = gen(lambda x: lam(arr(x, N), lambda j: gen(lambda a: lam(handler(a), lambda k:
    at(k, x, lam(x, lambda y: lift(a, k, call(j, y))))))))


def terms():
    ty = all_t(lambda x: arr(arr(x, N), N))
    ensure(not f.free(C) and alpha(f.infer(C, set(), {})) == alpha(ty), 'type of C')
    f.passed('closed System F constructor')

    def pair_type(a, b):
        return all_t(lambda y: arr(arr(a, b, y), y))

    def pair(a, b, x, y):
        return gen(lambda r: lam(arr(a, b, r), lambda k: call(k, x, y)))

    def test(a, b, k, l, u, v, body, wrong=False):
        # Closed functions use a default on the unused coordinate.
        # The graph argument uses bottom there.
        w = pair_type(a, b)
        left = lam(w, lambda p: at(p, a, lam(a, lambda x: f.const(b, x))))
        right = lam(w, lambda p: at(p, b, f.const(a, identity(b))))
        i = lam(a, lambda x: pair(a, b, x, v))
        j = lam(b, lambda y: pair(a, b, u, y))

        def step(x, t):
            p = at(k, x, lam(x, lambda z: move(a, w, left, i, call(t, z))))
            q = at(l, x, lam(x, lambda z: move(b, w, right, j, call(t, z))))
            return pair(a, b, p, q)

        h = gen(lambda x: lam(arr(x, view(w)), lambda t: step(x, t)))
        if wrong:
            i = f.const(a, pair(a, b, u, v))
        return body(w, h, i, j, left, right)

    def close(body, wrong=False):
        return gen(lambda a: gen(lambda b: lam(handler(a), lambda k: lam(handler(b), lambda l:
            lam(a, lambda u: lam(b, lambda v: test(a, b, k, l, u, v,
                lambda *args: body(a, b, k, l, *args), wrong)))))))

    def first(a, b, k, l, w, h, i, j, p, q):
        return restrict(w, a, i, p, h)

    def second(a, b, k, l, w, h, i, j, p, q):
        return restrict(w, b, j, q, h)

    def original(a, b, k, l, *_):
        return k

    def result_type(side):
        return all_t(lambda a: all_t(lambda b: arr(handler(a), handler(b), a, b, handler(side(a, b)))))

    ta, tb = result_type(lambda a, b: a), result_type(lambda a, b: b)
    f.check('left handler at its own type', close(first), close(original), ta)
    f.check('right handler at its own type', close(second), close(lambda a, b, k, l, *_: l), tb)
    f.check('losing an input breaks cancellation', close(first, True), close(original), ta, False)

    def observe(a, b, k, l, w, h, i, j, p, q):
        return lam(N, lambda v: at(lift(w, h, v), a, i, p))

    def expected(a, b, k, l, *_):
        return lam(N, lambda v: at(v, a, k))

    t = all_t(lambda a: all_t(lambda b: arr(handler(a), handler(b), a, b, N, a)))
    f.check('observation on an arbitrary child', close(observe), close(expected), t)

    def inject(b, y):
        return gen(lambda d: f.const(arr(d, b), lam(arr(b, d), lambda l: call(l, y))))

    def compare(a, b, x, up, down, k, y, reduced):
        if reduced:
            return call(down, at(k, x, f.const(x, inject(a, call(up, y)))))
        return at(restrict(a, b, up, down, k), x, f.const(x, inject(b, y)))

    def test_map(reduced):
        return gen(lambda a: gen(lambda b: gen(lambda x:
            lam(arr(b, a), lambda up: lam(arr(a, b), lambda down:
                lam(handler(a), lambda k: lam(b, lambda y:
                    compare(a, b, x, up, down, k, y, reduced))))))))

    ty = all_t(lambda a: all_t(lambda b: all_t(lambda x:
        arr(arr(b, a), arr(a, b), handler(a), b, b))))
    f.check('candidate maps on open constant tests', test_map(False), test_map(True), ty)


def fixed_handler():
    # A finite run of the raw formula. The insertion retains its value
    # independently of which h later reads that slot.
    def eps(i):
        return lambda v: lambda j: (lambda h: v if i == j else 0)

    def proj(i, h):
        return lambda q: q(i)(h)

    def move_raw(up, down, v):
        return lambda d, u, l: v(d, lambda x: down(u(x)), lambda y: l(up(y)))

    def k(z, t):
        return lambda i: lambda h: h(z, lambda x: move_raw(proj(i, h), eps(i), t(x)))

    def restricted(i, h, z, t):
        return proj(i, h)(k(z, lambda x: move_raw(eps(i), proj(i, h), t(x))))

    def evaluator(m):
        return lambda z, t: m[t(z)(z, lambda v: 1-v, lambda v: v)]

    handlers = list(map(evaluator, product((0, 1), repeat=2)))
    for i, h, x, z in product(range(2), handlers, range(2), range(2)):
        t = lambda y: lambda d, u, l: l(u(x ^ y ^ d))
        ensure(restricted(i, h, z, t) == h(z, t), 'fixed handler changed an answer')
    f.passed('one handler transports all later choices in both slots')

    # rows[i][h] records a failed check of child i at h. Test arbitrary
    # choices of children and all 2 by 3 tables of failures.
    menus = [[s for s in range(4) if mask >> s & 1] for mask in range(1, 16)]
    misses = cases = 0
    for rows, menu in product(product(range(8), repeat=2), menus):
        cases += 1
        good = any(all(rows[i] == 0 for i in range(2) if s >> i & 1) for s in menu)

        def rejected(probes):
            return all(any((s >> i & 1) and (rows[i] >> probes[i] & 1)
                           for i in range(2)) for s in menu)

        reject = any(rejected(p) for p in product(range(3), repeat=2))
        ensure(reject != good, 'independent tests')
        if reject and not any(rejected((x, x)) for x in range(3)):
            misses += 1
    ensure(misses > 0, 'no separate-answer failures')
    f.passed(cases, 'choice tables, one shared test missed', misses)


def incidence():
    # Represent a union of private points by just its keys. Check existence of
    # *any* anchor-preserving monotone map, allowing non-injective maps.
    def structure(code):
        size = len(code)
        left = [frozenset(('l', ('L', n))) for n in range(size)]
        right = [frozenset(('r', ('R', n))) for n in range(size)]
        caps = [frozenset(('cl',)).union(*left), frozenset(('cr',)).union(*right)]
        edges = [[x | y | {0} for x, y in zip(left, right)],
                 [x | y | {1} for x, y in zip(left, right[1:])],
                 [x | right[b] | {2} for x, b in zip(left, code)]]
        return left, right, caps, edges

    def possible(src, dst, colour=True):
        l, r, caps, es = structure(src)
        a, b, top, fs = structure(dst)
        anchors = {'l', 'r', 'cl', 'cr', 0, 1, 2, ('L', 0)}
        anchors.add('base')
        points = [frozenset(), *(frozenset([t]) for t in sorted(anchors, key=repr))]

        def legal(vertices):
            return points + [v | {'base'} for v in vertices]

        domain = legal([*l, *r, *caps, *sum(es, [])])
        target = legal([*a, *b, *top, *sum(fs, [])])
        if not colour:
            anchors.remove(2)
        options = {x: [y for y in target if x & anchors <= y] for x in domain}
        # Use all comparable pairs to prune. Any surviving total assignment
        # satisfies the literal monotonicity and key conditions.
        chosen = {}

        def extend():
            if len(chosen) == len(domain):
                return True

            def valid(x, y):
                return all((not u <= x or v <= y) and (not x <= u or y <= v)
                           for u, v in chosen.items())
            rows = ((x, [y for y in options[x] if valid(x, y)])
                    for x in domain if x not in chosen)
            x, ys = min(rows, key=lambda p: len(p[1]))
            for y in ys:
                chosen[x] = y
                if extend():
                    return True
                del chosen[x]
            return False
        return extend()

    cases = 0
    for n in range(2, 5):
        codes = list(product(range(2), repeat=n))
        for src, dst in product(codes, repeat=2):
            ensure(possible(src, dst) == (src == dst), 'cross-map ' + str((src, dst)))
            cases += 1
    f.passed(cases, 'pairs of finite incidence orders, only equal codes survive')
    ensure(possible((0, 1), (1, 1), False), 'control should collapse codes')
    f.passed('removing the colour marker admits a false pair')


def supports():
    # One marker t. Bit m in an arrow table means that list m suffices
    # to return t. Inputs are subsets of three tokens. Recovering the
    # same marker at two indices need not suffice without a shared list.
    groups = [[] for _ in range(8)]
    hits = []

    def witnesses(table, value):
        return {m for m in range(8) if table >> m & 1 and m & value == m}

    for table, value in product(range(256), range(8)):
        lists = witnesses(table, value)
        if lists:
            hits.append((table, value))
        for m in lists:
            groups[m].append((table, value))
    for m, pairs in enumerate(groups):
        tables, values = map(set, zip(*pairs))
        for table, value in product(tables, values):
            ensure(m in witnesses(table, value), 'cross application lost its witness')
    ensure(any(not witnesses(t, y) for (t, _), (_, y) in product(hits, repeat=2)),
           'expected a mismatch without shared support')
    f.passed(len(hits), 'successful finite applications, shared lists suffice across indices')

    codes = list(product(range(2), repeat=3))
    messages = {i: set(enumerate(i)) for i in codes}
    for i, j, tests in product(codes, codes, range(512)):
        out = messages[i] if tests == 511 else set()
        has_bound = any(out <= msg for k, msg in messages.items() if k != j)
        ensure(has_bound == (i != j or tests != 511), 'forbidden message')
    f.passed(len(codes)**2 * 512, 'message pairs and nine-marker test outcomes')


if __name__ == '__main__':
    try:
        terms()
        fixed_handler()
        incidence()
        supports()
    except (TimeoutError, RecursionError):
        raise SystemExit('UNKNOWN normalizer limit')
    print('PASS', f.checks, 'checks,', f.steps, 'contractions')
