"""Issue 117. Open System F field tests, then a separate finite menu test."""
from itertools import product

from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam

O = f.O
L = all_t(lambda y: arr(all_t(lambda _: y), y))


def tag(x):
    return gen(lambda y: lam(all_t(lambda _: y), lambda k: at(k, x)))


def reader(a):
    return all_t(lambda z: arr(z, O, a))


def handler(a):
    return all_t(lambda _: arr(reader(a), a))


def q(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b, handler(a), a))


T = all_t(lambda a: arr(arr(q(a), a), a))


def lift(r, up):
    return gen(lambda z: lam(z, lambda x: lam(O, lambda o: call(up, at(r, z, x, o)))))


def move(a, b, up, down, t):
    def step(k):
        return gen(lambda x: lam(reader(b), lambda p:
            call(down, at(k, x, lift(p, up)))))
    return gen(lambda z: lam(arr(z, a), lambda u: lam(arr(a, z), lambda v:
        lam(z, lambda d: lam(handler(a), lambda k: call(up, at(t, z,
            lam(z, lambda x: call(down, call(u, x))),
            lam(b, lambda x: call(v, call(up, x))), d, step(k))))))))


def store(x, p, a, h, b, up, down):
    apply = lam(T, lambda t: call(up, at(t, b, lam(q(b), lambda w:
        call(down, call(h, move(a, b, up, down, w)))))))
    return f.const(b, lam(handler(a), lambda k: at(k, x, lift(p, apply))))


E = gen(lambda x: lam(reader(T), lambda p: gen(lambda a: lam(arr(q(a), a), lambda h:
    call(h, gen(lambda b: lam(arr(b, a), lambda u: lam(arr(a, b), lambda v:
        store(x, p, a, h, b, u, v)))))))))
root = lam(T, lambda t: at(t, L, lam(q(L), lambda w:
    at(w, L, identity(L), identity(L), tag(O), gen(lambda x: f.const(reader(L), tag(x)))))))


def read(t, z, x, o, r, k, wrong):
    w = arr(arr(r, r, r), r)

    def pair(u, v):
        return lam(arr(r, r, r), lambda d: call(d, u, v))

    dup = lam(r, lambda y: pair(y, y))
    fst = lam(w, lambda y: call(y, lam(r, lambda u: f.const(r, u))))
    snd = lam(w, lambda y: call(y, f.const(r, identity(r))))
    ask = gen(lambda _: lam(reader(w), lambda p: at(p, z, x, o)))
    step = lam(q(w), lambda p: pair(
        call(fst, at(p, r, dup, fst if wrong else snd, at(t, r, k), ask)),
        call(k, move(r, w, fst, dup, p))))
    return call(fst, at(t, w, step))


def decode(wrong=False):
    return lam(T, lambda t: gen(lambda z: lam(z, lambda x: lam(O, lambda o:
        gen(lambda r: lam(arr(q(r), r), lambda k: read(t, z, x, o, r, k, wrong)))))))


def fields():
    for term, ty in [(E, all_t(lambda _: arr(reader(T), T))), (root, arr(T, L)),
                     (decode(), arr(T, reader(T)))]:
        ensure(not f.free(term) and alpha(f.infer(term, set(), {})) == alpha(ty), 'field type')
    f.passed('closed System F field operations')
    # Bind X and p outside both sides. The comparison still takes place
    # under both binders, with no substitution of a closed type or map.
    def observe(op):
        return gen(lambda x: lam(reader(T), lambda p: op(x, p, at(E, x, p))))

    f.check('same hidden type', observe(lambda x, p, t: call(root, t)),
            observe(lambda x, p, t: tag(x)), all_t(lambda _: arr(reader(T), L)))
    for wrong in (False, True):
        f.check('whole reader' if not wrong else 'wrong selector',
                observe(lambda x, p, t: call(decode(wrong), t)),
                observe(lambda x, p, t: p), all_t(lambda _: arr(reader(T), reader(T))),
                not wrong)


def menu_test():
    # Finite sets test just the interface between the two fields. No
    # beta-eta model is inferred from this enumeration. 0 denotes bottom.
    points = range(3)
    candidates = [{0}, {0, 1}, {0, 2}, {0, 1, 2}]
    menus = [[c for i, c in enumerate(candidates) if mask >> i & 1]
             for mask in range(16)]

    def valid(j, menu, target):
        return any(all(j[x] in target for x in q) for q in menu)

    def reads(p, menu, target):
        # An O argument evaluated at O must produce 0.
        return all(p[3*x] in target for q in menu for x in q)

    def decode_row(p, private):
        return tuple(p[3*x if private else x] for x in points)

    n = failures = 0
    for private, menu, target in product((True, False), menus, candidates):
        if not private and menu != candidates:
            continue
        for j in product(points, repeat=3):
            p = tuple(j[x if private else o] for x, o in product(points, repeat=2))
            ensure(decode_row(p, private) == j, 'lost raw map')
            # The label field rules out an empty menu on a typed output.
            admitted = bool(menu) and reads(p, menu, target)
            expected = valid(j, menu, target)
            n += 1
            if expected != admitted:
                ensure(private and len(menu) > 1 and expected, 'wrong domain test')
                failures += 1
        if menu:
            # Decoder safety for arbitrary passing readers. All entries
            # off the two axes are unused and unconstrained.
            for row in product(points, repeat=5):
                p = row[:4] + (None, None, row[4], None, None)
                if reads(p, menu, target):
                    ensure(valid(decode_row(p, private), menu, target), 'decoder')
    ensure(failures, 'missed two-choice counterexample')
    f.passed(n, 'encoder cases,', failures, 'mismatches, all on multiple private choices')
    j = tuple(points)
    p = tuple(j[x] for x, _ in product(points, repeat=2))
    menu = [{0}, set(points)]
    ensure(valid(j, menu, {0}) and not reads(p, menu, {0}), 'identity control')
    f.passed('identity separates one available choice from every choice')


def bounds():
    # A four-element diamond of observations, ordered by inclusion.
    # Enumerate monotone maps, including non-strict upper bounds. Enumerate
    # the legal records directly, independently of the RHS of (3).
    sets = [tuple(i for i in range(4) if mask >> i & 1) for mask in range(16)]
    points = range(4)

    def le(x, y):
        return (x & y) == x

    maps = [m for m in product(points, repeat=4)
            if all(le(m[x], m[y]) for x, y in product(points, repeat=2) if le(x, y))]
    cases = 0
    for target, menu in product((s for s in sets if 0 in s), sets[1:]):
        allowed = [{0} | {i for i in (1, 2) if i & mask} for mask in menu]
        records = [m for m in maps if any(all(m[x] in target for x in q) for q in allowed)]

        def compatible(vs):
            return any(all(le(v, upper) for v in vs) for upper in target)

        for left, right in product(sets, repeat=2):
            # The private tag of B forces that same tag on any upper
            # record. Each map must dominate every individual column.
            def contains(m):
                return all(le(v, m[x]) for i, vs in [(1, left), (2, right)]
                           for v in vs for x in points if i & x)

            joint = any(contains(m) for m in records)
            pick = any((not (k & 1) or compatible(left)) and
                       (not (k & 2) or compatible(right)) for k in menu)
            ensure(joint == pick, 'upper record')
            cases += 1
    f.passed(cases, 'record comparisons on arbitrary sets in the diamond')

    # A handler can inspect all three f values, even at an unused point.
    # Bit 0 is f(bottom), bits 1 and 2 are f(x0) and f(x1).
    choices = (0b011, 0b101)
    rows = (0b010, 0b100, 0b000)  # answer tags u0, u1, all other tags
    for target in ({0}, {0, 1}):
        def legal(row, q):
            return all(((row >> i) & 1) in target for i in range(3) if q >> i & 1)

        for k in product((0, 1), repeat=8):
            if all(k[m] in target for q in choices for m in range(8) if legal(m, q)):
                ensure(all(k[row] in target for row in rows), 'passing handler')
        if target == {0}:
            ensure(not any(all(legal(row, q) for row in rows) for q in choices),
                   'unexpected uniform choice')
    f.passed('iterator choices change with the answer, all 256 handlers tested')


if __name__ == '__main__':
    try:
        fields()
        menu_test()
        bounds()
    except (TimeoutError, RecursionError):
        raise SystemExit('UNKNOWN normalizer limit')
    print('PASS', f.checks, 'checks,', f.steps, 'contractions')
