"""Open equations and finite counterchecks for notes/global-evaluation.md."""
from itertools import product

from maps import O
from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam

M = all_t(lambda y: arr(arr(O, y), y, y))


def reader(a):
    return arr(O, a)


def lift(p, fn):
    return lam(O, lambda r: call(fn, call(p, r)))


def algebra(a):
    return all_t(lambda x: arr(M, arr(x, O), reader(a), a))


def q(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b, algebra(a), a))


T = all_t(lambda a: arr(arr(q(a), a), a))


def move(a, b, up, down, t):
    def step(k):
        return gen(lambda x: lam(M, lambda m: lam(arr(x, O), lambda u:
            lam(reader(b), lambda p: call(down, at(k, x, m, u, lift(p, up)))))))
    return gen(lambda z: lam(arr(z, a), lambda u: lam(arr(a, z), lambda v:
        lam(z, lambda d: lam(algebra(a), lambda k: call(up, at(t, z,
            lam(z, lambda x: call(down, call(u, x))),
            lam(b, lambda x: call(v, call(up, x))), d, step(k))))))))


def store(x, m, u, p, a, h, b, up, down):
    evaluate = lam(T, lambda t: call(up, at(t, b, lam(q(b), lambda w:
        call(down, call(h, move(a, b, up, down, w)))))))
    return f.const(b, lam(algebra(a), lambda k: at(k, x, m, u, lift(p, evaluate))))


def encode(x, m, u, p):
    return gen(lambda a: lam(arr(q(a), a), lambda h: call(h,
        gen(lambda b: lam(arr(b, a), lambda up: lam(arr(a, b), lambda down:
            store(x, m, u, p, a, h, b, up, down)))))))


def bind(fn):
    return gen(lambda x: lam(M, lambda m: lam(arr(x, O), lambda u:
        lam(reader(T), lambda p: fn(x, m, u, p)))))


def domain(a):
    return all_t(lambda x: arr(M, arr(x, O), reader(T), a))


E = bind(encode)


def read(t, x, r, k):
    w = arr(arr(r, r, r), r)

    def pair(u, v):
        return lam(arr(r, r, r), lambda d: call(d, u, v))

    dup = lam(r, lambda y: pair(y, y))
    fst = lam(w, lambda y: call(y, lam(r, lambda u: f.const(r, u))))
    snd = lam(w, lambda y: call(y, f.const(r, identity(r))))
    ask = gen(lambda b: f.const(M, f.const(arr(b, O),
        lam(reader(w), lambda p: call(p, x)))))
    step = lam(q(w), lambda p: pair(
        call(fst, at(p, r, dup, snd, at(t, r, k), ask)),
        call(k, move(r, w, fst, dup, p))))
    return call(fst, at(t, w, step))


D = lam(T, lambda t: lam(O, lambda x:
    gen(lambda r: lam(arr(q(r), r), lambda k: read(t, x, r, k)))))


def run(a, seed, k):
    h = lam(q(a), lambda u: at(u, a, identity(a), identity(a), seed, k))
    return lam(T, lambda t: at(t, a, h))


def step(y):
    return all_t(lambda x: arr(M, arr(x, T), arr(x, y), y))


def observe(x, u, p):
    return lam(x, lambda z: call(p, call(u, z)))


M0 = gen(lambda a: f.const(arr(O, a), identity(a)))


def recursor(wrong=False):
    def loop(y, g):
        a = arr(T, y)
        start = f.const(T, at(g, O, M0, lam(O, lambda o: at(o, T)),
                               lam(O, lambda o: at(o, y))))

        def apply(x, m, u, s, t):
            j = observe(x, u, call(D, t))
            r = lam(x, lambda z: call(observe(x, u, s), z, t if wrong else call(j, z)))
            return at(g, x, m, j, r)

        k = gen(lambda x: lam(M, lambda m: lam(arr(x, O), lambda u:
            lam(reader(a), lambda s: lam(T, lambda t: apply(x, m, u, s, t))))))
        return lam(T, lambda t: call(run(a, start, k), t, t))
    return gen(lambda y: lam(step(y), lambda g: loop(y, g)))


def syntax():
    for name, term, ty in [('store', E, domain(T)), ('read', D, arr(T, reader(T))),
                           ('answer', recursor(), all_t(lambda y: arr(step(y), T, y)))]:
        ensure(not f.free(term) and alpha(f.infer(term, set(), {})) == alpha(ty), name)
    f.check('exact reader', bind(lambda *args: call(D, at(E, *args))),
            bind(lambda x, m, u, p: p), domain(reader(T)))
    for wrong in (False, True):
        op = recursor(wrong)

        def target(x, m, u, p):
            j = observe(x, u, p)
            return gen(lambda y: lam(step(y), lambda g: at(g, x, m, j,
                lam(x, lambda z: at(op, y, g, call(j, z))))))

        f.check('parent reused' if wrong else 'open branch', bind(lambda *args:
            gen(lambda y: lam(step(y), lambda g: at(op, y, g, at(E, *args))))), bind(target),
            domain(all_t(lambda y: arr(step(y), y))), not wrong)


def diagonal():
    p, u, h, x = (('v', name) for name in ('p', 'u', 'h', 'x'))
    ctx = dict(p=reader(T), u=arr(T, O), h=arr(T, T), x=T)
    section = lam(reader(T), lambda w: at(E, O, M0, identity(O), w))
    f.check('section', call(D, call(section, p)), p, reader(T), ctx=ctx)
    # The hypothetical equality would have to supply p(u x) = x.
    put = lam(arr(T, T), lambda a: call(section, lift(p, a)))
    get = lam(T, lambda t: observe(T, u, call(D, t)))
    focus = call(get, call(put, h), x)
    f.check('postcomposition', focus, call(h, call(p, call(u, x))), T, ctx=ctx)
    f.check('without the premise', focus, call(h, x), T, False, ctx)
    loop = lam(T, lambda t: call(h, call(get, t, t)))
    z = call(loop, call(put, loop))
    f.check('no fixed point', z, call(h, z), T, False, ctx)


def domains():
    graphs = range(4)
    candidates = [frozenset([0] + [x for x in range(1, 4) if bits & (1 << (x-1))])
                  for bits in range(8)]
    maps = [j for j in product(graphs, repeat=4)
            if all(j[x] & j[y] == j[x] for x in graphs for y in graphs if x & y == x)]
    counts = [0] * 5

    def box(x):
        return x, 0

    for mask in range(1, 256):
        menu = [c for i, c in enumerate(candidates) if mask & (1 << i)]
        meet = frozenset.intersection(*menu)
        least = meet in menu
        # Localize two labels. The second is unrestricted and includes {0}.
        legal = [o for o in product(graphs, repeat=2) if all(o[0] in q for q in menu)
                 and all(o[1] in q for q in candidates)]
        usable = any(all(box(x) in legal for x in q) for q in menu)
        ensure(usable == least, 'least choice')
        counts[int(least)] += 1
        for j in maps:
            ensure(all(j[box(x)[0]] == j[x] for x in graphs), 'raw recovery')
            for target in candidates:
                if any(all(j[x] in target for x in q) for q in menu):
                    ensure(all(j[o[0]] in target for o in legal), 'reader')
                    counts[2+int(usable)] += 1
                    if usable and any(j[x] not in target for q in menu for x in q):
                        counts[4] += 1
    missing, found, fail, ok, strict = counts
    ensure(missing and strict and ok and fail, 'no control')
    print('PASS', found, 'menus with least,', missing, 'without,',
          ok, 'successes,', fail, 'failures,', strict, 'fail if tested on the union')


def two_choices():
    # a,d,e are bits 1,2,4. The target has bottom, w and v in order.
    y = 1
    menu = [(0, 3), (0, 5)]
    j = [2 if x & 6 else int(bool(x & 1)) for x in range(8)]
    target = {0, 2}
    ensure(all(j[x] in target for q in menu for x in q) and j[y] not in target,
           'required counterexample')
    ensure(all(j[x] <= j[z] for x in range(8) for z in range(8) if x & z == x),
           'map order')
    # Compare the lower edge of a square with its two opposite corners.
    # Test p,u on each comparable pair y <= z, with z in the chosen Q.
    pairs = [(a, b) for a in range(4) for b in range(4) if a & b == a]
    readers = [p for p in product(range(3), repeat=4)
               if all(p[a] <= p[b] for a, b in pairs)]
    for allowed, expected in [({0, 2}, 0), ({0, 3}, 6)]:
        hits = 0
        for p in readers:
            if any(p[x] not in target for x in allowed):
                continue
            hits += sum(b in allowed and p[a] == j[y] and p[b] == j[3] for a, b in pairs)
        ensure(hits == expected, 'downward closure')
        print('PASS', sorted(allowed), hits, 'factorizations on the pair')


if __name__ == "__main__":
    syntax()
    diagonal()
    domains()
    two_choices()
    print('PASS', f.steps, 'contractions')
