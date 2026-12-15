"""Route A #117. Test a family of operations on one free input."""
from private import B, level, codec, operations
from reflection import (P, I, X, O, f, arr, gen, all_t, at, call, lam, bind, checked,
                        w, same, ensure, iid, count, shift, layer, pack, abort,
                        existential)


def step(i):
    # E_i <= E_(i+1). At higher levels lift the same pair through the arrow.
    if not i:
        return (lam(B, lambda b: f.const(B, b)),
                lam(level(1), lambda y: call(y, f.true)))
    c, d = step(i-1)
    def lift(i, j, a, b):
        return lam(level(a), lambda v: lam(level(b-1), lambda x:
                   call(i, call(v, call(j, x)))))
    return lift(c, d, i, i+1), lift(d, c, i+1, i)


def tower(n):
    u = level(n)
    base = f.identity(B)
    up, down = base, base
    for i in range(n):
        c, d = step(i)
        checked(c, arr(level(i), level(i+1)))
        checked(d, arr(level(i+1), level(i)))
        ensure(same(call(d, call(c, w)), w), 'padding')
        up = lam(B, lambda x: call(c, call(up, x)))
        down = lam(level(i+1), lambda y: call(down, call(d, y)))
    act = bind([u, u], lambda v, x: call(c, call(v, call(d, x))))
    make = lam(arr(u, u), lambda g: lam(level(n-1), lambda x:
               call(d, call(g, call(c, x)))))
    return up, down, act, make


def signature(p):
    return all_t(lambda a: arr(arr(*operations(p), a), a))


def reader(n):
    u = level(n)
    methods = tower(n)
    for m, a in zip(methods, operations(u), strict=True):
        checked(m, a)
    tab = gen(lambda a: lam(arr(*operations(u), a), lambda j: call(j, *methods)))
    def recover(p, h, x):
        return at(h, u, bind(operations(p), lambda *ops: call(codec(n, p, ops)[1], x)))
    r = gen(lambda p: bind([signature(p), p], lambda h, x: recover(p, h, x)))
    checked(r, all_t(lambda p: arr(signature(p), p, u)))
    checked(tab, signature(u))
    for i in range(n+1):
        e, d = codec(i, u, methods)
        checked(e, arr(level(i), u))
        checked(d, arr(u, level(i)))
        ensure(same(call(d, call(e, w)), w), 'recovered level')
        if i == n:
            ensure(same(e, f.identity(u)) and same(d, f.identity(u)), 'top')
    ensure(same(at(r, u, tab, w), w), 'reader')
    return tab, r


def erased(n):
    u = level(n)
    h, r = reader(n)
    sig = signature(P)
    lost = call(shift(sig, signature(u), signature(I), [f.const(I, w)]*count(sig),
                      [f.const(u, iid)]*count(sig, False)), h)
    checked(lost, signature(I), [], {w: u})
    result = at(r, I, lost, iid)
    checked(result, u, [], {w: u})
    ensure(not same(result, w), 'unexpected recovery')
    print('Depth', n, 'open input recovered, erasure failed')


def query(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b, b, B, a))


C = all_t(lambda a: arr(arr(query(a), a), a))
zero = gen(lambda a: lam(arr(query(a), a), lambda h:
           call(h, gen(lambda b: bind([arr(b, a), arr(a, b), b, b, B],
                lambda i, _, t, y, z: call(i, t))))))


def move(a, b, i, j, q):
    def body(z, l, r, c, d, tag):
        return call(i, at(q, z, lam(z, lambda t: call(j, call(l, t))),
                          lam(a, lambda t: call(r, call(i, t))), c, d, tag))
    return gen(lambda z: bind([arr(z, b), arr(b, z), z, z, B],
                               lambda *xs: body(z, *xs)))


def inject(n):
    def body(y, h, a, b, i, j, t, v, s):
        hd = lam(query(b), lambda q: call(j, call(h, move(b, a, i, j, q))))
        return call(i, at(s, b, at(y, b, hd), [t, v][n]))
    return lam(C, lambda y: gen(lambda a: lam(arr(query(a), a), lambda h:
               call(h, gen(lambda b: bind([arr(b, a), arr(a, b), b, b, B],
                            lambda *xs: body(y, h, a, b, *xs)))))))


def decode(y, a, k):
    t = arr(B, a)
    pad = lam(a, lambda u: f.const(B, u))
    left = lam(t, lambda x: call(x, f.true))
    right = lam(t, lambda x: call(x, f.false))
    default = at(y, a, k)
    h = bind([query(t), B], lambda p, b: at(b, a,
             call(left, at(p, a, pad, right, default, default, f.true)),
             call(k, move(t, a, left, pad, p))))
    return call(left, at(y, t, h))


pred = lam(C, lambda y: gen(lambda a: lam(arr(query(a), a), lambda k: decode(y, a, k))))
tag = lam(C, lambda y: at(y, B, lam(query(B), lambda p:
          at(p, B, f.identity(B), f.identity(B), f.true, f.false, f.false))))
push = [inject(0), inject(1)]


def merge(a, tables):
    if len(tables) == 1:
        return tables[0]
    rest = merge(a, tables[1:])
    return lam(C, lambda c: at(call(tag, c), a, call(tables[0], call(pred, c)),
                               call(rest, call(pred, c))))


def select(tab, n, i):
    def get(c):
        if i < n-1:
            c = call(push[0], c)
        for _ in range(i):
            c = call(push[1], c)
        return call(tab, c)
    return lam(C, get)


def test_index():
    for t, a in [(zero, C), (tag, arr(C, B)), (pred, arr(C, C))]:
        checked(t, a)
    for i, b in enumerate([f.true, f.false]):
        checked(push[i], arr(C, C))
        actual = call(push[i], w)
        ensure(same(call(pred, actual), w), 'free predecessor')
        ensure(same(call(tag, actual), b), 'tag')
    for n in [1, 2, 3, 5]:
        tables = [('v', 'k'+str(i)) for i in range(n)]
        tab = merge(X, tables)
        env = {k: arr(C, X) for k in tables}
        checked(tab, arr(C, X), [X], env)
        for i in range(n):
            chosen = select(tab, n, i)
            checked(chosen, arr(C, X), [X], env)
            ensure(same(chosen, tables[i]), 'coordinate')
            if n > 1:
                ensure(not same(chosen, tables[i-1]), 'wrong slot')
    print('Index operations and arbitrary functions at 1, 2, 3 and 5 slots passed')


def star(t):
    if t[0] == 'T':
        return t
    if t[0] == 'arr':
        return arr(arr(C, star(t[1])), star(t[2]))
    return 'all', t[1], arr(layer(('T', t[1])), star(t[2]))


def empty(q):
    return pack(q, O, abort(q))


def translate(t, c, scope):
    # The current index is forwarded at a variable and rebound at an argument.
    def rec(term):
        return translate(term, c, scope)
    op = t[0]
    if op == 'v':
        return call(t, c)
    if op == 'lam':
        return 'lam', t[1], arr(C, star(t[2])), rec(t[3])
    if op == 'app':
        return call(rec(t[1]), lam(C, lambda b: translate(t[2], b, scope)))
    if op == 'gen':
        x = t[1]
        return 'gen', x, lam(layer(('T', x)), lambda m:
                              translate(t[2], c, scope | {x: m}))
    ensure(op == 'at', 'syntax')
    arg = t[2]
    witness = scope[arg[1]] if arg[0] == 'T' else empty(star(arg))
    return at(rec(t[1]), star(arg), witness)


def law(h, r, tables, u, check_open=True):
    v = star(u)
    tab_ty = star(f.sub(h, 'P', u))
    data = [lam(C, lambda b: translate(t, b, {})) for t in tables]
    merged = merge(tab_ty, data)
    ct = {t: arr(C, tab_ty) for t in tables if t[0] == 'v'}
    rt = all_t(lambda p: arr(*[f.sub(h, 'P', p)]*len(tables), p, u))
    if r[0] == 'v':
        ct[r] = arr(C, star(rt))
    checked(merged, arr(C, tab_ty), [], ct)
    compiled = translate(r, zero, {})
    checked(compiled, star(rt), [], ct)
    def unpack(p, k, x):
        methods = [select(k, len(tables), i) for i in range(len(tables))]
        return at(compiled, p, empty(p), *methods, f.const(C, x))
    read = gen(lambda p: bind([arr(C, star(f.sub(h, 'P', p))), p],
                              lambda k, x: unpack(p, k, x)))
    checked(read, all_t(lambda p: arr(arr(C, star(f.sub(h, 'P', p))), p, v)), [], ct)
    actual = at(read, v, merged, w)
    checked(actual, v, [], ct | {w: v})
    expected = translate(at(r, u, *tables, w), zero, {})
    expected = f.sub(expected, 'w', f.const(C, w))
    ensure(same(actual, expected), 'packed read')
    ensure(same(actual, w) == check_open, 'open premise')
    return v, merged, read, ct


def choice(p):
    return all_t(lambda a: arr(arr(arr(B, p), a), arr(arr(p, p, B), a), a))


def two():
    # Both branches matter. The first embeds a Boolean as a constant function.
    # The other applies a function to the value of a constant at true.
    u = arr(B, B)
    i = lam(B, lambda x: f.const(B, x))
    a = bind([u, u], lambda v, x: call(v, call(x, f.true)))
    def branch(num):
        return gen(lambda y: bind([arr(arr(B, u), y), arr(arr(u, u, B), y)],
                   lambda l, r: call([l, r][num], [i, a][num])))
    tables = [branch(0), branch(1)]
    def use(p, left, right, v, x):
        return at(left, B, lam(arr(B, p), lambda j:
            at(right, B, f.const(arr(B, p), f.false),
               lam(arr(p, p, B), lambda k: call(k, v, call(j, x))))),
            f.const(arr(p, p, B), f.false))
    r = gen(lambda p: bind([choice(p), choice(p), p, B],
                           lambda *xs: use(p, *xs)))
    checked(r, all_t(lambda p: arr(choice(p), choice(p), p, u)))
    for table in tables:
        checked(table, choice(u))
    for methods, ok in [(tables, True), (tables[::-1], False)]:
        ensure(same(at(r, u, *methods, w), w) == ok, 'source order')
        law(choice(P), r, methods, u, ok)
    # Reconstruct the two-operation identity via fresh extensions of the left
    # context. Terms k1,k2 are opaque there, p:P specializes to w:E.
    p, k1, k2 = [('v', name) for name in ('p', 'k1', 'k2')]
    ctx = {p: P, k1: choice(P), k2: choice(P)}
    q = at(r, P, k1, k2, p)
    checked(q, u, [P], ctx)
    raw = f.sub(q, 'P', u)
    for x, t in zip([p, k1, k2], [w, *tables], strict=True):
        raw = f.sub(raw, x[1], t)
    checked(raw, u, [], {w: u})
    ensure(same(raw, w), 'joint preimage')
    for v in [f.identity(B), f.const(B, f.true)]:
        for x in [f.identity(B), f.const(B, f.true)]:
            ensure(same(call(a, v, x), f.true), 'right operation on the clique')
    print('Two operations give a joint preimage. Swapping them fails')


def translation_controls():
    # Rebinding the index of the argument is necessary for term eta.
    c, k = ('v', 'c'), ('v', 'k')
    ty = arr(I, I)
    ctx = {k: arr(C, star(ty)), c: C}
    good = translate(lam(I, lambda x: call(k, x)), c, {})
    bad = lam(arr(C, star(I)), lambda x: call(k, c, f.const(C, call(x, c))))
    for term, ok in [(good, True), (bad, False)]:
        checked(term, star(ty), [], ctx)
        ensure(same(term, call(k, c)) == ok, 'term eta')
    # Type eta must forward the actual marker, not a default.
    ctx[k] = arr(C, star(I))
    good = translate(gen(lambda a: at(k, a)), c, {})
    bad = gen(lambda a: f.const(layer(a), at(call(k, c), a, empty(a))))
    for term, ok in [(good, True), (bad, False)]:
        checked(term, star(I), [], ctx)
        ensure(same(term, call(k, c)) == ok, 'type eta')
    beta = translate(at(gen(f.identity), ty, w), c, {})
    checked(beta, star(ty), [], {w: arr(C, star(ty)), c: C})
    ensure(same(beta, call(w, c)), 'beta')
    print('Both eta rules, compound substitution and two wrong translations passed')


def conditional(h, n):
    # Leave unknown premises opaque. Check the whole split before any replacement.
    u = existential(h)
    r = 'v', 'reader'
    tables = [('v', 'table'+str(i)) for i in range(n)]
    v, merged, read, ct = law(h, r, tables, u, False)
    def field(p):
        return arr(C, star(f.sub(h, 'P', p)))
    def hand(a):
        return all_t(lambda p: arr(layer(p), field(p), a))
    enc = lam(layer(v), lambda t: gen(lambda a: bind([layer(a), arr(C, hand(a))],
              lambda _, k: at(call(k, zero), v, t, merged))))

    def mapped(m, y, s, get):
        return at(m, y, gen(lambda z: lam(arr(z, v), lambda j:
                  at(s, z, lam(z, lambda x: get(call(j, x)))))))
    def decoder(t, y, s):
        def open_one(p):
            return bind([layer(p), field(p)], lambda m, k:
                at(m, y, gen(lambda z: lam(arr(z, p), lambda j:
                  at(s, z, lam(z, lambda x: at(read, p, k, call(j, x))))))))
        return at(t, y, empty(y), f.const(C, gen(open_one)))
    dec = lam(v, lambda t: gen(lambda y: lam(all_t(lambda z: arr(arr(z, v), y)),
              lambda s: decoder(t, y, s))))
    checked(enc, arr(layer(v), v), [], ct)
    checked(dec, arr(v, layer(v)), [], ct)
    result = call(dec, call(enc, w))
    checked(result, layer(v), [], ct | {w: layer(v)})
    expanded = gen(lambda y: lam(all_t(lambda z: arr(arr(z, v), y)),
           lambda s: mapped(w, y, s, lambda x: at(read, v, merged, x))))
    ensure(same(result, expanded) and not same(result, w), 'conditional equation')
    reduced = gen(lambda y: lam(all_t(lambda z: arr(arr(z, v), y)),
           lambda s: mapped(w, y, s, lambda x: x)))
    ensure(same(reduced, w), 'after premise')
    print('Complete package with', n, 'operation(s) and one stipulated identity')


if __name__ == '__main__':
    for n in range(1, 5):
        f.steps = 0
        erased(n)
    test_index()
    translation_controls()
    two()
    for i, t in enumerate([arr(P, I), choice(P), layer(arr(P, P))], 1):
        f.steps = 0
        conditional(t, i)
