"""Route A #117. One public package for all finite simple arrow types."""
from functools import cache

from cancellation import (I, J, O, S, X, Y, abort, all_t, arr, at, call, checked,
                          ensure, f, gen, iid, lam, layer, nf, pack, same, w)


B = f.Bool


@cache
def level(n):
    return B if not n else arr(level(n-1), level(n-1))


@cache
def default(n):
    return f.true if not n else f.identity(level(n-1))


def bind(types, body):
    if not types:
        return body()
    return lam(types[0], lambda x: bind(types[1:], lambda *xs: body(x, *xs)))


def operations(c):
    return arr(B, c), arr(c, B), arr(c, c, c), arr(arr(c, c), c)


def handler(a):
    return all_t(lambda z: all_t(lambda c:
        arr(arr(z, c), *(arr(z, op) for op in operations(c)), a)))


T = all_t(lambda a: arr(handler(a), a))


def interface(n, broken=False):
    # C is a Church tuple with slots of types E_0 to E_n.
    slots = tuple(level(i) for i in range(n+1))
    c = all_t(lambda a: arr(arr(*slots, a), a))

    def tuple_of(values):
        return gen(lambda a: lam(arr(*slots, a), lambda h: call(h, *values)))

    get = [lam(c, lambda p: at(p, t, bind(slots, lambda *xs: xs[i])))
           for i, t in enumerate(slots)]
    put = [lam(t, lambda x: tuple_of([x if i == k else default(k)
                                     for k in range(n+1)]))
           for i, t in enumerate(slots)]

    def act(g, b):
        return tuple_of([call(get[i+1], g, call(get[i], b))
                         if not broken or i != n-1 else default(i)
                         for i in range(n)] + [default(n)])

    def create(h):
        return tuple_of([default(0)] + [
            lam(slots[i], lambda x: call(get[i], call(h, call(put[i], x))))
            for i in range(n)])

    ops = put[0], get[0], bind([c, c], act), lam(arr(c, c), create)
    for op, ty in zip(ops, operations(c), strict=True):
        checked(op, ty)
    return c, get, put, ops


def codec(n, c, ops):
    # The only information available on decoding is the abstract operations.
    enc, dec, act, create = ops
    for i in range(n):
        up = lam(level(i+1), lambda g: call(create, lam(c, lambda a:
            call(enc, call(g, call(dec, a))))))
        down = lam(c, lambda a: lam(level(i), lambda x:
            call(dec, call(act, a, call(enc, x)))))
        enc, dec = up, down
    return enc, dec


def maps(n, broken):
    c, get, put, ops = interface(n, broken)
    t = level(n)
    if not broken:
        for i in range(n+1):
            enc, dec = codec(i, c, ops)
            checked(enc, arr(level(i), c))
            checked(dec, arr(c, level(i)))
            ensure(same(call(get[i], call(enc, w)), w), 'write/read at level')
            ensure(same(call(dec, w), call(get[i], w)), 'read on a free tuple')

    def send(k, z):
        return lam(arr(z, t), lambda j: at(at(k, z), c,
            lam(z, lambda x: call(put[n], call(j, x))),
            *(f.const(z, op) for op in ops)))

    def receive(s, z, v):
        def use(g, *methods):
            def answer(x):
                _, decoder = codec(n, v, [call(h, x) for h in methods])
                return call(decoder, call(g, x))
            return at(s, z, lam(z, answer))
        return bind([arr(z, v), *(arr(z, op) for op in operations(v))], use)

    e = lam(layer(t), lambda p: gen(lambda a:
        lam(handler(a), lambda k: at(p, a, gen(lambda z: send(k, z))))))
    d = lam(T, lambda r: gen(lambda y:
        lam(all_t(lambda z: arr(arr(z, t), y)), lambda s:
            at(r, y, gen(lambda z: gen(lambda v: receive(s, z, v)))))))
    checked(e, arr(layer(t), T))
    checked(d, arr(T, layer(t)))
    result = call(d, call(e, w))
    checked(nf(result), layer(t), [], {w: layer(t)})
    ensure(same(result, w) != broken, 'free package')
    probe = at(call(d, call(e, pack(t, X, J))), Y, S)
    checked(probe, Y, [X, Y], {J: arr(X, t), S: all_t(lambda z: arr(arr(z, t), Y))})
    ensure(same(probe, at(S, X, J)) != broken, 'free handler and map')
    return e, d


def trees(n):
    if not n:
        yield B
    else:
        for i in range(n):
            for l in trees(i):
                for r in trees(n-i-1):
                    yield arr(l, r)


def height(t):
    if t == B:
        return 0
    return 1 + max(height(t[1]), height(t[2]))


def narrow(t, n):
    # A split into E_n, with padding when the left and right heights differ.
    if not n:
        ensure(t == B, 'not a leaf')
        return f.identity(B), f.identity(B)
    u = level(n-1)
    if t == B:
        e, d = narrow(t, n-1)
        return (lam(B, lambda x: f.const(u, call(e, x))),
                lam(level(n), lambda h: call(d, call(h, default(n-1)))))
    a, b = t[1:]
    ea, da = narrow(a, n-1)
    eb, db = narrow(b, n-1)
    return (lam(t, lambda h: lam(u, lambda x: call(eb, call(h, call(da, x))))),
            lam(level(n), lambda h: lam(a, lambda x: call(db, call(h, call(ea, x))))))


def lift(a, b, morphism):
    return lam(layer(a), lambda p: gen(lambda y:
        lam(all_t(lambda z: arr(arr(z, b), y)), lambda k:
            at(p, y, gen(lambda z: lam(arr(z, a), lambda j:
                at(k, z, lam(z, lambda x: call(morphism, call(j, x))))))))))


def asymmetric(t, pair):
    n = height(t)
    e, d = narrow(t, n)
    checked(e, arr(t, level(n)))
    checked(d, arr(level(n), t))
    ensure(same(call(d, call(e, w)), w), 'padded split')
    send, back = pair
    up, down = lift(t, level(n), e), lift(level(n), t, d)
    out = call(down, call(back, call(send, call(up, w))))
    checked(out, layer(t), [], {w: layer(t)})
    ensure(same(out, w), 'lifted split on asymmetric tree')


def proper(t):
    children = () if t[0] == 'T' else (t[2],) if t[0] == 'all' else t[1:]
    for child in children:
        yield child
        yield from proper(child)


def bound(t):
    # After specialization of free variables to I, count PER classes from above.
    if t[0] == 'T':
        return 1
    if t == B:
        return 2
    if t[0] == 'arr':
        return bound(t[2]) ** bound(t[1])
    # Each remaining universal prefix in a proper subtree ends in free A.
    body, quantified = t, set()
    while body[0] == 'all':
        quantified.add(body[1])
        body = body[2]
    while body[0] == 'arr':
        body = body[2]
    ensure(body[0] == 'T' and body[1] not in quantified, 'unknown universal')
    return 1


def tags():
    # L splits into G(T) via a constant map when T is inhabited.
    tag_type = all_t(lambda a: arr(all_t(lambda _: a), a))
    seed = gen(lambda a: lam(handler(a), lambda k: at(at(k, O), I,
        *(abort(t) for t in (I, *operations(I))))))
    checked(seed, T)
    e = lam(tag_type, lambda t: gen(lambda a:
        lam(all_t(lambda z: arr(arr(z, T), a)), lambda s:
            at(t, a, gen(lambda z: at(s, z, f.const(z, seed)))))))
    d = lam(layer(T), lambda v: gen(lambda a: lam(all_t(lambda _: a), lambda h:
        at(v, a, gen(lambda z: f.const(arr(z, T), at(h, z)))))))
    checked(e, arr(tag_type, layer(T)))
    checked(d, arr(layer(T), tag_type))
    ensure(same(call(d, call(e, w)), w), 'tag retraction')

    b, a, k = ('T', 'b'), ('T', 'a'), ('v', 'k')
    for p in [a, I, O, arr(b, b), layer(b), b]:
        tagged = gen(lambda r: lam(all_t(lambda _: r), lambda h: at(h, p)))
        checked(tagged, tag_type, [a, b])
        recovered = call(d, call(e, tagged))
        q = at(recovered, a, k)
        checked(q, a, [a, b], {k: all_t(lambda _: a)})
        ensure(same(q, at(k, p)), 'tag was changed')
        ensure(same(q, at(k, b)) == (p == b), 'literal vs compound')
    # V=L instead of B allows a field itself to fail the candidate test.
    value = gen(lambda r: lam(all_t(lambda _: r), lambda h: at(h, b)))
    g = f.const(I, value)
    checked(g, arr(I, tag_type), [b])
    ensure(same(at(call(g, iid), a, k), at(k, b)), 'higher rank field')


if __name__ == '__main__':
    pairs = {}
    for n in range(5):
        f.steps = 0
        pairs[n] = maps(n, False)
        if n:
            maps(n, True)
    print('PASS five towers, tuple projections, open packages and maps, four broken actions')
    total = 0
    for n in range(4):
        for t in trees(n):
            f.steps = 0
            asymmetric(t, pairs[height(t)])
            total += 1
    print('PASS', total, 'simple payloads through three arrows at the same carrier')
    bounds = [bound(t) for t in proper(T)]
    ensure(max(bounds) == 2, 'subtree bound')
    print('PASS', len(bounds), 'proper subtree occurrences, max PER bound two')
    tags()
    print('PASS free tag split, literal and compound names, higher rank control')
