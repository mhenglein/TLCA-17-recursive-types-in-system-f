"""Route A #117. Free marker queries and closure under intersection."""
from cancellation import (layer, f, O, I, J, X, Y, S, all_t, arr, at, checked, call,
                          ensure, gen, lam, lift, same, w, types)
from probe import mark
from private import bind, B


def bit(z):
    return arr(z, z, z)


def pick(z, i):
    return bind([z, z], lambda a, b: (a, b)[i])


def args(z, a):
    return [arr(z, a), arr(a, z), z, z, bit(z)]


def query(a):
    return all_t(lambda z: arr(*args(z, a), a))


C = all_t(lambda a: arr(arr(query(a), a), a))
zero = gen(lambda a: lam(arr(query(a), a), lambda h: call(h,
           gen(lambda z: bind(args(z, a), lambda i, _, x, y, k: call(i, x))))))


def move(a, b, i, j, q):
    def body(z, l, r, c, d, tag):
        return call(i, at(q, z, lam(z, lambda t: call(j, call(l, t))),
                          lam(a, lambda t: call(r, call(i, t))), c, d, tag))
    return gen(lambda z: bind(args(z, b), lambda *xs: body(z, *xs)))


def inject(n):
    def body(y, h, a, z, i, j, t, v, s):
        hd = lam(query(z), lambda q: call(j, call(h, move(z, a, i, j, q))))
        return call(i, call(s, at(y, z, hd), (t, v)[n]))
    return lam(C, lambda y: gen(lambda a: lam(arr(query(a), a), lambda h:
               call(h, gen(lambda z: bind(args(z, a), lambda *xs:
                    body(y, h, a, z, *xs)))))))


def decode(y, a, k):
    t = arr(B, a)
    pad = lam(a, lambda u: f.const(B, u))
    left = lam(t, lambda x: call(x, f.true))
    right = lam(t, lambda x: call(x, f.false))
    default = at(y, a, k)
    h = bind([query(t), B], lambda p, b: at(b, a,
             call(left, at(p, a, pad, right, default, default, pick(a, 0))),
             call(k, move(t, a, left, pad, p))))
    return call(left, at(y, t, h))


pred = lam(C, lambda y: gen(lambda a: lam(arr(query(a), a), lambda k: decode(y, a, k))))
tag = lam(C, lambda y: at(y, B, lam(query(B), lambda p:
          at(p, B, f.identity(B), f.identity(B), f.true, f.false, pick(B, 1)))))
push = [inject(0), inject(1)]
L = all_t(lambda a: arr(all_t(lambda z: a), a))
def row(a):
    return all_t(lambda z: arr(z, O, a))


Cell = all_t(lambda a: arr(a, row(a), a))
table = arr(C, Cell)
T = arr(table, L)
none = gen(lambda a: bind([a, row(a)], lambda t, _: t))
empty = f.const(C, none)


def some(z, v, o):
    return gen(lambda a: bind([a, row(a)], lambda _, h: at(h, z, v, o)))


def name(z):
    return gen(lambda a: lam(all_t(lambda _: a), lambda h: at(h, z)))


def cons(z, v, o, k):
    return lam(C, lambda c: at(call(tag, c), Cell, some(z, v, o), call(k, call(pred, c))))


def tail(k):
    return lam(C, lambda z: call(k, call(push[1], z)))


def read(t, wrong=False):
    return gen(lambda z: bind([z, O, table], lambda v, o, k:
               call(t, cons(z, v, o, empty if wrong else k))))


def store(d, p):
    return lam(table, lambda k: at(call(k, call(push[0], zero)), L, d,
               gen(lambda z: bind([z, O], lambda v, o: at(p, z, v, o, tail(k))))))


def reader(t, wrong=False):
    return lam(O, lambda o: at(read(t, wrong), I, gen(f.identity), o))


def handler(a):
    return all_t(lambda x: arr(arr(O, T), a))


def retrieve(t, wrong=False):
    return gen(lambda a: lam(handler(a), lambda h: at(call(t, empty), a,
               gen(lambda z: at(h, z, reader(t, wrong))))))


def pad(g):
    return gen(lambda z: f.const(z, g))


ctor = gen(lambda z: lam(arr(z, T), lambda j: store(name(z),
                           pad(lam(O, lambda o: call(j, at(o, z)))))))
decoder = lam(T, retrieve)
rc = all_t(lambda z: arr(arr(z, T), T))
rd = arr(T, all_t(lambda a: arr(handler(a), a)))
pack = bind([L, row(T)], store)
put = lam(arr(O, T), lambda g: store(name(I), pad(g)))
get = lam(T, reader)
root = lam(T, lambda t: call(t, empty))
run = lam(T, read)


def recover(label, r):
    for d, ans, ty in [(root, label, L), (run, r, row(T))]:
        result = call(d, call(pack, label, r))
        checked(result, ty, [], {label: L, r: row(T)})
        ensure(same(result, ans), 'independent fields')


def control():
    for i, flag in enumerate((f.true, f.false)):
        checked(push[i], arr(C, C))
        ensure(same(call(pred, call(push[i], w)), w), 'pred')
        ensure(same(call(tag, call(push[i], w)), flag), 'tag')
    for t, a in [(pred, arr(C, C)), (tag, arr(C, B)), (zero, C), (ctor, rc),
                 (decoder, rd), (root, arr(T, L)), (run, arr(T, row(T))),
                 (pack, arr(L, row(T), T)), (put, arr(arr(O, T), T)), (get, arr(T, O, T))]:
        checked(t, a)
    recover(J, S)
    ensure(same(call(get, call(put, w)), w), 'free reader')
    t = at(ctor, X, J)
    eq = at(call(decoder, t), Y, S)
    wrong = at(retrieve(t, True), Y, S)
    expected = at(S, X, lam(O, lambda o: call(J, at(o, X))))
    for u in [eq, wrong, expected]:
        checked(u, Y, [X, Y], {J: arr(X, T), S: handler(Y)})
    ensure(same(eq, expected) and not same(wrong, expected), 'tag with free reader')
    print('Free predecessor, both tags, independent label and reader, lost tail control')


def marked(field):
    default, m, n = [('v', s) for s in ['default', 'm', 'n']]
    scope = {X[1]: m, Y[1]: n}
    base = {default: all_t(field)}

    def tr(t):
        return mark(t, lambda _: default, scope, field)

    def ty(t):
        return lift(t, field)

    for term, typ in [(ctor, rc), (decoder, rd), (put, arr(arr(O, T), T)),
                      (get, arr(T, O, T))]:
        checked(tr(term), ty(typ), [], base)
    result = at(call(tr(decoder), at(tr(ctor), X, m, J)), Y, n, S)
    expected = at(S, X, m, lam(ty(O), lambda o: call(J, at(o, X, m))))
    wrong = at(S, X, m, lam(ty(O), lambda o: call(J, at(o, X, at(default, X)))))
    env = base | {m: field(X), n: field(Y), J: arr(X, ty(T)), S: ty(handler(Y))}
    for t in [result, expected, wrong]:
        checked(t, Y, [X, Y], env)
    ensure(same(result, expected) and not same(result, wrong), 'variable marker')
    for d, ans, typ in [(root, J, L), (run, S, row(T))]:
        result = call(tr(d), call(tr(pack), J, S))
        checked(result, ty(typ), [],
                base | {J: ty(L), S: ty(row(T))})
        ensure(same(ans, result), 'both marked fields')
    back = call(tr(get), call(tr(put), w))
    checked(back, arr(ty(O), ty(T)), [], base | {w: arr(ty(O), ty(T))})
    ensure(same(back, w), 'marked reader')


def signs(t, depth=0, scope=None):
    """Direct traversal. A nonterminal positive use has even distance >= 2."""
    scope = {} if scope is None else scope
    if t[0] == 'T':
        if t[1] not in scope:
            return set()
        d = scope[t[1]]
        return {d % 2} if depth > d and (depth - d) % 2 == 0 else set()
    if t[0] == 'arr':
        return signs(t[1], depth + 1, scope) | signs(t[2], depth, scope)
    return signs(t[2], depth, scope | {t[1]: depth})


def routes(t, names=None, route=()):
    # Independent result-spine decomposition. Include nonsuccessful routes.
    names = {} if names is None else names
    i = 0
    while t[0] != 'T':
        op, first, t = t
        if op == 'arr':
            yield from routes(first, names, route + (i,))
            i += 1
        else:
            names = names | {first: len(route)}
    if t[1] in names:
        yield route, names[t[1]], t[1]


def accepts(t, route, name, expanded, one_head=False):
    """Evaluate the active part of the two tables. Unmatched stacks always
    pass. Off-route arguments can use the floor. At a selected argument
    we enumerate every head whose presence could lead to rejection.
    """
    def spine(a, depth, i, bitmask, head, matched):
        if a[0] == 'T':
            if depth == len(route):
                ensure(a[1] == name, 'terminal variable')
                return bool(bitmask & (1 << head))
            return not matched
        if a[0] == 'all':
            choices = ([1, 2, 0] if expanded else [1, 2]) if a[1] == name else [bitmask]
            return all(spine(a[2], depth, i, mask, head, matched) for mask in choices)
        if depth == len(route) or i != route[depth]:
            return spine(a[2], depth, i+1, bitmask, head, matched)
        # Ordinary input, then the one or two designated heads.
        if not spine(a[2], depth, i+1, bitmask, head, False):
            return False
        candidates = [0, 1] if depth+1 == len(route) and not one_head else [0]
        for child in candidates:
            if spine(a[1], depth+1, 0, bitmask, child, False):
                if not spine(a[2], depth, i+1, bitmask, head, True):
                    return False
        return True

    # A zero length route is a use at the root result. Test head zero alone.
    return spine(t, 0, 0, None, 0, False)


def classification():
    import maps
    from signature import survives
    for t in [T, maps.T, O, I, Cell, C]:
        ensure(1 not in signs(t), 'unexpected negative witness')
    ensure(1 in signs(layer(T)), 'missing G occurrence')
    counts, examined, both = [0, 0, 0, 0], 0, 0
    for size in range(1, 11):
        for t in types(size):
            found = set()
            for route, i, name0 in routes(t):
                examined += 1
                lo, hi = [accepts(t, route, name0, extended) for extended in (False, True)]
                if lo != hi:
                    found.add(int(hi))
                    ensure(hi == bool(i % 2), 'wrong direction')
                    wrong = [accepts(t, route, name0, extended, True)
                             for extended in (False, True)]
                    ensure(wrong[0] == wrong[1], 'one leaf head should lose the change')
            ensure(signs(t) == found, 'syntax vs tables')
            if 1 in found and survives(t, point=False):
                both += 1
            counts[sum(1 << s for s in found)] += 1
    print('Neither, positive only, negative only, both:', counts, 'routes:', examined)
    print('Also passing the earlier closed name test:', both)


def path_test():
    """One negative binder. The payload A is independent of the carrier."""
    a, r = ('T', 'A'), ('T', 'R')
    send, receive, x, k, b = [('v', s) for s in ('send', 'receive', 'x', 'k', 'b')]
    env = {send: all_t(lambda z: arr(r, z)), receive: all_t(lambda z: arr(z, r)),
           x: a, k: arr(a, r), b: O}
    # Mark G(B) inside the body of its own answer binder.
    t = all_t(lambda y: arr(all_t(lambda z: arr(arr(z, y), y)), y))
    ensure(1 in signs(t), 'unmarked binder')

    def field(z):
        return arr(a, z)

    def hand(y):
        return all_t(lambda z: arr(field(z), arr(z, y), y))

    u = lift(t, field)
    q = arr(I, a)
    value = lam(a, lambda v: f.const(I, v))
    read_q = lam(q, lambda g: call(g, gen(f.identity)))
    for bad in (False, True):
        actual = f.const(a, at(b, q)) if bad else value
        put_k = gen(lambda y: bind([field(y), hand(y)], lambda _, h:
                    at(send, y, at(receive, y, at(h, q, actual,
                       lam(q, lambda z: at(send, y, call(k, call(read_q, z)))))))))
        use_x = gen(lambda z: bind([field(z), arr(z, I)], lambda m, g:
                    call(g, call(m, x))))
        answer = at(receive, I, at(put_k, I, at(b, field(I)), use_x))
        checked(put_k, u, [a, r], env)
        checked(use_x, hand(I), [a, r], env)
        checked(answer, r, [a, r], env)
        expected = call(k, x)
        for _ in range(2):
            expected = at(receive, I, at(send, I, expected))
        ensure(same(answer, expected) != bad, 'negative binder query')
    print('Both neutral wrappers survive, constant private map rejected')


if __name__ == '__main__':
    control()
    for marker in (lambda x: I, lambda x: x, lambda x: arr(x, x),
                   lambda x: arr(B, x), lambda x: all_t(lambda y: arr(arr(y, x), x, y))):
        f.steps = 0
        marked(marker)
    print('Five markers, with replacement by a default rejected each time')
    classification()
    path_test()
