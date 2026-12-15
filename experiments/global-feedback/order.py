"""Route A #117. Open retractions, negative paths and ordered families."""
from families import (f, O, I, P, X, layer, arr, all_t, checked, bind, lam,
                      gen, at, call, same, ensure, w, C, star, slot, empty, zero,
                      compile_at, defaults, merge, select, action, existential, subst)
from reflection import count, shift
from private import lift
from reuse import types
from signature import index
from transfer import abstract, apply_types

b = 'v', 'b'
ctx = {b: O}


def comp(g, h, ty):
    return lam(ty, lambda x: call(g, call(h, x)))


def test(s, t, e, d, ok=True):
    checked(e, arr(s, t), [], ctx)
    checked(d, arr(t, s), [], ctx)
    result = call(d, call(e, w))
    checked(result, s, [], ctx | {w: s})
    ensure(same(result, w) == ok, 'open split')


def power(op, t, n):
    for _ in range(n):
        t = op(t)
    return t


def maps(template, s, t, e, d):
    def one(a, z, i, j):
        return shift(template, f.sub(template, 'P', a), f.sub(template, 'P', z),
                     [j]*count(template), [i]*count(template, False))
    return one(s, t, e, d), one(t, s, d, e)


def box(fields):
    return all_t(lambda a: arr(all_t(lambda p: arr(*fields(p), a)), a))


def reader(p, x, template, n, up, down, step, back):
    """Advance n times with a private p and a template of either variance."""
    for _ in range(n):
        plus, minus = maps(template, x, p, up, down)
        x = f.sub(template, 'P', x)
        up, down = comp(back, plus, x), comp(minus, step, p)
    return up, down


def limit(template, x, n):
    def fun(t):
        return f.sub(template, 'P', t)

    def fields(p):
        return [p, arr(x, p), arr(p, x), arr(fun(p), p), arr(p, fun(p)), O]

    def hand(a):
        return all_t(lambda p: arr(*fields(p), a))

    q, target = x, box(fields)
    up = down = f.identity(x)
    # x -> (x->x) -> G(x->x) or x -> L(F)(x) via the explicit X fields.
    if f.alpha(template) == f.alpha(layer(arr(P, P))):
        pad = lam(x, lambda t: gen(lambda a: lam(all_t(lambda p: arr(arr(p, arr(x, x)), a)),
                  lambda k: at(k, I, f.const(I, f.const(x, t))))))
        back = lam(fun(x), lambda u: at(u, x, gen(lambda p: lam(arr(p, arr(x, x)),
                   lambda j: call(j, at(b, p), at(b, x))))))
    else:
        # A second-level control uses L(G(P->P))(X) with final field O.
        def row(p):
            return [p, arr(x, p), arr(p, x), arr(layer(arr(p, p)), p),
                    arr(p, layer(arr(p, p))), O]
        pad = lam(x, lambda t: gen(lambda a:
                  lam(all_t(lambda p: arr(*row(p), a)), lambda k:
                  at(k, x, t, f.identity(x), f.identity(x),
                     *(at(b, z) for z in row(x)[3:])))))
        back = lam(fun(x), lambda t: at(t, x, gen(lambda p: bind(row(p),
                   lambda root, i, d, *rest: call(d, root)))))
    for j in range(n+1):
        test(q, fun(q), pad, back)
        if j == n:
            break
        up, down = comp(pad, up, x), comp(down, back, fun(q))
        pad, back = maps(template, q, fun(q), pad, back)
        q = fun(q)
    encode = lam(q, lambda t: gen(lambda a: lam(hand(a), lambda k:
                  at(k, q, t, up, down, back, pad, b))))

    def get(p, t, i, d, r, s, _):
        return call(reader(p, x, template, n, i, d, s, r)[1], t)
    decode = lam(target, lambda t: at(t, q, gen(lambda p:
                  bind(fields(p), lambda *xs: get(p, *xs)))))
    test(q, target, encode, decode)
    i, d = reader(q, x, template, n, up, down, pad, back)
    ensure(same(i, f.identity(q)) and same(d, f.identity(q)), 'both composites')
    return target


def ladder():
    first = layer(arr(P, P))
    for n in range(4):
        f.steps = 0
        limit(first, I, n)
    second = box(lambda p: [p, arr(P, p), arr(p, P), arr(layer(arr(p, p)), p),
                            arr(p, layer(arr(p, p))), O])
    for n in range(3):
        f.steps = 0
        limit(second, I, n)
    print('Both lifts at the first two limits, exponents 0..3 and 0..2')


Nat = all_t(lambda a: arr(arr(a, a), a, a))


def num(n):
    return gen(lambda a: bind([arr(a, a), a], lambda s, x:
              power(lambda y: call(s, y), x, n)))


def bury(n, m):
    # Put n different hidden names in one field. Use another private
    # representation to transport a field with m nested G binders.
    q = power(layer, O, m)
    def fields(p):
        return [arr(p, layer(p)), arr(p, q)]
    def row(p):
        return box(lambda z: [arr(p, z)])
    def target(p, z):
        return [arr(p, layer(p)), arr(p, z), arr(Nat, row(p)), arr(z, O), arr(z, layer(z))]
    def hand(a):
        return all_t(lambda p: all_t(lambda z: arr(*target(p, z), a)))
    def source(p, xs):
        return [*fields(p), *(arr(p, x) for x in xs)]
    def sk(a):
        return all_t(lambda p: abstract(all_t, n, lambda xs: arr(*source(p, xs), a)))
    s, t = all_t(lambda a: arr(sk(a), a)), all_t(lambda a: arr(hand(a), a))
    pad = lam(O, lambda v: gen(lambda a: lam(all_t(lambda z: arr(arr(z, O), a)),
                  lambda k: at(k, I, f.const(I, v)))))
    drop = lam(layer(O), lambda u: at(u, O, gen(lambda z: lam(arr(z, O), lambda j:
                  call(j, at(b, z))))))
    base = f.identity(O)
    v = O
    for _ in range(m):
        base = comp(base, drop, layer(v))
        pad, drop = maps(layer(P), v, layer(v), pad, drop)
        v = layer(v)
    key, start, nxt = index(n)
    def put(p, x, g):
        return gen(lambda a: lam(all_t(lambda z: arr(arr(p, z), a)),
                                 lambda k: at(k, x, g)))
    def make(k, p, xs, h, g, *ys):
        cells = [put(p, x, y) for x, y in zip(xs, ys, strict=True)]
        data = lam(Nat, lambda j: at(at(j, key, nxt, start), row(p), *cells))
        return apply_types(k, [p, q], h, g, data, base, pad)
    enc = lam(s, lambda u: gen(lambda a: lam(hand(a), lambda k: at(u, a,
         gen(lambda p: abstract(gen, n, lambda xs: bind(source(p, xs),
             lambda *args: make(k, p, xs, *args))))))))

    def get(a, k, p, z, h, g, tab, d, c, wrong):
        read = d
        v = O
        for _ in range(m):
            read = comp(lift(z, v, read), c, z)
            v = layer(v)
        def collect(xs, ys):
            if len(xs) == n:
                return apply_types(k, [p, *xs], h, comp(read, g, p), *ys)
            j = num((len(xs)+int(wrong)) % n)
            return at(call(tab, j), a, gen(lambda x: lam(arr(p, x),
                      lambda y: collect([*xs, x], [*ys, y]))))
        return collect([], [])
    for bad in ([False, True] if n>1 else [False]):
        ingest = lam(t, lambda u: gen(lambda a: lam(sk(a), lambda k: at(u, a,
             gen(lambda p: gen(lambda z: bind(target(p, z), lambda *args:
                    get(a, k, p, z, *args, bad))))))))
        test(s, t, enc, ingest, not bad)
    return s, t


def rank(t, width=False):
    # Each row is a list of group heights along one choice of domain.
    # Count a group once on entry to a domain that mentions one of its variables.
    def visit(t):
        local, fields = set(), []
        while t[0] != 'T':
            op, name, t = t
            if op == 'all':
                local.add(name)
            else:
                fields.append(name)
        groups = []
        for a in fields:
            g = set(f.free(a)) & local
            if g:
                for other in groups[:]:
                    if g & other:
                        g.update(other)
                        groups.remove(other)
                groups.append(g)
        if t[1] in local and not any(t[1] in g for g in groups):
            groups.append({t[1]})
        paths = [()]
        reaches = {}
        children = {a: visit(a) for a in fields}
        for g in groups:
            use = {a for a in fields if g & f.free(a)}
            involved = set().union(*(f.free(a) for a in use)) - local
            height = 1 + max([0] + [children[a][1].get(x, 0) for a in use for x in g])
            for x in involved:
                reaches[x] = max(reaches.get(x, 0), height)
            for a in use:
                weight = (height,) * (len(g) if width else 1)
                paths.append(tuple(sorted(weight + children[a][0], reverse=True)))
        for a, (r, outside) in children.items():
            for x, k in outside.items():
                if x not in local:
                    reaches[x] = max(reaches.get(x, 0), k)
            if not local & f.free(a):
                paths.append(r)
        return max(paths), reaches
    return visit(t)[0]


def exchange():
    a, d = slot(star(O)), star(I)
    left, right = slot(arr(a, d)), arr(a, slot(d))
    fwd = bind([left, a, C], lambda h, x, c: call(h, c, x))
    rev = bind([right, C, a], lambda h, c, x: call(h, x, c))
    test(left, right, fwd, rev)
    test(right, left, rev, fwd)
    for body in [X, arr(X, O, X), layer(arr(X, X))]:
        def family(z):
            return f.sub(star(body), 'X', z)
        def args(z):
            return [z, layer(slot(z))]
        left = slot(star(('all', 'X', body)))
        right = all_t(lambda z: arr(*args(z), slot(family(z))))
        fwd = lam(left, lambda h: gen(lambda z: bind([*args(z), C],
              lambda p, m, c: at(call(h, c), z, p, m))))
        rev = bind([right, C], lambda h, c: gen(lambda z: bind(args(z),
              lambda p, m: at(h, z, p, m, c))))
        test(left, right, fwd, rev)
        test(right, left, rev, fwd)
    print('Exchanged arrows and three universal families in both directions')


def atomic(n):
    """Q=S=X. Distinguish the original assumption from the new raw one."""
    source = 'v', 'source'
    scope = {X: (at(b, X), empty(slot(X)))}
    h = arr(*([P]*n), X)
    target = star(existential(h))
    meth = bind([X]*n, lambda *xs: xs[-1])
    r = gen(lambda p: bind([arr(*([p]*n), X), *([p]*n)],
                          lambda g, *xs: call(g, *xs)))
    data = lam(C, lambda c: compile_at(meth, c, scope))

    def field(p):
        return slot(f.sub(star(h), 'P', p))

    def hand(a):
        return all_t(lambda p: arr(p, layer(slot(p)), field(p), a))

    def read(p, pt, ks):
        return lam(slot(p), lambda z: at(compile_at(r, zero, scope), p, pt,
                   empty(slot(p)), ks, *(select(z, n, k) for k in range(n))))

    def decode(t):
        handler = gen(lambda p: bind([p, layer(slot(p)), field(p)], lambda x, m, ks:
                      action(slot(p), X, read(p, x, ks), m)))
        return at(t, layer(X), empty(X), empty(slot(layer(X))), f.const(C, handler))

    def drive(i, c):
        return subst(compile_at(i, c, scope), {source: f.const(C, defaults(O, {})[0])})

    def insert(x):
        return gen(lambda a: lam(all_t(lambda z: arr(arr(z, X), a)), lambda k:
                   at(k, I, f.const(I, x))))

    def extract(t):
        return at(t, X, gen(lambda z: lam(arr(z, X), lambda j: call(j, at(b, z)))))

    for bad in ([False, True] if n > 1 else [False]):
        inputs = [f.const(X, at(source, X))]*(n-1) + [f.identity(X)]
        if bad:
            inputs = inputs[1:] + inputs[:1]
        into = lam(X, lambda x: merge(X, [lam(C, lambda c: call(drive(i, c), f.const(C, x)))
                                          for i in inputs]))

        def encode(u):
            return gen(lambda a: bind([a, layer(slot(a)), slot(hand(a))], lambda _, m, k:
                       at(call(k, zero), X, at(b, X), action(X, slot(X), into, u), data)))

        for s, e, d in [(layer(X), lam(layer(X), encode), lam(target, decode)),
                        (X, lam(X, lambda x: encode(insert(x))),
                         lam(target, lambda u: extract(decode(u))))]:
            checked(e, arr(s, target), [X], ctx)
            checked(d, arr(target, s), [X], ctx)
            result = call(d, call(e, w))
            checked(result, s, [X], ctx | {w: s})
            ensure(same(result, w) != bad, 'atomic Q')
    print('Atomic Q and raw assumption, inputs', n)


R = 'T', 'R'
send, receive, x, k = [('v', n) for n in ('send', 'receive', 'x', 'k')]
context = ctx | {send: all_t(lambda a: arr(R, a)),
                 receive: all_t(lambda a: arr(a, R)), x: X, k: arr(X, R)}


def occurrences(t):
    if t == X:
        yield ()
    if t[0] == 'arr':
        for i in [1, 2]:
            for rest in occurrences(t[i]):
                yield (i, *rest)
    if t[0] == 'all':
        for rest in occurrences(t[2]):
            yield (0, *rest)


def wire(t, path):
    # Negative writes a function, positive writes a value.
    if not path:
        ensure(t == X, 'lost hole')
        return f.identity(X), lam(X, lambda z: lam(arr(X, R), lambda g: call(g, z)))
    step, *rest = path
    src, arg = X, arr(X, R)
    if path.count(1) % 2:
        src, arg = arg, src
    if step == 0:
        def child(a):
            return wire(f.sub(t[2], t[1], a), rest)
        write = lam(src, lambda u: gen(lambda a: call(child(a)[0], u)))
        read = lam(t, lambda v: call(child(I)[1], at(v, I)))
    elif step == 2:
        p, n = wire(t[2], rest)
        write = lam(src, lambda u: f.const(t[1], call(p, u)))
        read = lam(t, lambda v: call(n, call(v, at(b, t[1]))))
    else:
        p, n = wire(t[1], rest)
        write = bind([src, t[1]], lambda u, z: at(send, t[2], call(n, z, u)))
        read = bind([t, arg], lambda v, a:
                    at(receive, t[2], call(v, call(p, a))))
    return write, read


def paths():
    totals = [0, 0]
    for size in range(1, 8):
        f.steps = 0
        for t in types(size, (X,)):
            for path in occurrences(t):
                e, d = wire(t, path)
                negative = path.count(1) % 2
                first, last = (k, x) if negative else (x, k)
                checked(e, arr(context[first], t), [X, R], context)
                checked(d, arr(t, context[last], R), [X, R], context)
                answer = call(d, call(e, first), last)
                checked(answer, R, [X, R], context)
                expected, u, returns = call(k, x), t, []
                for i in path:
                    if i == 1:
                        returns.append(u[2])
                    u = u[i] if i else f.sub(u[2], u[1], I)
                for z in reversed(returns):
                    expected = at(receive, z, at(send, z, expected))
                ensure(same(answer, expected), 'surviving application')
                totals[negative] += 1
    print('Checked positive and negative paths', *totals)


if __name__ == '__main__':
    exchange()
    for arity in range(1, 4):
        f.steps = 0
        atomic(arity)
    paths()
    ladder()
    for n, m in [(2, 2), (4, 4), (7, 8)]:
        f.steps = 0
        s, t = bury(n, m)
        for width in [False, True]:
            ensure(rank(s, width) > rank(t, width), 'proposed ranking')
        print('Both rankings fail at', n, 'private names and', m, 'layers')
