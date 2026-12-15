"""Route A #117. Test open equations and independent hidden input types."""
from itertools import product

from signature import (I, O, abort, all_t, arr, at, bind, call, checked, ensure,
                       f, gen, iid, index, lam, layer, lift, nf, pack, same, survives, w)


def abstract(op, n, body):
    return body([]) if not n else op(lambda a: abstract(op, n-1, lambda xs: body([a, *xs])))


def apply_types(h, ts, *args):
    for t in ts:
        h = at(h, t)
    return call(h, *args)


def interface(k, result, ds=(), extra=None):
    # k hidden domains, one result C, k points and a map returning C.
    def body(ts):
        *xs, c = ts
        tail = [extra(c)] if extra else []
        return arr(*xs, arr(*ds, *xs, c), *tail, result)
    return abstract(all_t, k+1, body)


def receive(k, body, ds=(), extra=None):
    def handler(ts):
        *xs, c = ts
        tail = [extra(c)] if extra else []
        return bind([*xs, arr(*ds, *xs, c), *tail], lambda *args: body(ts, *args))
    return abstract(gen, k+1, handler)


def exists(handler):
    return all_t(lambda a: arr(handler(a), a))


def family(k, domain):
    b = exists(lambda a: interface(k, a, [domain]))
    m = k+1
    h = exists(lambda a: interface(m, a))

    def shape(c):
        return all_t(lambda a: arr(arr(b, a), arr(layer(c), a), a))

    def left(c, x):
        return gen(lambda a: bind([arr(b, a), arr(layer(c), a)],
                                  lambda l, r: call(l, x)))

    def right(c, x):
        return gen(lambda a: bind([arr(b, a), arr(layer(c), a)],
                                  lambda l, r: call(r, x)))

    def move(c, v, g):
        return lam(shape(c), lambda p: gen(lambda a:
            bind([arr(b, a), arr(layer(v), a)], lambda l, r:
                 at(p, a, l, lam(layer(c), lambda q: call(r, call(lift(c, v, g), q)))))))

    def field(c):
        return arr(c, shape(c))

    def handler(a):
        return interface(m, a, extra=field)

    n = exists(handler)

    def hide(c, x, step):
        const = bind([I]*m, lambda *_: x)
        return gen(lambda a: lam(handler(a), lambda t:
            apply_types(t, [I]*m + [c], *([iid]*m), const, step)))

    def read(ts, *args):
        c = ts[-1]
        *points, g, step = args
        put = lam(c, lambda z: hide(c, z, step))
        return call(move(c, n, put), call(step, call(g, *points)))

    d0 = lam(n, lambda t: at(t, shape(n), receive(m, read, extra=field)))
    e0 = lam(shape(n), lambda t: hide(shape(n), t, move(n, shape(n), d0)))
    j = lam(n, lambda x: call(e0, call(d0, x)))
    checked(d0, arr(n, shape(n)))
    checked(e0, arr(shape(n), n))
    ensure(same(call(d0, call(e0, w)), call(move(n, n, j), w)), 'weak equation')

    # The higher arity itself embeds by filling the step and forgetting it.
    def add(t, ts, *args):
        c = ts[-1]
        default = f.const(c, right(c, pack(c, O, abort(c))))
        return apply_types(t, ts, *args, default)

    send = lam(h, lambda v: gen(lambda a: lam(handler(a), lambda t:
        at(v, a, receive(m, lambda ts, *args: add(t, ts, *args))))))
    drop = lam(n, lambda v: gen(lambda a: lam(interface(m, a), lambda t:
        at(v, a, receive(m, lambda ts, *args: apply_types(t, ts, *args[:-1]), extra=field)))))
    checked(send, arr(h, n))
    checked(drop, arr(n, h))
    ensure(same(call(drop, call(send, w)), w), 'higher arity lost')
    return b, n, left, right, d0, e0, j


def tower(k, domain, depth):
    f.steps = 0
    b, n, left, right, d0, e0, j = family(k, domain)
    seed = gen(lambda a: lam(interface(k, a, [domain]), lambda t:
        apply_types(t, [I]*(k+1), *([iid]*k), bind([domain]+[I]*k, lambda *_: iid))))
    ensure(survives(n) and survives(n, point=False), 'previous test already decided N')
    i = lam(b, lambda x: call(e0, left(n, x)))
    r = lam(n, lambda x: at(call(d0, x), b, f.identity(b), f.const(layer(n), seed)))
    e = lam(layer(n), lambda x: call(e0, right(n, x)))
    d = lam(n, lambda x: at(call(d0, x), layer(n),
                           f.const(b, pack(n, O, abort(n))), f.identity(layer(n))))
    for t, ty in [(e, arr(layer(n), n)), (d, arr(n, layer(n))),
                  (i, arr(b, n)), (r, arr(n, b))]:
        checked(t, ty)
    ensure(same(call(j, call(i, w)), call(i, w)), 'unstable base')
    ensure(same(call(j, call(e, w)), call(e, call(lift(n, n, j), w))), 'propagation')
    ensure(same(call(d, call(e, w)), call(lift(n, n, j), w)), 'child map')
    ensure(not same(call(d, call(e, w)), w), 'free carrier passed')
    source = pack(n, n, f.identity(n))
    ensure(not same(call(d, call(e, source)), source), 'identity field passed')
    up, down, u = i, r, b
    for _ in range(depth + 1):
        f.steps = 0
        checked(up, arr(u, n))
        checked(down, arr(n, u))
        stored = call(up, w)
        ensure(same(call(j, stored), stored), 'image moved')
        answer = call(down, stored)
        checked(nf(answer), u, [], {w: u})
        ensure(same(answer, w), 'free package lost')
        up = lam(layer(u), lambda v: call(e, call(lift(u, n, up), v)))
        down = lam(n, lambda v: call(lift(n, u, down), call(d, v)))
        u = layer(u)
    return b


nat = all_t(lambda a: arr(arr(a, a), a, a))


def controls(k):
    # At the stream domain, realize every sample with fewer hidden inputs.
    b = tower(k, nat, 5)
    for size in range(k+1):
        small = exists(lambda a: interface(size, a, [nat]))
        padding = [I]*(k-size)

        def pad(t, ts, *args):
            *ps, g = args
            u = bind([nat, *ts[:-1], *padding], lambda *xs: call(g, *xs[:size+1]))
            return apply_types(t, [*ts[:-1], *padding, ts[-1]], *ps, *([iid]*len(padding)), u)

        def trim(t, ts, *args):
            *ps, g = args
            u = bind([nat, *ts[:size]], lambda *xs: call(g, *xs, *ps[size:]))
            return apply_types(t, [*ts[:size], ts[-1]], *ps[:size], u)

        def adapt(src, m, n, method):
            return lam(src, lambda v: gen(lambda a: lam(interface(n, a, [nat]), lambda t:
                at(v, a, receive(m, lambda ts, *args: method(t, ts, *args), [nat])))))

        up = adapt(small, size, k, pad)
        down = adapt(b, k, size, trim)
        checked(up, arr(small, b))
        checked(down, arr(b, small))
        ensure(same(call(down, call(up, w)), w), 'padding lost the input')


def dimensions(k):
    # A genuinely fresh input of every type. At each coordinate one point varies.
    m = k+1
    xs = [('T', ('a', i)) for i in range(m)]
    z, r = ('T', 'b'), ('T', 'r')
    sample = [[('v', ('x', i, j)) for j in range(3)] for i in range(m)]
    ps = [row[0] for row in sample]
    p, u = ('v', 'p'), ('v', 'u')
    h = exists(lambda a: interface(m, a))
    args = [*xs, z]
    env = {x: ty for ty, row in zip(xs, sample) for x in row}
    env |= {p: arr(*xs, z), u: interface(m, r)}
    value = gen(lambda a: lam(interface(m, a), lambda t:
        apply_types(t, args, *ps, p)))
    checked(value, h, [*args, r], env)
    raw = at(value, r, u)
    checked(raw, r, [*args, r], env)
    ensure(same(raw, apply_types(u, args, *ps, p)), 'hidden tuple')
    outputs = {nf(call(p, *vs)) for vs in product(*sample)}
    ensure(len(outputs) == 3**m, 'distinct normal forms')
    # At D=H_m one may supply the entire forbidden record. Ignoring D and fixing
    # any one coordinate still works. Using the missing free type as D breaks it.
    for missing in range(m):
        rest = xs[:missing] + xs[missing+1:]

        def fill(args, x):
            return call(p, *args[:missing], x, *args[missing:])

        safe = bind([h, *rest], lambda t, *vs: fill(vs, ps[missing]))
        bad = bind([xs[missing], *rest], lambda x, *vs: fill(vs, x))
        checked(safe, arr(h, *rest, z), [*args, r], env)
        checked(bad, arr(xs[missing], *rest, z), [*args, r], env)
        rows = sample[:missing]+sample[missing+1:]
        narrow = {nf(call(safe, value, *vs)) for vs in product(*rows)}
        wide = {nf(call(bad, *vs)) for vs in product(sample[missing], *rows)}
        ensure(narrow < outputs == wide, 'domain boundary')
    if k:
        # A single compound input P can contain all m arguments. Its own full
        # interpretation and the singleton option at the raw label P differ.
        pair = all_t(lambda a: arr(arr(*xs, a), a))

        def bundle(vs):
            return gen(lambda a: lam(arr(*xs, a), lambda t: call(t, *vs)))

        read = lam(pair, lambda q: at(q, z, p))
        checked(read, arr(pair, z), [*args, r], env)
        actual = bundle(ps)
        checked(actual, pair, [*args, r], env)
        singleton = {nf(call(read, actual))}
        whole = {nf(call(read, bundle(vs))) for vs in product(*sample)}
        ensure(singleton < outputs == whole, 'raw label versus assigned set')
    return h


def array(k, d):
    # One private state and a table of updates receive every arity k >= 1.
    def entry(m, a):
        return all_t(lambda z: arr(z, arr(z, m, m), a))

    def fields(ts):
        key, m, c = ts
        slot = exists(lambda a: entry(m, a))
        return [key, arr(key, key), m, arr(key, slot), arr(d, m, c)]

    def handler(a):
        return abstract(all_t, 3, lambda ts: arr(*fields(ts), a))

    target = exists(handler)
    src = exists(lambda a: interface(k, a, [d]))
    key, zero, step = index(k)

    def send(h, ts, *args):
        *xs, c = ts
        *ps, g = args
        m = all_t(lambda a: arr(arr(*xs, a), a))
        initial = gen(lambda a: lam(arr(*xs, a), lambda h: call(h, *ps)))
        slot = exists(lambda a: entry(m, a))

        def item(i):
            def assign(x, t):
                def use(h, *ys):
                    return call(h, *ys[:i], x, *ys[i+1:])
                return gen(lambda a: lam(arr(*xs, a), lambda h:
                    at(t, a, bind(xs, lambda *ys: use(h, *ys)))))
            setter = bind([xs[i], m], assign)
            return gen(lambda a: lam(entry(m, a), lambda r: at(r, xs[i], ps[i], setter)))

        look = lam(key, lambda q: at(q, slot, *(item(i) for i in range(k))))
        out = bind([d, m], lambda z, t: at(t, c, call(g, z)))
        return apply_types(h, [key, m, c], zero, step, initial, look, out)

    def read(a, h, ts, start, nxt, init, look, out, wrong):
        _, m, c = ts

        def open_at(addr, types, points, setters):
            if len(types) == k:
                def run(z, *vs):
                    state = init
                    for put, v in zip(setters, vs):
                        state = call(put, v, state)
                    return call(out, z, state)
                return apply_types(h, [*types, c], *points, bind([d, *types], run))
            next_addr = addr if wrong else call(nxt, addr)
            return at(call(look, addr), a, gen(lambda x:
                bind([x, arr(x, m, m)], lambda pt, put:
                    open_at(next_addr, types+[x], points+[pt], setters+[put]))))

        return open_at(start, [], [], [])

    enc = lam(src, lambda v: gen(lambda a: lam(handler(a), lambda h:
        at(v, a, receive(k, lambda ts, *args: send(h, ts, *args), [d])))))
    checked(enc, arr(src, target))
    for wrong in [False, True]:
        dec = lam(target, lambda v: gen(lambda a: lam(interface(k, a, [d]), lambda h:
            at(v, a, abstract(gen, 3, lambda ts:
                bind(fields(ts), lambda *args: read(a, h, ts, *args, wrong)))))))
        checked(dec, arr(target, src))
        ensure(same(call(dec, call(enc, w)), w) == (not wrong or k == 1), 'table lookup')
    return f.alpha(target)


def finite():
    # Independent finite test. Enumerate all assignments of literal domains.
    count = 0
    for m in range(1, 6):
        for row in product(range(m), repeat=m-1):
            cols = [set() for _ in range(m)]
            for vals in product(range(2), repeat=m-1):
                output = [0]*m
                for i, v in zip(row, vals):
                    output[i] = v
                for col, v in zip(cols, output):
                    col.add(v)
            ensure({i for i, col in enumerate(cols) if len(col) == 1}
                   == set(range(m))-set(row), 'missing coordinate')
            count += 1
    print('PASS', count, 'domain assignments with up to five coordinates')


if __name__ == '__main__':
    for k in range(4):
        controls(k)
        tower(k, dimensions(k), 2)
        tower(k, O, 2)
    print('PASS free splits, fixed images and countertests for k=0..3')
    print('PASS Nat depth 5, next package and empty domain depth 2, all missing inputs')
    finite()
    f.steps = 0
    for domain in [nat, O]:
        ensure(len({array(k, domain) for k in range(1, 7)}) == 1, 'changing public type')
    print('PASS one public table per domain for arities 1..6, wrong address fails at 2..6')
