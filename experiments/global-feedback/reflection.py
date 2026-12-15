"""Route A #117. A single negative occurrence in an arbitrary finite type."""
from itertools import product
from probe import lift
from observer import (X, P, Q, R, I, J, arr, call, checked, f, lam, gen, all_t, at,
                       nf, same, subst, ensure, reach, possible_sources, cast, g, w)
from cancellation import pack, layer, abort, O, iid
from private import bind


def sequential():
    # Public X, hidden P=X, then Q=P->P. The decoder may know this last
    # expression only when it actually occurs in the declared field types.
    h, k, r, v = [('v', name) for name in ('h', 'k', 'r', 'v')]
    private = {P: X, Q: f.sub(arr(P, P), 'P', X)}
    types = {h: arr(X, P), k: arr(P, X), r: arr(X, Q), v: Q}
    j = arr(X, X)
    terms = {h: f.identity(X), k: f.identity(X), r: f.const(X, f.identity(X)), v: J}
    for var, typ in types.items():
        checked(terms[var], subst(typ, private), [X], {J: j})
    hit = reach(list(types.values()), private, X)
    ensure(hit == {X, 0, 1, 2, (P, True), (Q, True)}, 'wrong cut')
    ensure(3 not in possible_sources(j, list(types.values()), private, [X]), 'hidden Q')
    # One public instantiation. All original actuals collapse to X again.
    hybrid = {P: X, Q: arr(R, X)}
    for i, t in enumerate(types.values()):
        a = subst(t, private)
        u = a if i in hit else f.sub(a, 'X', R)
        b = subst(t, hybrid)
        c = checked(cast(u, b), arr(u, b), [X, R], {g: arr(R, X)})
        ensure(same(subst(c, {R: X, g: f.identity(X)}), f.identity(a)), 'hybrid cast')
    q = lam(X, lambda x: call(k, call(v, call(h, x))))
    try:
        checked(q, j, [X, P, Q], types)
    except ValueError as err:
        ensure(str(err) == 'non-function', 'unexpected reason')
    else:
        raise ValueError('mistakenly decomposed Q')
    visible = {a: f.sub(t, 'Q', arr(P, P)) for a, t in types.items()}
    checked(q, j, [X, P], visible)
    ensure(3 in possible_sources(j, list(visible.values()), {P: X}, [X]), 'visible P')
    ensure(same(subst(q, terms), J), 'visible client failed')


def change(t, left, right, pos=True):
    """Read the occurrence lists from left to right in the type tree."""
    if t == P:
        return next(right if pos else left)
    if t[0] == 'T':
        return t
    if t[0] == 'arr':
        return arr(change(t[1], left, right, not pos), change(t[2], left, right, pos))
    return 'all', t[1], change(t[2], left, right, pos)


def shift(t, source, target, neg, pos):
    """The types and maps at different leaves need not be equal."""
    down, up = iter(neg), iter(pos)

    def visit(sub, left, right, sign=True):
        if sub == P:
            return next(up if sign else down)
        if sub[0] == 'T':
            return f.identity(sub)
        src, dst = (left, right) if sign else (right, left)
        if sub[0] == 'arr':
            d = visit(sub[1], left[1], right[1], not sign)
            e = visit(sub[2], left[2], right[2], sign)
            return lam(src, lambda h: lam(dst[1], lambda x: call(e, call(h, call(d, x)))))
        def under(h, z):
            def opened(u):
                return f.sub(u[2], u[1], z)
            return call(visit(opened(sub), opened(left), opened(right), sign), at(h, z))
        return lam(src, lambda h: gen(lambda z: under(h, z)))

    return visit(t, source, target)


def count(t, negative=True):
    if t[0] == 'T':
        return int(t == P and not negative)
    if t[0] == 'all':
        return count(t[2], negative)
    return count(t[1], not negative) + count(t[2], negative)


def at_leaf(h, q, d, chosen):
    return change(h, iter(d if i == chosen else q for i in range(count(h))),
                  iter([q]*count(h, False)))


def drivers(u, sig, table, read, chosen, simple):
    # Only one slot sends the payload, even if many calls use that slot.
    def drive(q):
        return arr(q, q) if simple else arr(arr(X, q), q)

    def input_value(q):
        return f.identity(q) if simple else lam(arr(X, q), lambda k: call(k, x))

    def encode(j):
        old = f.sub(sig, 'P', u)
        new = at_leaf(sig, u, drive(u), chosen)
        maps = [f.identity(u)]*count(sig)
        maps[chosen] = lam(drive(u), lambda v: call(v, j))
        up = [f.identity(u)]*count(sig, False)
        return call(shift(sig, old, new, maps, up), table)

    def decode(q, seed, data):
        src, dst = at_leaf(sig, q, drive(q), chosen), f.sub(sig, 'P', drive(q))
        arg = seed if simple else f.const(X, seed)
        down = [lam(drive(q), lambda v: call(v, arg))]*count(sig)
        down[chosen] = f.identity(drive(q))
        up = [lam(q, lambda z: f.const(drive(q)[1], z))]*count(sig, False)
        lift = shift(sig, src, dst, down, up)
        return at(read, drive(q), call(lift, data), input_value(q))

    x, seed, data = ('v', 'x'), ('v', 'seed'), ('v', 'data')
    jtype = u if simple else arr(X, u)
    params = [] if simple else [X]
    into = checked(encode(J), at_leaf(sig, u, drive(u), chosen), params, {J: jtype})
    term = decode(Q, seed, data)
    if not simple:
        term = 'lam', x[1], X, term
    checked(term, jtype, [Q, *params], {seed: Q, data: at_leaf(sig, Q, drive(Q), chosen)})
    actual = subst(term, {Q: u, data: into})
    checked(actual, jtype, params, {J: jtype, seed: u})
    hit = same(actual, J)
    if hit and simple:
        # Check the converse on a fresh input. Insertion at the distinguished
        # occurrence is the only data-dependent part of the table.
        rows = f.sub(sig, 'P', Q)
        marked = at_leaf(sig, Q, drive(Q), chosen)
        maps = [f.identity(Q)]*count(sig)
        maps[chosen] = lam(drive(Q), lambda m: call(m, seed))
        intro = shift(sig, rows, marked, maps, [f.identity(Q)]*count(sig, False))
        reader = subst(term, {data: call(intro, w)})
        checked(reader, u, [Q], {seed: Q, w: rows})
        ensure(same(subst(reader, {Q: u, seed: J, w: table}), J), 'reader converse')
        package_test(u, sig, chosen, into, term, data, seed)
    return hit


def package_test(u, sig, chosen, into, term, data, seed):
    def handler(a):
        return all_t(lambda q: arr(q, at_leaf(sig, q, arr(q, q), chosen), a))

    small = all_t(lambda a: arr(handler(a), a))
    original = all_t(lambda a: arr(all_t(lambda z: all_t(lambda q:
                     arr(arr(z, q), f.sub(sig, 'P', q), a))), a))
    def size(t):
        if t[0] == 'T':
            return 1
        return 1 + size(t[2]) + (size(t[1]) if t[0] == 'arr' else 0)
    ensure(size(small) + 1 == size(original), 'size')

    cont = all_t(lambda r: arr(arr(u, r), r))
    enc = lam(cont, lambda z: gen(lambda a: lam(handler(a), lambda k:
              at(z, a, lam(u, lambda t: at(k, u, t, f.sub(into, 'j', t)))))))

    def unpack(s, q):
        return bind([q, at_leaf(sig, q, arr(q, q), chosen)],
                    lambda a, v: call(s, subst(term, {Q: q, seed: a, data: v})))

    dec = lam(small, lambda v: gen(lambda a: lam(arr(u, a), lambda s:
              at(v, a, gen(lambda q: unpack(s, q))))))
    checked(enc, arr(cont, small))
    checked(dec, arr(small, cont))
    ensure(same(call(dec, call(enc, w)), w), 'free continuation')


def existential(sig):
    return all_t(lambda a: arr(all_t(lambda p: arr(f.sub(sig, 'P', p), a)), a))


def forward(sig):
    """Only use a stipulated equation for r and h at one marked type."""
    u = existential(sig)
    v = lift(u, layer)
    table, reader = ('v', 'table'), ('v', 'reader')
    ctx = {table: lift(f.sub(sig, 'P', u), layer),
           reader: lift(all_t(lambda p: arr(f.sub(sig, 'P', p), p, u)), layer)}

    def empty(q):
        return pack(q, O, abort(q))

    def handler(a):
        return all_t(lambda p: arr(layer(p), lift(f.sub(sig, 'P', p), layer), a))

    enc = lam(layer(v), lambda z: gen(lambda a: bind([layer(a), handler(a)],
              lambda _, k: at(k, v, z, table))))
    checked(enc, arr(layer(v), v), [], ctx)

    def use(y, k, p):
        def on_fields(m, h):
            return at(m, y, gen(lambda x: lam(arr(x, p), lambda j:
                    at(k, x, lam(x, lambda b:
                        at(reader, p, empty(p), h, call(j, b)))))))
        return bind([layer(p), lift(f.sub(sig, 'P', p), layer)], on_fields)

    dec = lam(v, lambda t: gen(lambda y: lam(all_t(lambda x: arr(arr(x, v), y)),
              lambda k: at(t, y, empty(y), gen(lambda p: use(y, k, p))))))
    checked(dec, arr(v, layer(v)), [], ctx)
    # Verify the complete open result up to the sole stipulated replacement.
    circle = call(dec, call(enc, w))
    run = at(reader, v, empty(v), table)
    checked(run, arr(v, v), [], ctx)
    def expected(fn):
        return gen(lambda y: lam(all_t(lambda x: arr(arr(x, v), y)), lambda k:
                   at(w, y, gen(lambda x: lam(arr(x, v), lambda j:
                      at(k, x, lam(x, lambda b: call(fn, call(j, b)))))))))
    ensure(same(circle, expected(run)), 'marked premise not isolated')
    ensure(not same(circle, w), 'premise silently assumed')
    ensure(same(expected(f.identity(v)), w), 'failed after the premise')


def backward(s):
    # If a split is available at G(S), its projection supplies the reader.
    sig = arr(P, s)
    u = existential(sig)
    ensure(f.alpha(u) == f.alpha(layer(s)), 'wrong hidden type')
    e, d = ('v', 'encode'), ('v', 'decode')
    ctx = {e: arr(u, s), d: arr(s, u)}
    read = gen(lambda p: bind([arr(p, s), p], lambda h, x: call(d, call(h, x))))
    checked(read, all_t(lambda p: arr(arr(p, s), p, u)), [], ctx)
    ensure(same(at(read, u, e, w), call(d, call(e, w))), 'reverse equation')


def continuation(sig, u, table, label):
    # Multiple calls, including two at the same negative occurrence.
    def prog(p, k, init, state, i):
        which, reset = label[i]
        last = i + 1 == len(label)
        a = init if reset else state
        b = state if reset else init
        fun = f.const(p, table) if last else lam(p, lambda q: prog(p, k, init, q, i+1))
        return call(k, a, b, f.true if which == 0 else f.false,
                    f.true if last else f.false, fun)
    return gen(lambda p: bind([f.sub(sig, 'P', p), p], lambda k, x:
               prog(p, k, x, x, 0)))


def trials(u, seed):
    sig = arr(P, P, f.Bool, f.Bool, arr(P, u), u)

    def choose(a, b, sel, mode, k):
        chosen = at(sel, u, a, b)
        return at(mode, u, chosen, call(k, chosen))

    table = bind([u, u, f.Bool, f.Bool, arr(u, u)], choose)
    for label in product([(0, True), (0, False), (1, True), (1, False)], repeat=3):
        expected = label[0][0]
        for which, reset in label[1:]:
            if (which == 0) == reset:
                expected = which
        yield sig, table, continuation(sig, u, seed, label), expected


def observe(u, seed, sig, table, read, chosen):
    # Compare symbolic cancellation with the ordinary typed instances below.
    fs = [('v', 'f'+str(i)) for i in range(count(sig))]
    gs = [('v', 'g'+str(i)) for i in range(count(sig, False))]
    start = f.sub(sig, 'P', u)
    moved = call(shift(sig, start, sig, fs, gs), table)
    term = at(read, P, moved, w)
    ctx = {x: arr(P, u) for x in fs} | {y: arr(u, P) for y in gs} | {w: P}
    checked(term, u, [P], ctx)
    pairs = []

    def cancel(t):
        op = t[0]
        if op == 'v':
            return t
        if op in ('gen', 'lam'):
            return (*t[:-1], cancel(t[-1]))
        a = cancel(t[1])
        if op == 'at':
            return at(a, t[2])
        b = cancel(t[2])
        if a in fs and b[0] == 'app' and b[1] in gs:
            pairs.append((fs.index(a), gs.index(b[1])))
            return b[2]
        return call(a, b)

    out = nf(term)
    while (new := nf(cancel(out))) != out:
        out = new
    ensure(out == call(fs[chosen], w), 'symbolic selection')
    if pairs:
        broken = {P: u} | {k: f.identity(u) for k in fs} | {k: f.const(u, seed) for k in gs}
        ensure(same(subst(term, broken), seed), 'broken cancellation')
    return pairs


def examples(u, sample):
    # Local binders mention P, but neither is free at the atomic observation.
    sig = arr(arr(u, P), P, u)
    table = f.identity(arr(u, u))
    read = gen(lambda p: bind([f.sub(sig, 'P', p), p], lambda k, x:
               call(k, f.const(u, x), x)))
    yield sig, table, read, 0
    # A later callback returns an earlier input through another port.
    sig = arr(P, P, f.Bool, arr(P, u), u)
    table = bind([u, u, f.Bool, arr(u, u)], lambda a, b, mode, k:
                 at(mode, u, b, call(k, a)))
    read = gen(lambda p: bind([f.sub(sig, 'P', p), p], lambda k, x:
               call(k, x, x, f.false, lam(p, lambda y:
                    call(k, x, y, f.true, f.const(p, sample))))))
    yield sig, table, read, 0
    # The same negative leaf is used before and after a callback.
    sig = arr(P, f.Bool, arr(P, u), u)
    table = bind([u, f.Bool, arr(u, u)], lambda a, mode, k:
                 at(mode, u, a, call(k, a)))
    read = gen(lambda p: bind([f.sub(sig, 'P', p), p], lambda k, x:
               call(k, x, f.false, lam(p, lambda y:
                    call(k, y, f.true, f.const(p, sample))))))
    yield sig, table, read, 0
    # Hidden answer type and a nested negative leaf.
    sig = all_t(lambda r: arr(arr(arr(P, u), r), r))
    table = gen(lambda r: lam(arr(arr(u, u), r), lambda k: call(k, f.identity(u))))
    read = gen(lambda p: bind([f.sub(sig, 'P', p), p], lambda h, x:
               at(h, u, lam(arr(p, u), lambda k: call(k, x)))))
    yield sig, table, read, 0


def boundaries():
    # U=O has no closed seed. The theorem uses an independent free one.
    sig = arr(P, O)
    table = f.identity(O)
    read = gen(lambda p: f.identity(arr(p, O)))
    checked(read, all_t(lambda p: arr(arr(p, O), p, O)))
    checked(table, f.sub(sig, 'P', O))
    ensure(same(at(read, O, table, w), w), 'empty premise')
    for simple in (True, False):
        ensure(drivers(O, sig, table, read, 0, simple), 'closed seed assumed')
    # An actual operand P can survive although the closed check succeeds.
    wrong = gen(lambda p: bind([arr(p, I), p],
                lambda h, v: call(h, at(call(h, v), p, v))))
    checked(wrong, all_t(lambda p: arr(arr(p, I), p, I)))
    result = at(wrong, I, f.identity(I), w)
    checked(result, I, [], {w: I})
    ensure(same(f.sub(result, w[1], iid), iid), 'closed control')
    ensure(same(result, at(w, I, w)) and not same(result, w), 'private operand')


def run(u, sample):
    records = [*examples(u, sample), *trials(u, sample)]
    pairs = set()
    for sig, table, read, expected in records:
        f.steps = 0
        checked(table, f.sub(sig, 'P', u))
        checked(read, all_t(lambda p: arr(f.sub(sig, 'P', p), p, u)))
        ensure(same(at(read, u, table, w), w), 'premise')
        pairs.update(observe(u, sample, sig, table, read, expected))
        for simple in (True, False):
            hits = [i for i in range(count(sig)) if drivers(u, sig, table, read, i, simple)]
            ensure(hits == [expected], 'driver')
    ensure(pairs == {(0, 0), (1, 0)}, 'callback coverage')
    print(len(records), 'readers, both cancellations and unique inputs agree')


if __name__ == '__main__':
    sequential()
    boundaries()
    for body in (arr(P, I), arr(P, P), layer(arr(P, P)), all_t(lambda q: arr(q, P, q))):
        forward(body)
        backward(existential(body))
    print('Both conditional reductions, abstract and visible type choices passed')
    run(I, iid)
    run(layer(I), pack(I, O, abort(I)))
