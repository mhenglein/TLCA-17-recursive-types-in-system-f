"""Route A #117. A fixed existential type for a whole grammar, up to open beta-eta."""
from functools import cache
from itertools import product

from private import bind, lift
from cancellation import (I, O, abort, all_t, arr, at, call, checked,
                          ensure, f, gen, iid, lam, layer, nf, pack, same, types, w)


# Grammar for this check. 0 means a map to O, 1 means a closed inhabitant.
L = all_t(lambda a: arr(all_t(lambda _: a), a))
tag = gen(lambda a: lam(all_t(lambda _: a), lambda k: at(k, I)))
rules = [('O', ()), ('L', ()), ('G', (0,)), ('G', (1,))]
rules += [('arr', sorts) for sorts in product((0, 1), repeat=2)]


def output(name, sorts):
    if name == 'arr':
        return int(not sorts[0] or sorts[1])
    return int(name != 'O')


def build(name, args):
    if name == 'G':
        return layer(*args)
    if name == 'arr':
        return arr(*args)
    return L if name == 'L' else O


def move(name, src, dst, pairs):
    if name == 'G':
        (e, d), = pairs
        return lift(*src, *dst, e), lift(*dst, *src, d)
    if name == 'arr':
        (a, b), (c, d) = pairs
        return (lam(arr(*src), lambda h: lam(dst[0], lambda p: call(c, call(h, call(b, p))))),
                lam(arr(*dst), lambda h: lam(src[0], lambda p: call(d, call(h, call(a, p))))))
    u = build(name, ())
    return f.identity(u), f.identity(u)


def methods(key, states):
    tys = [key, arr(key, key)]
    for name, sorts in rules:
        a = build(name, [states[i] for i in sorts])
        r = states[output(name, sorts)]
        tys.extend((arr(key, a, r), arr(key, r, a)))
    return tys


def handler(a, sort):
    return all_t(lambda k: all_t(lambda c0: all_t(lambda c1:
        arr(*methods(k, (c0, c1)), (c0, c1)[sort], a))))


carriers = [all_t(lambda a: arr(handler(a, i), a)) for i in range(2)]


@cache
def info(tree):
    # Return the type, its class, and a point or a refutation.
    name, *children = tree
    sub = [info(t) for t in children]
    t = build(name, [a for a, _, _ in sub])
    i = output(name, tuple(s for _, s, _ in sub))
    if name == 'G':
        witness = pack(sub[0][0], O, abort(sub[0][0]))
    elif name == 'arr':
        (a, sa, pa), (b, sb, pb) = sub
        if sb:
            witness = f.const(a, pb)
        elif not sa:
            witness = lam(a, lambda x: at(call(pa, x), b))
        else:
            witness = lam(t, lambda h: call(pb, call(h, pa)))
    else:
        witness = tag if i else f.identity(O)
    checked(witness, t if i else arr(t, O))
    return t, i, witness


def transfers(slots):
    types = [info(t)[0] for t in slots]
    c = all_t(lambda a: arr(arr(*types, a), a))
    splits = {}
    for i, u in enumerate(slots):
        t, s, p = info(u)

        def insert(x):
            args = [x if v == u else info(v)[2] if s else at(call(p, x), info(v)[0])
                    for v in slots]
            return gen(lambda a: lam(arr(*types, a), lambda h: call(h, *args)))

        e = lam(t, insert)
        d = lam(c, lambda q: at(q, t, bind(types, lambda *xs: xs[i])))
        checked(e, arr(t, c))
        checked(d, arr(c, t))
        ensure(same(call(d, call(e, w)), w), 'slot does not preserve the variable')
        splits[u] = e, d
    return c, splits


def index(count):
    key = all_t(lambda a: arr(*([a] * count), a))
    values = [gen(lambda a: bind([a] * count, lambda *xs: xs[i])) for i in range(count)]
    step = lam(key, lambda i: at(i, key, *values[1:], values[0]))
    return key, values[0], step


def profile(tree):
    return tree[0], tuple(info(v)[1] for v in tree[1:])


def compile_split(tree, wrong=False):
    # The encoder chooses a table that has an entry even for unused profiles.
    rows = {(name, sorts): [(name, *(('L',) if i else ('O',) for i in sorts))]
            for name, sorts in rules}
    slots = [[('O',)], [('L',)]]

    def add(t):
        for v in t[1:]:
            add(v)
        bucket = rows[profile(t)]
        if t not in bucket:
            bucket.append(t)
        targets = slots[info(t)[1]]
        if t not in targets:
            targets.append(t)

    for bucket in rows.values():
        add(bucket[0])
    add(tree)
    (c0, slots0), (c1, slots1) = map(transfers, slots)
    states = c0, c1
    split = slots0 | slots1
    width = max(map(len, rows.values()))
    key, first, nxt = index(width)
    actual = [first, nxt]
    for (name, sorts), nodes in rows.items():
        src = [states[i] for i in sorts]
        left = build(name, src)
        right = states[output(name, sorts)]
        into, out = [], []
        for t in nodes:
            # Convert public operations on private state to operations on slots.
            dst = [info(v)[0] for v in t[1:]]
            p, q = move(name, dst, src, [split[v] for v in t[1:]])
            e, d = split[t]
            into.append(lam(left, lambda x: call(e, call(q, x))))
            out.append(lam(right, lambda x: call(p, call(d, x))))
        for ty, entries in [(arr(left, right), into), (arr(right, left), out)]:
            actual.append(lam(key, lambda k: at(k, ty, *entries,
                                                *([entries[0]] * (width-len(entries))))))

    ty, sort, _ = info(tree)
    target = carriers[sort]
    enc = lam(ty, lambda x: gen(lambda a: lam(handler(a, sort), lambda h:
        at(at(at(h, key), c0), c1, *actual, call(split[tree][0], x)))))

    def receive(k, x, y):
        abstract = x, y

        def body(start, step, *args):
            def read(t):
                name, sorts = profile(t)
                i = 2 * rules.index((name, sorts))
                idx = start
                if not wrong or t != tree:
                    for _ in range(rows[name, sorts].index(t)):
                        idx = call(step, idx)
                children = t[1:]
                src = [info(v)[0] for v in children]
                dst = [abstract[j] for j in sorts]
                plus, minus = move(name, src, dst, [read(v) for v in children])
                return (lam(info(t)[0], lambda v: call(args[i], idx, call(plus, v))),
                        lam(abstract[info(t)[1]], lambda v: call(minus, call(args[i+1], idx, v))))
            return call(read(tree)[1], args[-1])
        return bind([*methods(k, abstract), abstract[sort]], body)

    dec = lam(target, lambda p: at(p, ty, gen(lambda k: gen(lambda x: gen(lambda y:
        receive(k, x, y))))))
    checked(enc, arr(ty, target))
    checked(dec, arr(target, ty))
    q = call(dec, call(enc, w))
    checked(nf(q), ty, [], {w: ty})
    ensure(same(q, w) != wrong, 'wrong round trip')
    return width, ty, target


def trees(size):
    if size == 1:
        yield ('O',)
        yield ('L',)
        return
    for t in trees(size-1):
        yield 'G', t
    for n in range(1, size-1):
        for x, y in product(trees(n), trees(size-1-n)):
            yield 'arr', x, y


E = all_t(lambda a: arr(all_t(lambda b: arr(b, a)), a))


def test_point(target, send, read):
    e = lam(E, lambda p: gen(lambda a: lam(send[0](a), lambda k:
        at(p, a, gen(lambda b: lam(b, lambda y: send[1](k, b, y)))))))
    d = lam(target, lambda p: gen(lambda a: lam(all_t(lambda b: arr(b, a)), lambda u:
        at(p, a, read(u)))))
    checked(e, arr(E, target))
    checked(d, arr(target, E))
    ensure(same(call(d, call(e, w)), w), 'free point package')
    b, y, r, u = ('T', 'b'), ('v', 'y'), ('T', 'r'), ('v', 'u')
    bad = gen(lambda a: lam(all_t(lambda z: arr(z, a)), lambda h: at(h, b, y)))
    out = at(call(d, call(e, bad)), r, u)
    checked(out, r, [b, r], {u: all_t(lambda z: arr(z, r)), y: b})
    ensure(same(out, at(u, b, y)) and not same(out, at(u, I, iid)), 'literal hidden point')


def table_point():
    def send(k, b, y):
        data = [y, f.identity(b)]
        for name, sorts in rules:
            t = (name, *(('L',) if i else ('O',) for i in sorts))
            ty, sort, p = info(t)
            e, d = (f.const(ty, tag), f.const(L, p)) if sort else (p, abort(ty))
            data.extend((f.const(b, e), f.const(b, d)))
        return at(at(at(k, b), O), L, *data, tag)

    def read(u):
        return gen(lambda b: gen(lambda x: gen(lambda y:
            bind([*methods(b, (x, y)), y], lambda z, *_: at(u, b, z)))))

    test_point(carriers[1], (lambda a: handler(a, 1), send), read)


def coalgebra():
    # The base contains a type name but no corresponding point.
    def k(a):
        return all_t(lambda c: arr(c, arr(c, layer(c)), a))

    n = all_t(lambda a: arr(k(a), a))
    ensure(not survives(n), 'coalgebra accepted')

    def hide(c, x, step):
        return gen(lambda a: lam(k(a), lambda h: at(h, c, x, step)))

    def advance(c, x, step):
        send = lam(c, lambda y: hide(c, y, step))
        return call(lift(c, n, send), call(step, x))

    test_point(n, (k, lambda h, c, x: at(h, c, x, f.const(c, pack(c, O, abort(c))))),
               lambda u: gen(lambda c: lam(c, lambda x: f.const(arr(c, layer(c)), at(u, c, x)))))

    read = gen(lambda c: lam(c, lambda x: lam(arr(c, layer(c)), lambda h:
        advance(c, x, h))))
    d = lam(n, lambda t: at(t, layer(n), read))
    e = lam(layer(n), lambda p: hide(layer(n), p, lift(n, layer(n), d)))
    j = lam(n, lambda v: call(e, call(d, v)))
    checked(e, arr(layer(n), n))
    checked(d, arr(n, layer(n)))
    ensure(same(call(d, call(e, w)), call(lift(n, n, j), w)), 'weak equation')
    ensure(not same(call(d, call(e, w)), w), 'free carrier was preserved')

    phi = lam(L, lambda l: gen(lambda a:
        lam(all_t(lambda z: arr(arr(z, L), a)), lambda h:
            at(l, a, gen(lambda z: at(h, z, f.const(z, l)))))))
    embed = lam(L, lambda l: hide(L, l, phi))
    forget = lam(layer(n), lambda p: gen(lambda a: lam(all_t(lambda _: a), lambda h:
        at(p, a, gen(lambda z: f.const(arr(z, n), at(h, z)))))))
    ret = lam(n, lambda t: call(forget, call(d, t)))
    checked(embed, arr(L, n))
    checked(ret, arr(n, L))
    ensure(same(call(ret, call(j, w)), call(ret, w)), 'invariant')
    base, up, down = L, embed, ret
    for level in range(7):
        f.steps = 0
        checked(up, arr(base, n))
        checked(down, arr(n, base))
        ensure(same(call(down, call(up, w)), w), 'wrong last variable')
        up = lam(layer(base), lambda p: call(e, call(lift(base, n, up), p)))
        down = lam(n, lambda t: call(lift(n, base, down), call(d, t)))
        base = layer(base)
    print('PASS fixed pair through six layers over L, failure over its own carrier', flush=True)


def run():
    counts = [0, 0]
    for size in range(1, 5):
        for tree in trees(size):
            f.steps = 0
            _, ty, public = compile_split(tree)
            _, s, _ = info(tree)
            counts[s] += 1
            ensure(ty == info(tree)[0] and public == carriers[s], 'changed target')
    print('PASS', sum(counts), 'types through size four:', counts, 'by class', flush=True)
    t = ('L',)
    for n in range(1, 9):
        f.steps = 0
        t = 'G', t
        width, _, public = compile_split(t)
        ensure(width == n and public == carriers[1], 'wrong width or carrier')
    print('PASS G^n(L) at one carrier for n=1..8, returning the open variable', flush=True)
    l, o = ('L',), ('O',)
    g = 'G', l
    for test in [('G', g), ('arr', g, g), ('arr', ('arr', o, o), o), ('G', ('arr', g, o))]:
        f.steps = 0
        compile_split(test)
        compile_split(test, True)
    print('PASS four wrong root indices fail including a type mapping to O', flush=True)


def fresh(t, env=None):
    # A domain and a later binder on the same path may reuse a printed name.
    if env is None:
        env = {}
    if t[0] == 'T':
        return env[t[1]]
    if t[0] == 'arr':
        return arr(fresh(t[1], env), fresh(t[2], env))
    return all_t(lambda a: fresh(t[2], env | {t[1]: a}))


def path(t):
    vs, fields = set(), []
    while t[0] != 'T':
        if t[0] == 'all':
            vs.add(t[1])
        else:
            fields.append(t[1])
        t = t[2]
    return vs, fields, t[1]


def simple(t):
    return t[0] == 'T' or (t[0] == 'arr' and simple(t[1]) and simple(t[2]))


def full(t, chosen, point):
    if t[0] == 'T':
        return t[1] in chosen
    if t[0] == 'arr':
        return full(t[2], chosen, point)
    body = t
    while body[0] == 'all':
        body = body[2]
    if not f.free(t) and simple(body):
        return True
    if not point:
        return False
    if f.alpha(t) == f.alpha(L):
        return True
    match t:
        case ('all', a, ('arr', ('all', z, ('arr', ('arr', ('T', x), v),
                                                  ('T', r))), ('T', y))):
            return (a == y == r and x == z and not ({a, z} & f.free(v))
                    and full(v, chosen, point))
    return False


def survives(t, point=True, wrong=False):
    _, args, terminal = path(fresh(t))
    for k in args:
        private, fields, end = path(k)
        if end == terminal or end in private:
            chosen = private if wrong else private - {end}
            if any(not full(v, chosen, point) for v in fields):
                return True
    return False


def direct_name():
    # The name observer takes a type alone. The point observer also needs a value.
    t, b, r = ('T', 't'), ('T', 'b'), ('T', 'r')
    c, d, name = ('v', 'c'), ('v', 'd'), ('v', 'name')
    inputs = {c: all_t(lambda x: arr(arr(x, t), t)), d: arr(t, layer(t)),
              name: all_t(lambda _: r)}
    h = gen(lambda z: f.const(arr(z, t), at(name, z)))
    checked(h, all_t(lambda z: arr(arr(z, t), r)), [r, t], {name: inputs[name]})
    j = f.const(b, at(c, O, abort(t)))
    lhs = at(call(d, at(c, b, j)), r, h)
    rhs = at(h, b, j)
    # The one-map equation is a hypothesis. Only check its instance and RHS.
    checked(lhs, r, [r, t, b], inputs)
    checked(rhs, r, [r, t, b], inputs)
    ensure(same(rhs, at(name, b)) and not same(rhs, at(name, I)), 'name handler')
    point = ('v', 'point')
    checked(at(point, b), arr(b, r), [b, r], {point: all_t(lambda z: arr(z, r))})
    print('PASS type-only handler returns R, point handler returns b→R')


def necessary():
    target = layer(E)
    # A correct split whose private terminal must be assigned a preimage.
    def k(a):
        return all_t(lambda r: arr(arr(arr(target, a), r), r))

    t = all_t(lambda a: arr(k(a), a))
    e = lam(target, lambda p: gen(lambda a: lam(k(a), lambda h:
        at(h, arr(I, a), lam(arr(target, a), lambda g: f.const(I, call(g, p))), iid))))
    d = lam(t, lambda p: at(p, target, gen(lambda r:
        lam(arr(arr(target, target), r), lambda k: call(k, f.identity(target))))))
    checked(e, arr(target, t))
    checked(d, arr(t, target))
    ensure(same(call(d, call(e, w)), w), 'private result control')
    ensure(survives(t) and not survives(t, wrong=True), 'mistaken terminal assignment')
    ensure(survives(target) and not survives(layer(L)), 'name vs point')
    ensure(not survives(carriers[1]), 'table accepted')
    for size in range(1, 9):
        for ty in types(size):
            # An extra field supplies identity even if ty itself is empty.
            f.steps = 0
            def extra(a):
                return all_t(lambda z: arr(arr(z, E), arr(ty, ty), a))
            v = all_t(lambda a: arr(extra(a), a))
            enc = lam(target, lambda p: gen(lambda a: lam(extra(a), lambda k:
                at(p, a, gen(lambda z: lam(arr(z, E), lambda g:
                    at(k, z, g, f.identity(ty))))))))
            dec = lam(v, lambda p: gen(lambda a:
                lam(all_t(lambda z: arr(arr(z, E), a)), lambda k:
                    at(p, a, gen(lambda z: lam(arr(z, E), lambda g:
                        f.const(arr(ty, ty), at(k, z, g))))))))
            checked(enc, arr(target, v))
            checked(dec, arr(v, target))
            ensure(same(call(dec, call(enc, w)), w) and survives(v), 'extra field')
    ensure(survives(layer(L), point=False), 'G(L) passes the name test')
    count = sum(1 for n in range(1, 11) for t in types(n))
    named = sum(survives(t, point=False) for n in range(1, 11) for t in types(n))
    print('PASS', count - named, 'of', count, 'excluded for the one-map equation,',
          named, 'undecided')
    rest = sum(survives(t) for n in range(1, 11) for t in types(n))
    print('PASS private terminal and positive controls,', count-rest, 'of', count,
          'closed types through size ten excluded for G(E),', rest, 'undecided')


if __name__ == '__main__':
    run()
    coalgebra()
    table_point()
    print('PASS free point packages in the table and coalgebra, literal point readback')
    direct_name()
    necessary()
