"""Route A #117. Check the changing-input counterexample and full package transport."""
from cancellation import (I, J, O, X, abort, all_t, arr, at, call,
                          checked, depth, ensure, f, gen, iid, lam, layer, nf,
                          pack, pair, pair_type, same, subst, types, w, x)


A, Z = ('T', 'A'), ('T', 'Z')


def neutral(t):
    u = arr(I, t)
    # V(X)=X→U. P j b = j. In the selected call the first input survives
    # as a neutral term in the stack, but the result ignores it.
    p = lam(arr(X, u), lambda j: f.const(X, j))
    b = at(('v', 'h'), X, x)
    ensure(nf(b) == b and b != x, 'expected another neutral input')
    g = 'v', 'g'
    r = 'lam', 'h', I, call(g, b, x, ('v', 'h'))
    checked(r, u, [X], {g: arr(X, X, u), x: X})
    for arg in (b, x):
        out = 'lam', 'h', I, call(p, J, arg, x, ('v', 'h'))
        checked(out, u, [X], {x: X, J: arr(X, u)})
        ensure(same(out, call(J, x)), 'replacement failed')
    broken = 'lam', 'h', I, call(p, J, x, b, ('v', 'h'))
    ensure(not same(broken, call(J, x)), 'live second input ignored')


def fields(a, z, t):
    return subst(t, {A: a, Z: z})


def family(t):
    return all_t(lambda a: arr(all_t(lambda z: arr(arr(z, fields(a, z, t)), arr(z, a), a)), a))


def first(a, b):
    return lam(pair_type(a, b), lambda p: at(p, a, lam(a, lambda x1: f.const(b, x1))))


def second(a, b):
    return lam(pair_type(a, b), lambda p: at(p, b, f.const(a, f.identity(b))))


def converse(t):
    # V(A,Z) = A × (Z × U). The other field has result A.
    v = pair_type(A, pair_type(Z, t))
    d = family(v)

    def encode(a, k):
        seed = at(k, O, abort(fields(a, O, v)), abort(a))
        return gen(lambda z: lam(arr(z, t), lambda j: at(k, z,
            lam(z, lambda b: pair(a, pair_type(z, t), seed, pair(z, t, b, call(j, b)))),
            f.const(z, seed))))

    def retrieve(y, s, z, g):
        seed = at(s, O, abort(t))
        # Use a second seed syntactically before reduction.
        def recover(b):
            value = call(second(z, t), call(second(y, pair_type(z, t)), call(g, b)))
            return call(f.const(y, value), seed)
        return at(s, z, lam(z, recover))

    e = lam(layer(t), lambda p: gen(lambda a:
        lam(all_t(lambda z: arr(arr(z, fields(a, z, v)), arr(z, a), a)),
            lambda k: at(p, a, encode(a, k)))))
    out = gen(lambda y: lam(all_t(lambda z: arr(arr(z, t), y)), lambda s:
        at(call(e, w), y, gen(lambda z: lam(arr(z, fields(y, z, v)), lambda g:
            f.const(arr(z, y), retrieve(y, s, z, g)))))))
    checked(e, arr(layer(t), d))
    checked(out, layer(t), [], {w: layer(t)})
    ensure(same(out, w), 'free package not returned')


def option(b):
    return all_t(lambda r: arr(arr(arr(I, b), arr(b, I), b, r), r, r))


def none(b):
    return gen(lambda r: f.const(arr(arr(I, b), arr(b, I), b, r), f.identity(r)))


def some(b, up, down, seed):
    return gen(lambda r: lam(arr(arr(I, b), arr(b, I), b, r), lambda h:
        f.const(r, call(h, up, down, seed))))


def leaf(b):
    return pack(b, O, abort(b))


def marked(t):
    if t[0] == 'T':
        return t
    if t[0] == 'arr':
        return arr(marked(t[1]), marked(t[2]))
    v = 'T', t[1]
    return 'all', t[1], arr(option(v), layer(v), marked(t[2]))


def move(t, value, a, z, fwd, back, left, right, reverse=False):
    if t[0] == 'T':
        if t == A:
            return call(back if reverse else fwd, value)
        if t == Z:
            return call(right if reverse else left, value)
        return value

    def go(b, p, swap=False):
        return move(b, p, a, z, fwd, back, left, right, reverse != swap)

    if t[0] == 'all':
        return gen(lambda v: go(f.sub(t[2], t[1], v), at(value, v)))
    domain = fields(I, I, t[1]) if reverse else fields(a, z, t[1])
    return lam(domain, lambda p: go(t[2], call(value, go(t[1], p, True))))


def handler(a, field):
    return all_t(lambda z: arr(option(z), layer(z), arr(z, fields(a, z, field)), arr(z, a), a))


def seed(a, k, field):
    return at(k, O, none(O), leaf(O), abort(fields(a, O, field)), abort(a))


def identity_split(template):
    field = marked(template)
    d = marked(family(template))
    e = lam(I, lambda b: gen(lambda a: f.const(option(a), f.const(layer(a),
        lam(handler(a, field), lambda k: at(b, a, seed(a, k, field)))))))
    r = lam(d, lambda t: gen(lambda a: lam(a, lambda arg:
        at(t, a, none(a), leaf(a), gen(lambda z: f.const(option(z), f.const(layer(z),
            f.const(arr(z, fields(a, z, field)), f.const(arr(z, a), arg)))))))))
    checked(e, arr(I, d))
    checked(r, arr(d, I))
    ensure(same(call(r, call(e, w)), w), 'I split')

def transport(template, t, embed, project, inj, ret, full, wrong=False, earlier=None):
    # Verify the lift from W ≤ F_l(I,I), for P=W or P=G(W).
    field = subst(marked(template), earlier or {})
    carrier = subst(marked(family(template)), earlier or {})
    checked(embed, arr(t, fields(I, I, field)))
    checked(project, arr(fields(I, I, field), t))
    ensure(same(call(project, call(embed, w)), w), 'field premise')
    p = layer(t) if full else t
    initial = call(inj, iid)
    default = leaf(t) if full else initial

    def push(d, a, m, k):
        answer = seed(a, k, field)
        tag = some(t, inj, ret, initial if full else d)
        data = d if full else leaf(t)

        def request(up, down):
            r = lam(t, lambda b: move(field, call(embed, b), a, t, up, down, inj, ret))
            return at(k, t, tag, data, r, f.const(t, answer))

        return at(m, a, lam(arr(I, a), lambda up: lam(arr(a, I), lambda down:
            f.const(a, request(up, down)))), answer)

    enc = lam(p, lambda d: gen(lambda a: lam(option(a), lambda m:
        f.const(layer(a), lam(handler(a, field), lambda k: push(d, a, m, k))))))
    a = pair_type(I, p)
    up = lam(I, lambda b: pair(I, p, b, default))
    down = first(I, p)
    a0 = pair(I, p, iid, default)

    def invoke(z, n, q, r):
        def answer(inc, out, b):
            v = lam(z, lambda z1: call(project,
                move(field, call(r, z1), a, z, up, down, inc, out, True)))
            if full:
                result = gen(lambda y: lam(all_t(lambda l: arr(arr(l, t), y)), lambda s:
                    at(q, y, gen(lambda l: lam(arr(l, z), lambda g:
                        at(s, l, lam(l, lambda x1: call(v, call(g, x1)))))))))
            else:
                result = call(v, b)
            return pair(I, p, iid, result)

        return at(n, a, lam(arr(I, z), lambda inc: lam(arr(z, I), lambda out:
            lam(z, lambda b: answer(inc, out, b)))), a0)

    k = gen(lambda z: lam(option(z), lambda n: lam(layer(z), lambda q:
        lam(arr(z, fields(a, z, field)), lambda r: f.const(arr(z, a), invoke(z, n, q, r))))))
    tag = none(a) if wrong else some(a, up, down, a0)
    dec = lam(carrier, lambda source: call(second(I, p), at(source, a, tag, leaf(a), k)))
    checked(enc, arr(p, carrier))
    checked(dec, arr(carrier, p))
    ensure(same(call(dec, call(enc, w)), w) != wrong, 'wrong free composite')
    return enc, dec


def examples(shape, nested):
    f.steps = 0
    # Keep outer and inner names distinct. Set earlier types to raw I
    # after inserting the two markers at every universal.
    p, q = ('T', 'P'), ('T', 'Q')
    earlier = {p: I, q: I} if nested else {}
    h = arr(p, A, q, Z, shape) if nested else shape
    template = arr(arr(h, h), A)
    t = fields(I, I, subst(marked(template), earlier))
    inj = lam(I, lambda b: f.const(t[1], b))
    ret = lam(t, lambda h: call(h, f.identity(t[1][1])))
    checked(inj, arr(I, t))
    checked(ret, arr(t, I))
    ensure(same(call(ret, call(inj, w)), w), 'I in leaf')
    ensure(depth(t) <= depth(family(template)), 'one-layer depth')
    args = (template, t, f.identity(t), f.identity(t), inj, ret)
    transport(*args, True, earlier=earlier)
    if nested:
        e, d = transport(*args, False, earlier=earlier)
        outer = subst(family(template), {p: A, q: Z})
        ensure(depth(t) + 2 <= depth(family(outer)), 'two-layer depth')
        transport(outer, t, e, d, inj, ret, True)
        transport(outer, t, e, d, inj, ret, True, wrong=True)


if __name__ == '__main__':
    count = 0
    for length in range(2, 8):
        for body in types(length):
            f.steps = 0
            neutral(body)
            converse(body)
            count += 1
    print('PASS', count, 'ignored first inputs, live second inputs and open converses')
    identity_split(arr(A, Z, A))
    print('PASS I split at marked package')
    count = 0
    for length in range(1, 6):
        for shape in types(length, (A, Z)):
            examples(shape, count % 10 == 1)
            count += 1
    print('PASS', count, 'free package transports,', (count + 8) // 10, 'nested and negative tests')
