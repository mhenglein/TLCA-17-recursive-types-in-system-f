"""One public position transfers the two endpoints of the same fresh function."""
from functools import cache

import activations as a
import power as p
from activations import (all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, G, H, I, identity, lam, pack,
                         sf, two, unit)
from paths import run, spine, ty, same


def held(t, w):
    return arr(arr(t, t), w)


@cache
def relay(b, d):
    return all_t(lambda h: all_t(lambda k: all_t(lambda p: all_t(lambda w:
        all_t(lambda z: arr(arr(b, h), arr(k, p, b), held(b, w),
            arr(arr(d, h), arr(k, p, d), held(d, w), z), z))))))


def five(body):
    return gen(lambda h: gen(lambda k: gen(lambda p: gen(lambda w: gen(lambda z:
        body(h, k, p, w, z))))))


def invoke(op, h, k, p, w, z, f, g, x, cont):
    return at(at(at(at(at(op, h), k), p), w), z, f, g, x, cont)


def triple(h, k, p, w, b, body):
    return two(arr(b, h), arr(k, p, b), lambda f, g: lam(held(b, w), lambda x: body(f, g, x)))


def direct(b):
    return five(lambda h, k, p, w, z: triple(h, k, p, w, b,
        lambda f, g, x: lam(arr(arr(b, h), arr(k, p, b), held(b, w), z),
            lambda u: call(u, f, g, x))))


@cache
def pair(b, r):
    return all_t(lambda d: arr(arr(b, d), arr(d, b), relay(b, d), r))


@cache
def data(b):
    return all_t(lambda r: arr(pair(b, r), r))


def record(b):
    return gen(lambda y: lam(pair(b, y), lambda k:
        at(k, b, identity(b), identity(b), direct(b))))


def read_change(b, d, up, down, x):
    def adjust(l, op):
        def body(h, k, p, w, z):
            def inputs(f, g, v):
                continued = arr(arr(l, h), arr(k, p, l), held(l, w), z)
                return lam(continued, lambda c: invoke(op, h, k, p, w, z,
                    compose(d, f, down), two(k, p, lambda i, j: call(up, call(g, i, j))),
                    lam(arr(d, d), lambda m:
                        call(v, compose(b, down, compose(b, m, up)))), c))
            return triple(h, k, p, w, b, inputs)
        return five(body)
    return gen(lambda y: lam(pair(b, y), lambda k: at(x, y, gen(lambda l:
        two(arr(d, l), arr(l, d), lambda m, n: lam(relay(d, l), lambda op:
            at(k, l, compose(b, m, up), compose(l, down, n), adjust(l, op))))))))


@cache
def method(t):
    return all_t(lambda b: arr(arr(b, t), data(b)))


@cache
def shell(u):
    return all_t(lambda t: arr(arr(method(t), u, t), t))


def keys(u):
    s = shell(u)
    q = s[2][1][1]
    return s[1], q[1], q[2][2][2][1][1]


def neutral(t):
    return gen(lambda b: const(arr(b, t), record(b)))


def use(x, h):
    return gen(lambda b: at(h, b, const(b, x)))


def opening(z, b, target, body):
    return at(at(z, b), target, gen(lambda d: two(arr(b, d), arr(d, b),
        lambda i, r: lam(relay(b, d), lambda op: body(d, i, r, op)))))


def change(t, c, first_op, z, q):
    def left(b, f, result, h):
        w = pair(b, result)

        def at_inner(d, i, r, op):
            def through_first(fd, ignore, h0):
                def end(ignore, g, h1):
                    fc = lam(d, lambda x: call(g, x, unit))
                    return at(read_change(b, d, i, r, at(q, d, fc)), result, call(h1, identity(c)))
                return invoke(first_op, t, d, I, w, result, identity(t),
                    lam(d, lambda x: const(I, call(fd, x))),
                    const(arr(t, t), call(h0, identity(d))),
                    triple(t, d, I, w, c, end))
            return invoke(op, t, b, I, w, result, f,
                lam(b, lambda x: const(I, x)), const(arr(b, b), h), triple(t, b, I, w, d, through_first))
        return opening(z, b, result, at_inner)
    return gen(lambda b: lam(arr(b, t), lambda f: gen(lambda y:
        lam(pair(b, y), lambda h: left(b, f, y, h)))))


def act(u, z):
    def body(w, t, k):
        def at_leading(c, i, r, op):
            def resume(ignore, kc, unused):
                return call(r, at(w, c, two(method(c), u, lambda q, v:
                    call(kc, change(t, c, op, z, q), v))))
            return invoke(op, t, method(t), u, I, t, identity(t), k, const(arr(t, t), unit),
                          triple(t, method(t), u, I, c, resume))
        return opening(z, t, t, at_leading)
    return lam(shell(u), lambda w: gen(lambda t: lam(arr(method(t), u, t),
        lambda k: body(w, t, k))))


def put(v, value):
    return gen(lambda t: lam(arr(method(t), v, t), lambda k: call(k, neutral(t), value)))


def mark(v, t, n, slot=1):
    return p.mark(shell(v), t, {keys(v)[slot]: n})


def expected(u, n, change_slots=(0, 1)):
    return lam(shell(u), lambda w: p.mark(shell(u), w, {keys(u)[i]: n for i in change_slots}))


def split():
    u = I
    v = shell(u)
    e = lam(v, lambda w: put(v, w))
    d = lam(shell(v), lambda t: at(t, v, two(method(v), v,
        lambda q, z: call(act(u, use(z, q)), z))))
    p.closed(e, arr(v, shell(v)))
    p.closed(d, arr(shell(v), v))
    w = free(v)
    for n in (0, 1, 2):
        got = call(d, mark(v, call(e, w), n))
        check("split %d" % n, v, got, call(expected(u, n), w))
        if n:
            check("return mark %d" % n, v, call(d, mark(v, call(e, w), n, slot=2)), got)
            both = p.mark(shell(v), call(e, w), {key: n for key in keys(v)[1:]})
            check("both marks %d" % n, v, call(d, both), call(expected(u, 2*n), w))
            for slots in ((0,), (1,), (0, 2)):
                check("omission %d %s" % (n, slots), v, got, call(expected(u, n, slots), w), False)
    trace = run("joint", v, shell(v), e, d)
    _, b, d0 = keys(v)
    a0, b0, _ = keys(u)
    (outer, first), (inner, second), (result, _) = trace.histories[:3]
    ensure([trace.tags[tag][1] for tag in first] == [b, d0, a0], "leading route")
    ensure([trace.tags[tag][1] for tag in second] == [b, d0, b0], "inner route")
    ensure(first[0] != second[0] and outer != inner, "two real activations")
    for x in (outer, inner):
        length, slots = trace.reduced[x]
        ensure(length == 1 and slots[0] == slots[1] != slots[2], "round trip cancels")
    # Check the actual path of the surviving free term, independently of type history.
    for name, t, activations in (
        ("k", arr(method(outer), u, outer), [first[0]]),
        ("f", arr(inner, outer), [first[0], second[0]]),
        ("h", pair(inner, result), [first[0], second[0]])):
        candidates = [gates for expected_ty, gates in trace.carries if same(expected_ty, t)]
        ensure(len(candidates) == 1, "one requested input")
        gates, = candidates
        uses = [g.env[b][2] for g in gates if b in sf.free(g.ty)]
        ensure(uses == activations, "literal B on " + name)
        returns = [g.env[d0][2] for g in gates if d0 in sf.free(g.ty)]
        ensure(returns == [first[1], second[1]][:len(uses)], "literal D on " + name)
        print("PASS", name, len(gates), "crossings,", len(uses), "B uses")


@cache
def witness(z):
    return p.witness(shell(z))


def handler(u, y):
    return all_t(lambda z: arr(witness(z), arr(z, u), y))


def read(u, v, decode, y, g, t):
    s = shell(u)
    seed = at(g, sf.O, lam(sf.O, lambda o: at(o, s)), lam(sf.O, lambda o: at(o, y)),
              pack(sf.O, sf.O, identity(sf.O)))

    def consume(q, z, m, j):
        promote = lam(shell(z), lambda w: gen(lambda t0: lam(arr(method(t0), u, t0),
            lambda k: at(w, t0, two(method(t0), z, lambda q0, x: call(k, q0, call(j, x)))))))
        adapted = compose(shell(z), act(u, use(seed, q)), promote)
        return at(m, y, p.lift_step(shell(z), y, g, adapted), seed)

    def open_field(q, value):
        h = gen(lambda z: two(witness(z), arr(z, u), lambda m, j: consume(q, z, m, j)))
        return at(call(decode, value), y, h)
    return at(t, y, two(method(y), v, open_field))


def build(u, v, encode, rec, payload):
    s = shell(u)
    m = gen(lambda y: lam(p.step(s, y), lambda g:
        const(y, at(g, s, identity(s), at(rec, y, g), payload))))
    return put(v, at(encode, u, m, identity(u)))


def once(t, encoder, decoder):
    """Use exactly one named abstract hypothesis. There is no extra rule in nf."""
    dec, args = spine(sf.head(t))
    ensure(dec == decoder and [k for k, _ in args] == ["app", "at", "app"], "decoder")
    enc, code = spine(sf.head(args[0][1]))
    ensure(enc == encoder and [k for k, _ in code] == ["at", "app", "app"], "encoder")
    rhs = at(args[2][1], *(term for _, term in code))
    ensure(same(ty(t), ty(rhs)), "hypothesis instances have the same type")
    return rhs


def step(hypothetical):
    y, x = atom(), atom()
    u = atom() if hypothetical else I
    s = shell(u)
    if hypothetical:
        # Abstract M-extended one-map equation at a single carrier u.
        v = u
        encode = free(handler(u, u))
        decode = free(arr(u, all_t(lambda t: arr(handler(u, t), t))))
        mode = "one hypothesis"
    else:
        # Real, closed polymorphic implementation at *different* carriers.
        v = all_t(lambda t: arr(handler(u, t), t))
        encode = gen(lambda z: two(witness(z), arr(z, u), lambda m, j:
            gen(lambda r: lam(handler(u, r), lambda b: at(b, z, m, j)))))
        decode = identity(v)
        p.closed(encode, handler(u, v))
        mode = "changing type"
    runner = gen(lambda r: lam(p.step(s, r), lambda g:
        lam(shell(v), lambda t: read(u, v, decode, r, g, t))))
    rec = runner if hypothetical else free(all_t(lambda r: arr(p.step(s, r), s, r)))
    cons = lam(G(s), lambda b: build(u, v, encode, rec, b))
    ensure(same(ty(runner), all_t(lambda r: arr(p.step(s, r), shell(v), r))), "recursor type")
    ensure(same(ty(cons), arr(G(s), shell(v))), "constructor type")
    payload, g = free(G(s)), free(p.step(s, y))
    j, h = free(arr(x, s)), free(H(s, y))
    handler_step = gen(lambda z: two(arr(z, s), arr(z, G(s)), lambda inc, go:
        lam(G(z), lambda b: a.mapped(z, s, inc, b))))

    def rhs(term):
        return once(term, encode, decode) if hypothetical else term

    for n in (0, 1, 2):
        tag = mode + " %d" % n
        first = expected(u, n)
        got = rhs(at(runner, y, g, mark(v, call(cons, payload), n)))
        adjusted = at(rec, y, p.lift_step(s, y, g, first))
        target = at(g, s, first, adjusted, payload)
        check(tag + " full step", y, got, target)
        check(tag + " unchanged identity", y, got,
              at(g, s, identity(s), adjusted, payload), n == 0)
        check(tag + " unchanged recursion parameter", y, got,
              at(g, s, first, at(rec, y, g), payload), n == 0)
        value = mark(v, call(cons, pack(s, x, j)), n)
        ans = at(rhs(at(runner, G(s), handler_step, value)), y, h)
        check(tag + " open map", y, ans, at(h, x, compose(x, first, j)))
        for slot in (0, 1):
            check(tag + " drop %d" % slot, y, ans,
                  at(h, x, compose(x, expected(u, n, (slot,)), j)), n == 0)


if __name__ == "__main__":
    split()
    step(False)
    step(True)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
