"""Open tests for (44)-(54), a failed law and a successful smaller control."""
from functools import cache

import activations as a
import power as p
from activations import (G, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, pack, sf, two)
from method import empty, nodes
from parents import result
from paths import same, ty
from whole import extract, inject


@cache
def branch(d, z, y):
    return all_t(lambda x: arr(arr(x, d), arr(x, y), arr(z, x), y))


@cache
def method(d, z):
    return all_t(lambda y: arr(p.step(d, y), branch(d, z, y), y))


@cache
def handler(d, r):
    return all_t(lambda z: arr(method(d, z), G(z), r))


@cache
def inner(d):
    return all_t(lambda r: arr(handler(d, r), r))


def put(d, z, m, b):
    return gen(lambda r: lam(handler(d, r), lambda h: at(h, z, m, b)))


def trivial(d):
    zero = lam(sf.O, lambda o: at(o, d))
    m = gen(lambda y: const(p.step(d, y), lam(branch(d, sf.O, y), lambda l:
        at(l, sf.O, zero, lam(sf.O, lambda o: at(o, y)), identity(sf.O)))))
    return put(d, sf.O, m, empty(sf.O))


@cache
def plus(t, b):
    if t[0] == "T":
        return arr(arr(b, b), t)
    if t[0] == "all":
        ensure(b[1] != t[1], "fresh padding parameter")
        return ("all", t[1], plus(t[2], b))
    return arr(plus(t[1], b), plus(t[2], b))


def project(t, b, expr, forward):
    if t[0] == "T":
        return const(arr(b, b), expr) if forward else call(expr, identity(b))
    if t[0] == "all":
        return gen(lambda x:
            project(sf.sub(t[2], t[1], x), b, at(expr, x), forward))
    dom = t[1]
    return lam(plus(dom, b) if forward else dom, lambda u:
        project(t[2], b, call(expr, project(dom, b, u, not forward)), forward))


@cache
def up(t, b):
    return lam(t, lambda v: project(t, b, v, True))


@cache
def down(t, b):
    return lam(plus(t, b), lambda v: project(t, b, v, False))


def wrapping(v, u, b, k, pad=True):
    first = plus(v, b) if pad else v
    second = arr(plus(u, b), b)
    z = a.product(first, second)
    token = compose(plus(u, b), k, down(u, b))
    f = lam(v, lambda x: a.pair(first, second,
                                call(up(v, b), x) if pad else x, token))
    g = lam(z, lambda w: call(down(v, b), a.fst(first, second, w))
            if pad else a.fst(first, second, w))
    return z, f, g


def constructor(v, d, e, rho, pad=True):
    u = inner(d)

    def body(t, b, k):
        z, f, g = wrapping(v, u, b, k, pad)
        m = gen(lambda y: two(p.step(d, y), branch(d, z, y), lambda h, l:
            at(l, v, e, at(rho, y, p.lift_step(v, y, h, e)), g)))
        return call(k, put(d, z, m, mapped(v, z, f, t)))
    return lam(G(v), lambda t: gen(lambda b: lam(arr(u, b), lambda k: body(t, b, k))))


def recursor(v, d, view):
    def handle(y, h, z, m, t):
        branch_arg = gen(lambda x: two(arr(x, d), arr(x, y), lambda f, r:
            lam(arr(z, x), lambda ell:
                at(h, x, compose(x, view, f), r, mapped(z, x, ell, t)))))
        return at(m, y, p.lift_step(d, y, h, view), branch_arg)
    return gen(lambda y: lam(p.step(v, y), lambda h: lam(result(inner(d)), lambda w:
        at(w, y, lam(inner(d), lambda u: at(u, y, gen(lambda z:
            two(method(d, z), G(z), lambda m, t: handle(y, h, z, m, t)))))))))


def no_closed_child(t):
    ensure(sf.free(t), "closed subexpression")
    if t[0] == "arr":
        no_closed_child(t[1])
    if t[0] != "T":
        no_closed_child(t[2])


def direct(v, u, b):
    k = free(arr(u, b))
    q = free(arr(u, b))
    z, f, g = wrapping(v, u, b, k)
    no_closed_child(z)
    _, other, _ = wrapping(v, u, b, q)
    check("open hidden split", arr(v, v), compose(v, g, f), identity(v))
    x = atom()
    j = free(arr(x, v))
    term = pack(v, x, j)
    mb = mapped(v, z, f, term)
    check("open payload", G(v), mapped(z, v, g, mb), term)
    check("distinct tokens", G(z), mapped(v, z, other, term), mb, False)
    received = lam(v, lambda t: a.snd(plus(v, b), arr(plus(u, b), b), call(f, t)))
    check("callback read", arr(u, b), compose(u, call(received, free(v)), up(u, b)), k)
    print("PASS size", nodes(v), "hidden", nodes(z))
    # A second independent producer of the hidden type breaks (48).
    y = atom()
    other_source = free(arr(v, y))
    r = free(arr(v, y))
    older = free(arr(y, v))
    w = pack(y, x, lam(x, lambda xi:
        call(other_source, call(older, call(r, call(j, xi))))))

    def specialize(t, r1, s1):
        w1 = sf.sub(sf.sub(t, other_source[1], s1), r[1], r1)
        return sf.sub(sf.sub(w1, older[1], g), y[1], z)
    ensure(same(ty(w), G(y)), "second producer generic type")
    check("single producer", G(z), specialize(w, other, other), mb, False)
    check("extra producer", G(z), specialize(w, other, f), mb)


def step(v, d, e, view, rho=None):
    u, target = inner(d), result(inner(d))
    r = recursor(v, d, view)
    p.closed(r, all_t(lambda y: arr(p.step(v, y), target, y)))
    closed = rho is None
    rho = r if closed else rho
    c = constructor(v, d, e, rho)
    ensure(same(ty(c), arr(G(v), target)), "constructor typing")
    if closed:
        p.closed(c, arr(G(v), v))
    endo = compose(v, view, e)
    check("composite", arr(v, v), endo, identity(v), not closed)
    y, x = atom(), atom()
    h = free(p.step(v, y))
    j = free(arr(x, v))
    for suffix, t in (("free", free(G(v))), ("pack", pack(v, x, j))):
        actual = call(c, t)
        obs = at(r, y, h, actual)
        expected = at(h, v, endo, at(rho, y, p.lift_step(v, y, h, endo)), t)
        correct = at(h, v, identity(v), at(rho, y, h), t)
        check("step expansion " + suffix, y, obs, expected)
        check("open rule " + suffix, y, obs, correct, not closed)
        check("standard projection " + suffix, target,
              call(inject(u), call(extract(u), actual)), actual, False)
        probe = gen(lambda z: two(arr(z, v), arr(z, G(v)), lambda f, _:
            lam(G(z), lambda payload: mapped(z, v, f, payload))))
        expose = at(r, G(v), probe)
        p.closed(expose, arr(target, G(v)))
        check("necessity " + suffix, G(v), call(expose, actual), t, not closed)
        check("necessity section " + suffix, target,
              call(c, call(expose, actual)), actual, not closed)
        if not closed:
            raw = free(target)
            check("outside outputs " + suffix, target, call(c, call(expose, raw)), raw, False)
            ensure(nodes(G(v)) == 8 + nodes(v), "packet size")
    return c


def binders(t):
    if t[0] == "all":
        yield t[1]
        yield from binders(t[2])
    if t[0] == "arr":
        yield from binders(t[1])
        yield from binders(t[2])


def squares(v, u):
    b = atom()
    x = atom()
    w, extra = free(v), free(plus(v, b))
    k, j = free(arr(u, b)), free(arr(x, v))
    z, f, g = wrapping(v, u, b, k)
    first, second = plus(v, b), arr(plus(u, b), b)
    # Mark only the left component. The same type also occurs on the right.
    for counts in ({v[1]: 1}, {i: 2 for i in binders(v)}):
        def mark(t, y):
            return p.mark(t, y, counts)
        hv = lam(v, lambda y: mark(v, y))
        check("up square", first, mark(first, call(up(v, b), w)),
              call(up(v, b), call(hv, w)))
        check("down square", v, mark(v, call(down(v, b), extra)),
              call(down(v, b), mark(first, extra)))

        def first_only(t):
            return gen(lambda r: lam(arr(first, second, r), lambda h:
                at(t, r, two(first, second, lambda l, n:
                    call(h, mark(first, l), n)))))
        forward = lam(z, first_only)
        check("pair square", z, call(forward, call(f, w)), call(f, call(hv, w)))
        check("reverse pair square", v, call(g, call(forward, call(f, w))), call(hv, w))
        term = pack(v, x, j)
        check("packet action", G(z), mapped(z, z, forward, mapped(v, z, f, term)),
              mapped(v, z, f, pack(v, x, compose(x, hv, j))))
        check("nonidentity", v, call(hv, w), w, False)
        hidden = G(z)[2][1][1]
        x1 = arr(p.domain, x)
        hidden_mark = p.mark(G(z), mapped(v, z, f, term), {hidden: 1})
        both = mapped(z, z, forward, hidden_mark)
        j1 = lam(x1, lambda x0: call(hv, call(j, call(x0, p.point))))
        check("both marks", G(z), both, mapped(v, z, f, pack(v, x1, j1)))
        check("missing hidden mark", G(z), both,
              mapped(v, z, f, pack(v, x, compose(x, hv, j))), False)
        check("read both", G(v), mapped(z, v, g, both), pack(v, x1, j1))


@cache
def short_handler(d, y):
    return all_t(lambda x: arr(arr(x, d), G(x), y))


def decoder(d):
    u = inner(d)

    def body(t, y, z):
        zero = at(z, sf.O, lam(sf.O, lambda o: at(o, d)), empty(sf.O))
        default = gen(lambda x: const(arr(x, d), const(arr(x, y), const(G(x), zero))))

        def read(b, m, payload):
            branch_arg = gen(lambda x: two(arr(x, d), arr(x, y), lambda f, _:
                lam(arr(b, x), lambda ell:
                    at(z, x, f, mapped(b, x, ell, payload)))))
            return at(m, y, default, branch_arg)
        return at(t, y, lam(u, lambda h: at(h, y, gen(lambda b:
            two(method(d, b), G(b), lambda m, payload: read(b, m, payload))))))
    return lam(result(u), lambda t: gen(lambda y: lam(short_handler(d, y), lambda z:
        body(t, y, z))))


def section(v, d, e, rho, smaller, view=None):
    u = inner(d)

    def body(b, k, x, f, t):
        z, alpha, beta = wrapping(x, u, b, k, pad=False)

        def recur(y, h):
            r = at(rho, y, p.lift_step(v, y, h, e))
            if view is None:
                # rho is constant in the v input in this case.
                return const(x, call(r, call(inject(u), trivial(d))))
            return compose(x, r, compose(x, view, f))
        m = gen(lambda y: two(p.step(d, y), branch(d, z, y), lambda h, l:
            at(l, x, f, recur(y, h), beta)))
        return call(k, put(d, z, m, mapped(x, z, alpha, t)))
    return lam(smaller, lambda s: gen(lambda b: lam(arr(u, b), lambda k:
        at(s, b, gen(lambda x: two(arr(x, d), G(x), lambda f, t:
            body(b, k, x, f, t)))))))


def unpadded(v, d, e, rho, view=None):
    u = inner(d)
    target = result(u)
    smaller = all_t(lambda y: arr(short_handler(d, y), y))
    collapse = decoder(d)
    expand = section(v, d, e, rho, smaller, view)
    ensure(nodes(smaller) < nodes(target), "strict size")
    print("PASS smaller", nodes(smaller), "than", nodes(target))
    p.closed(collapse, arr(target, smaller))
    ensure(same(ty(expand), arr(smaller, target)), "section type")
    if view is None:
        p.closed(expand, arr(smaller, target))
    s = free(smaller)
    check("smaller split", smaller, call(collapse, call(expand, s)), s)
    x = atom()
    for suffix, t in (("free", free(G(v))), ("pack", pack(v, x, free(arr(x, v))))):
        for pad in (False, True):
            out = call(constructor(v, d, e, rho, pad), t)
            after = call(collapse, out)
            tag = gen(lambda y: lam(short_handler(d, y), lambda z: at(z, v, e, t)))
            check("decoded " + suffix, smaller, after, tag)
            check(("padded " if pad else "bare ") + suffix, target,
                  call(expand, after), out, not pad)


def closed_rho(v):
    # A defining term of the required type, with no intended law.
    return gen(lambda y: lam(p.step(v, y), lambda h: const(v,
        at(h, sf.O, lam(sf.O, lambda o: at(o, v)),
           lam(sf.O, lambda o: at(o, y)), empty(sf.O)))))


def diagonal(v, d, e, rho):
    u, target = inner(d), result(inner(d))
    collapse = lam(target, lambda t: gen(lambda y: lam(handler(d, y), lambda h:
        at(t, y, lam(u, lambda t0: at(t0, y, h))))))
    expand = lam(u, lambda s: gen(lambda b: lam(arr(u, b), lambda k:
        at(s, b, gen(lambda z: two(method(d, z), G(z), lambda m, t:
            call(k, put(d, z, m, t))))))))
    p.closed(collapse, arr(target, u))
    p.closed(expand, arr(u, target))
    raw = free(u)
    check("diagonal split", u, call(collapse, call(expand, raw)), raw)
    x = atom()
    t = pack(v, x, free(arr(x, v)))
    out = call(constructor(v, d, e, rho), t)
    check("diagonal output", target, call(expand, call(collapse, out)), out, False)
    b = atom()
    k = free(arr(u, b))
    q = lam(u, lambda inside: at(call(expand, inside), b, k))
    check("diagonal callback", arr(u, b), q, k, False)


def exercise():
    u = inner(I)
    v = result(u)
    v0 = call(inject(u), trivial(I))
    p.closed(v0, v)
    direct(v, u, atom())
    step(v, I, const(v, a.unit), const(I, v0))
    rho = free(all_t(lambda y: arr(p.step(v, y), v, y)))
    step(v, v, identity(v), identity(v), rho)
    squares(v, u)
    diagonal(v, I, const(v, a.unit), closed_rho(v))
    unpadded(v, I, const(v, a.unit), closed_rho(v))
    unpadded(v, v, identity(v), rho, identity(v))


if __name__ == "__main__":
    exercise()
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
