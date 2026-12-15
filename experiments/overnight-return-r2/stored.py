"""A common section using a spare field, and the map branch of (34)."""
import activations as a
import levels
import parents as b
import power as p
import whole as w
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, pack, sf, two)
from paths import same, ty
from whole import extract, inject, star


def stored():
    (lower, dl, upper, du), _, _ = w.pair()
    small, u, mid, top = map(star, (I, G(I), G(G(I)), levels.target))
    v, carrier = b.result(u), b.result(top)
    v0 = call(inject(u), w.translate(pack(I, sf.O, lam(sf.O, lambda o: at(o, I)))))
    _, r, rho, put, get = w.programs(u, mid, top, lower, dl, upper, du, v0, False)
    phi = free(arr(I, G(v)))
    q = lam(I, lambda x: gen(lambda z: const(w.opt(z), const(p.witness(z), at(x, z)))))
    delta = lam(small, lambda z: gen(lambda y: at(z, y, p.nothing(b.result(y)), p.nil(y))))
    p.closed(q, arr(I, small))
    p.closed(delta, arr(small, I))
    payload, s, m = free(I), free(small), free(p.witness(v))
    check("smaller code", I, call(delta, call(q, payload)), payload)
    check("no inverse on open code", small, call(q, call(delta, s)), s, False)

    def method(arg):
        return gen(lambda y: lam(p.step(v, y), lambda h: const(y,
            at(h, v, identity(v), at(rho, y, h), call(phi, arg)))))

    def extra(y, k):
        index = arr(arr(top, y), small)
        unit = pack(index, sf.O, lam(sf.O, lambda o: at(o, index)))
        return gen(lambda z: two(p.step(small, z), z, lambda g, x:
            at(g, index, lam(index, lambda f: call(f, k)), const(index, x), unit)))

    def body(t, y, k, method_arg, reset=False):
        j = call(q, a.unit) if reset else t
        n = p.some(b.result(small), call(inject(small), j))
        node = gen(lambda z: const(w.opt(z), const(p.witness(z),
            lam(all_t(lambda l: arr(w.opt(l), p.witness(l), arr(l, small), z)), lambda h:
                at(h, small, n, extra(y, k), identity(small))))))
        branch = p.some(b.result(v), call(inject(v), call(inject(u), node)))
        return at(upper, v, branch, method_arg, put)

    def unwrap(t):
        f = w.handler(mid, lambda x, n, m, j: at(n, v, compose(b.result(x), extract(v),
            b.promote(x, v, compose(x, get, j))), v0))
        return call(extract(u), w.decode(du, v, t, f))

    def read(t):
        f = w.handler(small, lambda x, n, m, j:
            at(n, b.result(small), b.promote(x, small, j),
               call(inject(small), call(q, a.unit))))
        return call(extract(small), w.decode(identity(u), b.result(small), unwrap(t), f))

    def read_extra(t):
        f = w.handler(small, lambda x, n, m, j: gen(lambda y: lam(p.step(small, y),
            lambda h: at(m, y, p.lift_step(x, y, h, j)))))
        return w.decode(identity(u), p.witness(small), unwrap(t), f)

    y = atom()
    k, g = free(arr(top, y)), free(p.step(v, y))
    down = lam(carrier, lambda t: read(call(extract(top), t)))
    up = lam(small, lambda z: gen(lambda o: lam(arr(top, o), lambda h:
        call(h, body(z, o, h, method(call(delta, z)))))))
    ensure(same(ty(up), arr(small, carrier)), "smaller section")
    p.closed(down, arr(carrier, small))
    raw = body(s, y, k, m)
    check("arbitrary outer method", small, read(raw), s)
    check("retained callback", p.witness(small), read_extra(raw), extra(y, k))
    check("new section", small, call(down, call(up, s)), s)
    for erased in (False, True):
        tag = "erased code" if erased else "stored code"
        value = gen(lambda o: lam(arr(top, o), lambda h: call(h,
            body(call(q, payload), o, h, method(payload), erased))))
        check(tag + " standard", carrier, call(inject(top), call(extract(top), value)), value, False)
        check(tag + " new projection", carrier, call(up, call(down, value)), value, not erased)
        check(tag + " step", y, at(r, y, g, value),
              at(g, v, identity(v), at(rho, y, g), call(phi, payload)))


def branches():
    # Hidden Z and X. A term slot intervenes. The first map takes both Z and X.
    b0 = I
    def component(y):
        return all_t(lambda z: arr(arr(z, b0), all_t(lambda x:
            arr(arr(z, x, sf.O), arr(x, x, b0), y))))

    total = all_t(lambda y: arr(component(y), y, y))
    g0 = pack(b0, sf.O, lam(sf.O, lambda o: at(o, b0)))
    embed = lam(G(b0), lambda term: gen(lambda y: lam(component(y), lambda z: const(y,
        at(term, y, gen(lambda x: lam(arr(x, b0), lambda f: at(at(z, sf.O,
            const(sf.O, a.unit)), x, lam(sf.O, lambda o: const(x, o)),
            lam(x, lambda x0: const(x, call(f, x0)))))))))))
    def decoder(repeat):
        def handler(h):
            def use(x, f):
                return at(h, x, lam(x, lambda r: call(f, r, r) if repeat else a.unit))

            return gen(lambda z: const(arr(z, b0), gen(lambda x: const(arr(z, x, sf.O),
                lam(arr(x, x, b0), lambda f: use(x, f))))))

        return lam(total, lambda term: gen(lambda y: lam(H(b0, y),
            lambda h: at(term, y, handler(h), at(g0, y, h)))))

    p.closed(embed, arr(G(b0), total))
    term = free(G(b0))
    for repeat in (True, False):
        op = decoder(repeat)
        p.closed(op, arr(total, G(b0)))
        check("repeated input" if repeat else "reset", G(b0),
              call(op, call(embed, term)), term, repeat)


if __name__ == "__main__":
    branches()
    stored()
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
