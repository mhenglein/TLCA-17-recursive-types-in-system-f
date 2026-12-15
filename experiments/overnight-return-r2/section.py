"""Check output preservation and the two returns separately, at unequal types."""
import activations as a
import levels
import power as p
import whole as w
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, pack, sf)
from parents import result, promote
from paths import same, ty


def new_programs():
    (lower, dl, upper, du), src, dst = w.pair()
    u, mid, top = w.star(G(I)), w.star(G(G(I))), w.star(levels.target)
    v, carrier = result(u), result(top)
    v0 = call(w.inject(u), w.translate(pack(I, sf.O, lam(sf.O, lambda o: at(o, I)))))
    old, r, rho, put, get = w.programs(u, mid, top, lower, dl, upper, du, v0, False)

    def tag(out, k):
        # Store the actual callback at a hidden type depending on out.
        private = arr(arr(top, out), w.star(I))
        j = lam(private, lambda f: call(f, k))
        return gen(lambda y: const(w.opt(y), const(p.witness(y),
            lam(all_t(lambda z: arr(w.opt(z), p.witness(z), arr(z, w.star(I)), y)), lambda h:
                at(h, private, p.nothing(result(private)), p.nil(private), j)))))

    def body(d, into, back, q, out, k):
        method = gen(lambda y: lam(p.step(d, y), lambda h: const(y,
            at(h, v, into, at(rho, y, p.lift_step(v, y, h, into)), q))))
        store = call(w.inject(v), call(w.inject(u), tag(out, k)))
        side = p.some(result(d), call(promote(v, d, into), store))
        return at(upper, d, side, method, compose(d, put, back))

    def build(d, into, back, q):
        return gen(lambda out: lam(arr(top, out), lambda k:
            call(k, body(d, into, back, q, out, k))))

    def read_side(node):
        f = w.handler(mid, lambda x, n, m, j:
            at(n, result(mid), promote(x, mid, j), call(w.inject(mid), call(put, v0))))
        val = w.decode(du, result(mid), node, f)
        return call(w.extract(u), call(get, call(w.extract(mid), val)))

    x, y, out = atom(), atom(), atom()
    k = free(arr(top, out))
    q, j = free(G(v)), free(arr(x, v))
    g, s = free(p.step(v, y)), free(H(v, y))
    standard = compose(carrier, w.inject(top), w.extract(top))
    t = free(top)
    check("section", top, call(w.extract(top), call(w.inject(top), t)), t)
    for name, value in (("free", q), ("packet", pack(v, x, j))):
        before = old(v, identity(v), identity(v), value)
        after = build(v, identity(v), identity(v), value)
        raw = body(v, identity(v), identity(v), value, out, k)
        ensure(same(ty(after), carrier), "new constructor output")
        check(name + " old projection", carrier, call(standard, before), before)
        check(name + " new projection", carrier, call(standard, after), after, False)
        check(name + " arbitrary callback", u, read_side(raw), tag(out, k))
        check(name + " callback dependence", u, read_side(raw), tag(out, free(arr(top, out))), False)
        check(name + " projected callback", u, read_side(call(w.extract(top), after)),
              tag(top, identity(top)))
        check(name + " same step", y, at(r, y, g, after), at(r, y, g, before))
        check(name + " projected step", y, at(r, y, g, call(standard, after)),
              at(g, v, identity(v), at(rho, y, g), value))
        check(name + " independent step", y, at(r, y, g, call(w.inject(top), raw)),
              at(g, v, identity(v), at(rho, y, g), value))
        check(name + " retained packet", y, at(w.b.observer(v, r, call(w.inject(top), raw)), y, s),
              at(value, y, s))

    w.replace_cases(u, v, carrier, build, r, rho, v0)
    w.markers(u, v, carrier, src, dst, build, r, rho)
    w.trace(u, v, carrier, dst, build, r)


def controls():
    v = result(I)
    u = free(I)
    first = lam(v, lambda t: gen(lambda y: lam(y, lambda x: at(t, y,
        lam(I, lambda f: at(f, y, x))))))
    other = lam(I, lambda z: gen(lambda y: lam(arr(I, y), lambda k:
        at(z, y, call(k, a.unit)))))
    for section in (w.inject(I), other):
        p.closed(section, arr(I, v))
        check("diagonal section", I, call(first, call(section, u)), u)
    check("different sections", v, call(other, u), call(w.inject(I), u), False)
    check("ordinary projection fails", I, call(w.extract(I), call(other, u)), u, False)


if __name__ == "__main__":
    controls()
    new_programs()
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
