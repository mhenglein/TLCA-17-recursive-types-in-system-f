"""A different section, with three genuine layers under two answer binders."""
import activations as a
import levels
import parents as b
import power as p
import whole as w
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, pack, sf, two)
from parents import result, promote
from paths import Gate, same, spine, ty
from whole import extract, inject, star


def diagonal(d):
    u = result(d)
    return lam(result(u), lambda t: gen(lambda y: lam(arr(d, y), lambda h:
        at(t, y, lam(u, lambda z: at(z, y, h))))))


def layers():
    _, e, d = levels.pair(4)
    first, second, third = (levels.layer(i) for i in (1, 2, 3))
    large = levels.target

    def encode(src, f):
        return w.translate(gen(lambda x: lam(arr(x, src),
            lambda j: call(f, pack(src, x, j)))))

    enc = (encode(first, identity(second)), encode(second, identity(third)), encode(third, e))
    dec = (w.translate(identity(second)), w.translate(identity(third)), w.translate(d))
    for src, target, add, read in zip((first, second, third), (second, third, large), enc, dec):
        p.closed(add, star(all_t(lambda z: arr(arr(z, src), target))))
        p.closed(read, star(arr(target, G(src))))
    return enc, dec, first[2][1][1], levels.action(("T", large[1]))[1]


def programs():
    enc, dec, src, dst = layers()
    base, lower, upper = (star(levels.layer(i)) for i in (1, 2, 3))
    last = star(levels.target)
    u, out = result(base), result(last)
    v, carrier = result(u), result(out)
    u0 = call(inject(base), w.translate(pack(I, sf.O, lam(sf.O, lambda o: at(o, I)))))
    put0 = lam(u, lambda z: at(enc[0], u, p.some(result(u), call(
        promote(base, u, inject(base)), z)), p.nil(u), extract(base)))
    get0 = lam(lower, lambda d: w.decode(dec[0], u, d, w.handler(base,
        lambda x, n, m, j: at(n, u, promote(x, base, j), u0))))
    put = lam(v, lambda z: at(enc[1], v, p.some(result(v), call(
        promote(u, v, inject(u)), z)), p.nil(v), compose(v, put0, extract(u))))
    get = lam(upper, lambda d: w.decode(dec[1], v, d, w.handler(lower,
        lambda x, n, m, j: at(n, v, promote(x, u, compose(x, get0, j)), call(inject(u), u0)))))
    p.closed(put, arr(v, upper))
    p.closed(get, arr(upper, v))
    value, child = free(v), free(u)
    check("inner return", u, call(get0, call(put0, child)), child)
    check("whole return", v, call(get, call(put, value)), value)

    def run(y, g, t):
        seed = at(g, sf.O, lam(sf.O, lambda o: at(o, v)), lam(sf.O, lambda o: at(o, y)),
                  pack(sf.O, sf.O, identity(sf.O)))
        h = w.handler(upper, lambda x, n, m, j: at(m, y,
            p.lift_step(x, y, g, compose(x, get, j)), seed))
        return at(call(diagonal(last), t), y, lam(last, lambda d: w.decode(dec[2], y, d, h)))

    r = gen(lambda y: two(p.step(v, y), carrier, lambda g, t: run(y, g, t)))
    p.closed(r, all_t(lambda y: arr(p.step(v, y), carrier, y)))
    rho = free(all_t(lambda y: arr(p.step(v, y), v, y)))

    def field(y, k, bare):
        source = out if bare else last
        sent = k if bare else compose(last, k, inject(last))
        private = arr(arr(source, y), star(I))
        handler = lambda t: all_t(lambda z: arr(w.opt(z), p.witness(z), arr(z, star(I)), t))
        value = gen(lambda t: const(w.opt(t), const(p.witness(t),
            lam(handler(t), lambda h: at(h, private, p.nothing(result(private)),
                p.nil(private), lam(private, lambda f: call(f, sent)))))))
        return call(inject(v), call(inject(u), call(inject(base), value)))

    def build(d, into, back, q, bare=False):
        method = gen(lambda y: lam(p.step(d, y), lambda h: const(y,
            at(h, v, into, at(rho, y, p.lift_step(v, y, h, into)), q))))

        def node(y, k):
            n = p.some(result(d), call(promote(v, d, into), field(y, k, bare)))
            return at(enc[2], d, n, method, compose(d, put, back))

        return gen(lambda y: lam(arr(out, y), lambda k:
            call(k, call(inject(last), node(y, k)))))

    return base, last, u, v, carrier, src, dst, build, r, rho


def compare(last, v, carrier, build, r, rho):
    out = result(last)
    up = promote(last, out, inject(last))
    down = diagonal(last)
    p.closed(up, arr(out, carrier))
    p.closed(down, arr(carrier, out))
    y, x = atom(), atom()
    g, payload, j, s = free(p.step(v, y)), free(G(v)), free(arr(x, v)), free(H(v, y))
    h, t = free(out), free(carrier)
    check("diagonal retraction", out, call(down, call(up, h)), h)
    check("diagonal proper", carrier, call(up, call(down, t)), t, False)
    check("recursor on free input", y, at(r, y, g, call(up, call(down, t))), at(r, y, g, t))
    for name, arg in (("free", payload), ("packet", pack(v, x, j))):
        for bare in (False, True):
            label = name + (" unrestricted" if bare else " restricted")
            value = build(v, identity(v), identity(v), arg, bare)
            ensure(same(ty(value), carrier), "output type")
            check(label + " default", carrier, call(inject(out), call(extract(out), value)),
                  value, False)
            check(label + " diagonal", carrier, call(up, call(down, value)), value, not bare)
            check(label + " step", y, at(r, y, g, value),
                  at(g, v, identity(v), at(rho, y, g), arg))
            check(label + " packet", y, at(b.observer(v, r, value), y, s), at(arg, y, s))


def trace(base, u, v, carrier, dst, build, r, bare):
    site = result(("T", dst))[1]
    x, y = atom(), atom()
    j, s = free(arr(x, v)), free(H(v, y))
    tr = b.Returns()
    tr.fresh.update((x, y))
    code = build(v, identity(v), identity(v), pack(v, x, j), bare)
    who, args = tr.head(at(b.observer(v, r, tr.seal(Gate(carrier, {}, 1), code)), y, s))
    ensure(who == s and tr.plain(tr.raw(args[0][1])) == x, "exact hidden operand")
    tr.compare(tr.raw(args[1][1]), j)
    calls = [(q, ch) for q, ch in tr.histories if any(tr.tags[t][1] == site for t in ch)]
    (outer, (one,)), (child, (two0,)), (inner, (three,)) = calls
    ensure(len({outer, child, inner}) == len({one, two0, three}) == 3, "three fresh transfers")
    first, second, third = (tr.locations[t].env[dst][2] for t in (one, two0, three))
    ((z, (actual,)),) = [(q, ch) for q, ch in tr.histories
                         if any(tr.tags[t][1] == dst for t in ch)]
    ensure(same(tr.plain(first), v) and same(tr.plain(second), u) and third == actual,
           "whole, child, variable")
    for token, parameter, output in ((one, u, outer), (two0, base, child), (three, z, inner)):
        ((gate,),) = [path for typ, path in tr.carries if same(typ, arr(parameter, output))]
        ensure(gate.ty == arr(("T", dst), ("T", site)) and gate.env[site][2] == token,
               "one callback gate at the indicated activation")

    previous = [[], [], []]
    for name, branch, used in tr.saved:
        (method,) = [m for m in used if tr.tags[m[0]][1] == dst and m[0] != first
                     and same(tr.plain(m[0]), v)]
        ensure(method[2].ty[0] == "arr" and method[2].ty[2] == ("T", dst), "method output")
        previous[0].append(method)
        for position, (choice, token, param) in enumerate(((first, one, u), (second, two0, base)), 1):
            if name == outer or (position == 2 and name == child):
                continue
            (m,) = [m for m in used if m[0] == choice]
            ensure(m[2].ty == ("T", dst) and m[2].env[site][2] == token, "input terminal")
            cut = branch[2*position-1][0]
            (origin,) = cut.route
            ensure(m[2].lineage[2*position-1] == origin and same(tr.plain(ty(cut.var)), param),
                   "earlier input carried on this branch")
            previous[position].append(m)
    counts = tuple(len(col) for col in previous)
    ensure(counts == (23, 22, 21) and all(all(m is col[0] for m in col) for col in previous),
           "three actual matches on the appropriate branches")
    print("PASS", "bare" if bare else "restricted", "matches", counts,
          tr.counts["projections"], "earlier projections")


if __name__ == "__main__":
    base, last, u, v, carrier, src, dst, build, r, rho = programs()
    import sys
    if len(sys.argv) == 1:
        compare(last, v, carrier, build, r, rho)
    else:
        ensure(sys.argv[1:] in (["restricted"], ["bare"]), "test variant")
        trace(base, u, v, carrier, dst, build, r, sys.argv[1] == "bare")
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
