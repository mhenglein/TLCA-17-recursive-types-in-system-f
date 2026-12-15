"""Exact sizes, open identities, and a missing first map in the method test."""
import activations as a
import power as p
from activations import (G, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, pack, sf, two)
from parents import result
from paths import same, ty
from whole import inject


def nodes(t):
    return 1 if t[0] == "T" else 1 + nodes(t[2]) + (nodes(t[1]) if t[0] == "arr" else 0)


def empty(t):
    return pack(t, sf.O, lam(sf.O, lambda o: at(o, t)))


def carrier():
    v, point = I, a.unit
    for _ in range(3):
        point, v = call(inject(v), point), result(v)
    p.closed(point, v)
    return v, point


def bounds(v, point):
    method = p.witness(v)
    rho = free(all_t(lambda y: arr(p.step(v, y), v, y)))
    data = free(G(v))
    new_method = lam(G(v), lambda t: gen(lambda y: lam(p.step(v, y), lambda h:
        const(y, at(h, v, identity(v), at(rho, y, h), t)))))
    extract = lam(method, lambda m: at(m, G(v), gen(lambda z: two(arr(z, v), arr(z, G(v)),
        lambda f, r: lam(G(z), lambda b: mapped(z, v, f, b)))), empty(v)))
    p.closed(extract, arr(method, G(v)))
    ensure(same(ty(new_method), arr(G(v), method)), "method coding type")
    original = call(new_method, data)
    check("packet split", G(v), call(extract, original), data)
    check("packet output", method, call(new_method, call(extract, original)), original)

    def htype(y):
        return all_t(lambda z: arr(arr(z, v), G(z), y))

    hidden = all_t(lambda y: arr(htype(y), y))
    project = lam(method, lambda t: gen(lambda y: lam(htype(y), lambda h:
        at(t, y, gen(lambda z: two(arr(z, v), arr(z, y), lambda f, _:
            at(h, z, f))), at(h, sf.O, lam(sf.O, lambda o: at(o, v)), empty(sf.O))))))
    include = lam(hidden, lambda term: gen(lambda y: lam(p.step(v, y), lambda h:
        const(y, at(term, y, gen(lambda z: lam(arr(z, v), lambda f:
            at(h, z, f, compose(z, at(rho, y, h), f)))))))))
    p.closed(project, arr(method, hidden))
    ensure(same(ty(include), arr(hidden, method)), "hidden encoding type")
    term = free(hidden)
    check("hidden split", hidden, call(project, call(include, term)), term)
    check("hidden output", method, call(include, call(project, original)), original)
    free_m = free(method)
    check("unrestricted method", method, call(include, call(project, free_m)), free_m, False)
    check("erasing recursion", method,
          call(new_method, call(extract, free_m)), free_m, False)

    sizes = tuple(nodes(s) for s in (v, G(v), hidden, method))
    ensure(sizes == (19, 27, 37, 43), "exact sizes")
    print("PASS sizes", sizes)
    # The application that reads the free function in fact 4 cannot be
    # omitted for weaker source types.
    include_unit = lam(I, lambda f: gen(lambda y: lam(a.H(v, y), lambda h:
        at(f, y, at(h, sf.O, lam(sf.O, lambda o: at(o, v)))))))
    read_unit = lam(G(v), lambda t: gen(lambda y: lam(y, lambda x: at(t, y,
        gen(lambda z: const(arr(z, v), x))))))
    p.closed(include_unit, arr(I, G(v)))
    p.closed(read_unit, arr(G(v), I))
    i = free(I)
    check("smaller source through G", I, call(read_unit, call(include_unit, i)), i)
    # A constant agrees with the constant test but has no such rigidity.
    z = atom()
    f = free(arr(z, v))
    bad = gen(lambda x: const(arr(x, v), const(x, point)))
    check("constant specialization", arr(v, v), at(bad, v, const(v, point)), const(v, point))
    check("constant generic", arr(z, v), at(bad, z, f), f, False)


def weaker(v, point):
    def htype(y):
        return all_t(lambda z: arr(G(z), y))

    small = all_t(lambda y: arr(htype(y), y))
    method = p.witness(v)

    def seed(y, h):
        return at(h, sf.O, lam(sf.O, lambda o: at(o, v)), lam(sf.O, lambda o: at(o, y)),
                  empty(sf.O))

    down = lam(method, lambda t: gen(lambda y: lam(htype(y), lambda h: at(t, y,
        gen(lambda z: const(arr(z, v), const(arr(z, y), at(h, z)))),
        at(h, sf.O, empty(sf.O))))))
    up = lam(small, lambda t: gen(lambda y: lam(p.step(v, y), lambda h: const(y,
        at(t, y, gen(lambda z: at(h, z, const(z, point), const(z, seed(y, h)))))))))
    p.closed(down, arr(method, small))
    p.closed(up, arr(small, method))
    ensure(nodes(small) == 15 < nodes(v), "smaller than V")
    s = free(small)
    data = free(G(v))
    check("discarded map section", small, call(down, call(up, s)), s)
    for tag, j, works in (("constant", const(v, point), True), ("identity", identity(v), False)):
        term = gen(lambda y: lam(p.step(v, y), lambda h: const(y,
            at(h, v, j, const(v, seed(y, h)), data))))
        check(tag + " map", method, call(up, call(down, term)), term, works)


if __name__ == "__main__":
    v, point = carrier()
    bounds(v, point)
    weaker(v, point)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
