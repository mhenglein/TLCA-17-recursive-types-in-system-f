"""Open checks for the mixed record replay, Python 3.11+, no packages."""
from cps import Z, changed
from dependence import F
from spines import (O, all_t, arr, at, call, compare, const, f, gen,
                    identity, lam)
from unfolding import transport

X, Y, P = (("T", s) for s in ("X", "Y", "P"))
x, b = (("v", s) for s in ("x", "b"))
types = {"X", "Y"}


def inner(n):
    """Both private choices become one pending G(X) argument."""
    a, c = F(n, X), F(n, Y)
    typ = arr(a, c)
    env = {"b": O, "x": typ}

    def recover(p, m, k):
        return at(m, typ, lam(arr(a, p), lambda g:
            lam(a, lambda y: call(k, call(g, y)))))

    def pure(p, g):
        return gen(lambda z: lam(arr(arr(a, p), z), lambda l: call(l, g)))

    for side, w, op, h in (("left", a, identity(a), x), ("right", c, x, identity(c))):
        label = side + str(n)
        compare(label + " start", recover(w, pure(w, op), h), x, typ, env, types)
        p = Z(a)
        # The sole record stores the binder y of the inner function.
        k = lam(a, lambda y: gen(lambda z: lam(arr(a, z), lambda g: call(g, y))))
        v = lam(p, lambda t: at(t, w, op))
        term = recover(p, pure(p, k), lam(p, lambda r: call(h, call(v, r))))
        compare(label + " replay", term, x, typ, env, types)
        changed(label + " forget", recover(p, pure(p, const(a, at(b, p))),
                                            lam(p, lambda r: call(h, call(v, r)))),
                x, typ, env, types)


def usage(p):
    return all_t(lambda a: arr(arr(p, a), p, a))


def move(p, q, d, e, arg):
    return transport("P", usage(P), p, q, d, e, arg)


def layer(p):
    # A node with one mixed field and a separate nullary constructor.
    return all_t(lambda a: arr(arr(usage(p), a), a, a))


def node(p, h):
    return gen(lambda a: lam(arr(usage(p), a), lambda g: const(a, call(g, h))))


def end(p):
    return gen(lambda a: const(arr(usage(p), a), identity(a)))


def replay(n, w, use_p=False, drop=False):
    levels = [O]
    for _ in range(n + 1):
        levels.append(layer(levels[-1]))
    d = [const(levels[1], b)]
    e = [const(O, at(b, levels[1]))]

    def push(i, up):
        t, z = (i - 1, i) if up else (i, i - 1)
        if up and drop:
            return const(levels[t + 1], at(b, levels[z + 1]))
        fw, rv = (e, d) if up else (d, e)
        src, dst = levels[t], levels[z]
        return lam(levels[t + 1], lambda r: at(r, levels[z + 1],
            lam(usage(src), lambda h:
                node(dst, move(src, dst, fw[i-1], rv[i-1], h))), end(dst)))

    for i in range(1, n + 1):
        d.append(push(i, False))
        e.append(push(i, True))
    p = levels[n]
    ks = lam(usage(p), lambda g: call(d[n], node(p, g)))
    kt = call(d[n], end(p))

    def down(i, arg):
        for j in reversed(range(i, n)):
            arg = call(d[j], arg)
        return arg

    def up(i, arg):
        for j in range(i, n):
            arg = move(levels[j], levels[j+1], e[j], d[j], arg)
        return arg

    def evaluate(i):
        if not i:
            return const(O, at(b, w))
        v = lam(p, lambda z: call(evaluate(i-1), down(i-1, z)))

        def branch(g):
            h = up(i-1, g)
            if use_p:
                # Independent stress of (2), instantiating the transported
                # universal with P itself, which must stay at the full level.
                return call(v, at(h, p, identity(p), kt))
            return at(h, w, v, kt)

        return lam(levels[i], lambda r: at(r, w,
            lam(usage(levels[i-1]), branch), x))

    arg = gen(lambda a: lam(arr(p, a), lambda m: lam(p, lambda t: call(m, t))))
    return call(evaluate(n), call(ks, arg))


def mixed():
    w = Z(X)
    env = {"b": O, "x": w}
    # Field g |-> g[W] id x and observer id. After transport and beta,
    # the field becomes g |-> u (g[W] v (u x)).
    arg = gen(lambda a: lam(arr(w, a), lambda m: lam(w, lambda t: call(m, t))))
    producer = lam(usage(w), lambda g: at(g, w, identity(w), x))
    compare("before transport", call(identity(w), call(producer, arg)), x, w, env, types)
    for mode in (False, True):
        label = "at P" if mode else "at W"
        for i in range(1, 4):
            check = changed if i == 1 else compare
            check(label + " level " + str(i), replay(i, w, mode), x, w, env, types)
        changed(label + " discard on ascent", replay(3, w, mode, True), x, w, env, types)


def captured(n):
    """A high private binder captured inside a return to W."""
    g = F(n, X)
    d = arr(g, g)
    c = arr(d, X)
    w = arr(c, c)
    env = {"x": arr(X, X), "b": O}

    def first(r, t):
        return all_t(lambda a: arr(arr(r, a), arr(r, t), a))

    inject = lam(c, lambda s: const(c, s))
    a1 = gen(lambda a: lam(arr(w, a), lambda k: lam(arr(w, X), lambda m:
        call(k, lam(c, lambda s: const(d, call(x, call(m, call(inject, s)))))))))
    a2 = lam(X, lambda y: lam(w, lambda z: call(z, const(d, y), identity(g))))
    label = "captured " + str(n)
    compare(label, lam(X, lambda y: at(a1, X, call(a2, y), call(a2, y))),
            x, arr(X, X), env, types)
    s = ("v", "s")
    compare(label + " project", call(call(inject, s), at(b, c)), s, c,
            env | {"s": c}, types)
    u, v = ("v", "u"), ("v", "v")
    moved = transport("P", first(P, X), w, P, u, v, a1)
    expected = gen(lambda a: lam(arr(P, a), lambda k: lam(arr(P, X), lambda m:
        call(k, call(u, lam(c, lambda r:
            const(d, call(x, call(m, call(u, call(inject, r)))))))))))
    compare(label + " transport", moved, expected, first(P, X),
            env | {"u": arr(w, P), "v": arr(P, w)}, types | {"P"})


if __name__ == "__main__":
    for height in range(2, 7):
        inner(height)
        captured(height)
    mixed()
    print("checks", f.checks, "cached contractions", f.steps)
