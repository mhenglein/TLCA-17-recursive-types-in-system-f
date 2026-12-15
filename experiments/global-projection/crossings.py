"""Open probes for one term's crossings. Python 3.11+, no packages."""
from cps import Z, changed
from dependence import F
from relative import ranks
from spines import (O, all_t, alpha, arr, at, call, compare, ensure, f, gen,
                    identity, lam)


X, Y, A = (("T", i) for i in ("X", "Y", "A"))
p, h, b = (("v", i) for i in ("p", "f", "b"))


def check(name, s, j, e, g, ok=True):
    env = {"p": Z(s), "f": arr(s, A), "b": O}
    ensure(alpha(f.infer(e, set(), env)) == alpha(Z(j)), name + " encoding")
    compare_fn = compare if ok else changed
    compare_fn(name, at(e, A, g), at(p, A, h), A, env, {"A"})


def K(c, q):
    return all_t(lambda y: arr(arr(c, y), q, y))


def projecting(c, q):
    return gen(lambda y: lam(arr(c, y), lambda l: lam(q, lambda v: at(v, y, l))))


def detour():
    s = all_t(lambda a: arr(Z(a), a))
    j = all_t(lambda a: all_t(lambda q: arr(q, K(a, q), a)))
    e = gen(lambda a: lam(arr(j, a), lambda g: at(p, a, lam(s, lambda z:
        call(g, gen(lambda t: gen(lambda q: lam(q, lambda v:
            lam(K(t, q), lambda k: at(z, t, gen(lambda y: lam(arr(t, y),
                lambda l: at(k, y, l, v)))))))))))))
    d = lam(j, lambda j0: call(h, gen(lambda t: lam(Z(t), lambda u:
        at(at(j0, t), Z(t), u, projecting(t, Z(t)))))))
    check("atom and separate observer", s, j, e, d)


def pending():
    s = all_t(lambda a: arr(Z(a), a))

    def W(t, c):
        return all_t(lambda q: arr(arr(arr(t, c), q), K(c, q), t))

    def R(t):
        return all_t(lambda c: arr(W(t, c), t))

    j = all_t(lambda t: arr(R(t), t))

    def offer(t, z):
        return gen(lambda q: lam(arr(arr(t, t), q), lambda m: lam(K(t, q), lambda k:
            at(z, t, gen(lambda y: lam(arr(t, y), lambda l:
                at(k, y, l, call(m, identity(t)))))))))

    e = gen(lambda a: lam(arr(j, a), lambda g: at(p, a, lam(s, lambda z:
        call(g, gen(lambda t: lam(R(t), lambda r: at(r, t, offer(t, z)))))))))

    def apply(t, c, u, y, l, m):
        return at(u, y, lam(t, lambda v: call(l, call(m, v))))

    def fill(t, c, w, u, mode):
        if mode == "store":
            k = gen(lambda y: lam(arr(c, y), lambda l: lam(arr(t, c), lambda m:
                apply(t, c, u, y, l, m))))
            return at(w, arr(t, c), identity(arr(t, c)), k)
        m = lam(arr(t, c), lambda m: gen(lambda y: lam(arr(c, y), lambda l:
            apply(t, c, u, y, l, m))))
        if mode == "drop":
            m = lam(arr(t, c), lambda _: at(b, Z(c)))
        return at(w, Z(c), m, projecting(c, Z(c)))

    for mode in ("original", "drop", "store"):
        d = lam(j, lambda j0: call(h, gen(lambda t: lam(Z(t), lambda u: at(j0, t,
            gen(lambda c: lam(W(t, c), lambda w: fill(t, c, w, u, mode))))))))
        check("pending " + mode, s, j, e, d, mode != "drop")


def mixed(n):
    def G(t):
        return F(n, t)

    def U(t, v):
        return arr(G(t), G(v))

    s = all_t(lambda t: all_t(lambda v: arr(U(t, v), v)))
    j = all_t(lambda t: all_t(lambda v: all_t(lambda q:
        arr(Z(arr(G(t), q)), arr(q, G(v)), v))))

    def offer(t, v, q, z):
        return lam(Z(arr(G(t), q)), lambda m: lam(arr(q, G(v)), lambda k:
            call(at(at(z, t), v), at(m, U(t, v), lam(arr(G(t), q), lambda op:
                lam(G(t), lambda d: call(k, call(op, d))))))))

    e = gen(lambda a: lam(arr(j, a), lambda g: at(p, a, lam(s, lambda z:
        call(g, gen(lambda t: gen(lambda v: gen(lambda q: offer(t, v, q, z)))))))))

    def fill(t, v, j0, w, mode):
        q = G(t) if mode == "left" else G(v)
        first = identity(G(t)) if mode == "left" else w
        last = w if mode == "left" else identity(G(v))
        keep = gen(lambda a: lam(arr(arr(G(t), q), a), lambda op: call(op, first)))
        return at(at(at(j0, t), v), q, keep, last)

    for mode in ("left", "right"):
        d = lam(j, lambda j0: call(h, gen(lambda t: gen(lambda v:
            lam(U(t, v), lambda w: fill(t, v, j0, w, mode))))))
        check("mixed " + str(n) + " " + mode, s, j, e, d)
    ensure(ranks(lambda t: U(t, Y))[1] == n, "left rank")
    ensure(ranks(lambda v: U(X, v))[0] == n, "right rank")
    ensure(ranks(lambda v: Z(arr(G(X), G(v))))[0] == n, "first observer")
    ensure(ranks(lambda t: arr(G(t), G(Y)))[1] == n, "second observer")


if __name__ == "__main__":
    detour()
    pending()
    for height in range(2, 7):
        mixed(height)
    print("checks", f.checks, "cached contractions", f.steps)
