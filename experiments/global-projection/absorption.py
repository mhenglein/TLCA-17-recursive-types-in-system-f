"""Open and rank checks of the existential test. Python 3.11+, no packages."""
from cps import Z, changed
from dependence import choices, small
from relative import ranks
from specialization import I, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, lam, readers)

X, P, A = (("T", s) for s in ("X", "P", "A"))
e, d, p, h, b = (("v", s) for s in ("e", "d", "p", "h", "b"))


def package(w):
    return all_t(lambda a: arr(all_t(lambda c: arr(w(c), a)), a))


def shape(x, p):
    return all_t(lambda a: arr(p, all_t(lambda u:
        arr(all_t(lambda v: arr(arr(v, u), x)),
            arr(all_t(lambda v: arr(arr(v, u), x)), u), a)), a))


def pairs(w):
    return ranks(lambda x: w(x, P)), ranks(lambda p: w(X, p))


def tests():
    ensure(pairs(shape) == ((1, 2), (0, 0)), "control ranks")
    ensure({s for s, parents, _ in choices(shape(X, P)) if parents} ==
           {-1, 1}, "control endpoints")
    count, eligible = 0, 0
    for n in range(3, 9):
        for t in small(n, (X, P)):
            if not {"X", "P"} <= f.free(t):
                continue

            def w(x, p):
                return f.sub(f.sub(t, "X", x), "P", p)

            (a, c), (l, r) = pairs(w)
            left = ranks(lambda p: package(lambda x: w(x, p)))
            right = ranks(lambda x: w(x, I))
            ensure(left == (max(1, a, l), max(1 + a, c, r)), "rank law")
            ensure(right == (a, c), "closed graft")
            ok = left[0] <= a and left[1] <= c
            ensure(ok == (a >= 1 and c == a + 1 and l <= a and r <= c), "test")
            count += 1
            eligible += ok
    print("both arguments", count, "passing rank", eligible)


def scheme():
    # Test types and the exact residual equation. No rewrite for the conjectural pair.
    def F(t):
        return package(lambda c: shape(c, t))

    T = package(F)
    k = lambda a: all_t(lambda c: arr(F(c), a))
    l = lambda t, a: all_t(lambda c: arr(shape(c, t), a))
    env = {"e": all_t(lambda c: arr(F(c), shape(c, I))),
           "d": all_t(lambda t: all_t(lambda c: arr(shape(c, t), F(c)))),
           "p": Z(T), "h": arr(T, A)}
    embed = lam(T, lambda z: gen(lambda a: lam(l(I, a), lambda m:
        at(z, a, gen(lambda c: lam(F(c), lambda u: at(m, c, at(e, c, u))))))))
    project = gen(lambda t: lam(F(t), lambda v: gen(lambda a: lam(k(a), lambda m:
        at(v, a, gen(lambda c: lam(shape(c, t), lambda w:
            at(m, c, at(at(d, t), c, w)))))))))
    enc = gen(lambda a: lam(k(a), lambda m: at(p, a, lam(T, lambda z:
        at(m, I, call(embed, z))))))

    def observe(t):
        return at(t, A, gen(lambda u: lam(F(u), lambda v:
            call(h, at(project, u, v)))))

    target = at(p, A, lam(T, lambda z: call(h, gen(lambda a: lam(k(a), lambda m:
        at(z, a, gen(lambda c: lam(F(c), lambda v:
            at(m, c, at(at(d, I), c, at(e, c, v)))))))))))
    ensure(alpha(f.infer(enc, set(), {n: env[n] for n in ("p", "e")})) ==
           alpha(T), "template")
    compare("unreduced pair in context", observe(enc), target, A, env, {"A"})
    changed("pair hypothesis required", observe(enc), at(p, A, h), A, env, {"A"})


def extra():
    # R(Z,C,P) has a rigid result in every example.
    y, k = ("v", "y"), ("v", "k")
    for i in range(3):
        def R(z, c, p):
            return arr(arr(z, c), p, (z, c, p)[i])

        def W(c, p):
            return package(lambda z: R(z, c, p))

        env = {"b": O, "y": W(X, P), "k": all_t(lambda c: arr(W(c, X), A))}
        result = at(k, X, at(b, W(X, X)))
        extra_arg = gen(lambda z: const(R(z, X, P), const(I, result)))
        term = call(at(y, arr(I, A), extra_arg), unit)
        direct = at(y, A, gen(lambda z: const(R(z, X, P), result)))
        changed("compound instance " + str(i), term, direct, A, env, {"A", "X", "P"})


if __name__ == "__main__":
    tests()
    scheme()
    extra()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
