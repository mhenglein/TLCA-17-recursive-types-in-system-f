"""Open checks of deferred private cases. Python 3.11+, no packages."""
from cps import Z, changed
from dependence import F
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)

X, x, b = ("T", "X"), ("v", "x"), ("v", "b")
I = all_t(lambda a: arr(a, a))
unit = gen(identity)


def pure(a, v):
    return gen(lambda r: lam(arr(a, r), lambda k: call(k, v)))


def consumer(a):
    return all_t(lambda t: arr(arr(t, a), t, a))


def reclassify():
    # B in y[B] becomes I -> X once the outer box has a caller.
    w = consumer(X)
    t = arr(I, X)
    l = gen(lambda z: lam(arr(z, X), lambda g: lam(z, lambda v: call(g, v))))
    env = {"b": O, "x": X}

    def check(name, p, h, k, ok=True):
        ensure(alpha(f.infer(h, {"X"}, env)) == alpha(arr(w, p)), name)
        ensure(alpha(f.infer(k, {"X"}, env)) == alpha(arr(p, X)), name)
        (compare if ok else changed)(name, call(k, call(h, l)), x, X, env, {"X"})

    h = lam(w, lambda y: gen(lambda a: lam(arr(a, X), lambda g:
        lam(a, lambda r: at(y, a, g, r)))))
    k = lam(w, lambda r: at(r, t, lam(t, lambda j: call(j, unit)), const(I, x)))
    check("private binder becomes a compound", w, h, k)

    # Outer record holds y. Inner nullary record opens to x at the actual use.
    def unfold(use):
        return lam(Z(w), lambda r: at(r, X, lam(w, lambda y:
            at(y, I, const(I, x if use else at(b, X)), unit))))

    store = lam(w, lambda y: pure(w, y))
    check("reclassified", Z(w), store, unfold(True))
    check("drop inner case", Z(w), store, unfold(False), False)


def local():
    # A single code site is called at A=B and A=I→B.
    def W(a):
        return all_t(lambda t: arr(arr(t, a), arr(t, a), t, a))

    def operation(a, k):
        def use(r):
            if k == "private":
                return call(r, unit)
            if k == "forget":
                return at(b, a)
            return at(r, a, identity(a))

        p = arr(I, a) if k == "private" else Z(a)
        return lam(W(a), lambda l: lam(a, lambda y:
            at(l, p, lam(p, lambda r: at(x, a, use(r))), lam(p, use),
               const(I, y) if k == "private" else pure(a, y))))

    def choose(a, fst):
        return gen(lambda t: lam(arr(t, a), lambda m: lam(arr(t, a),
            lambda n: lam(t, lambda z: call(m if fst else n, z)))))

    def decode(h):
        return gen(lambda a: lam(a, lambda y:
            at(h, a, choose(a, True), call(
                at(h, arr(I, a), choose(arr(I, a), False), const(I, y)), unit))))

    env = {"x": I, "b": O}
    field = all_t(lambda a: arr(W(a), a, a))
    for k in ("private", "record", "forget"):
        h = gen(lambda a: operation(a, k))
        ensure(alpha(f.infer(h, set(), env)) == alpha(field), k)
        check = changed if k == "forget" else compare
        check("two indices " + k, decode(h), x, I, env, set())

def record(p):
    return all_t(lambda r: arr(arr(arr(p, X), r), arr(X, r), r))


def left(p, m):
    return gen(lambda r: lam(arr(arr(p, X), r), lambda k: const(arr(X, r), call(k, m))))


def right(p, v):
    return gen(lambda r: const(arr(arr(p, X), r), lam(arr(X, r), lambda k: call(k, v))))


def caller(n, drop=False):
    # Captured C is gone from the declarations. Γ_1=(m:P→X), Γ_2=(y:X).
    levels = [O]
    for _ in range(n + 1):
        levels.append(record(levels[-1]))
    d = [const(levels[1], b)]
    e = [const(O, at(b, levels[1]))]

    def change(i, up):
        t, u = (i - 1, i) if up else (i, i - 1)
        if up and drop:
            return const(levels[t + 1], at(b, levels[u + 1]))
        a, c = levels[t], levels[u]
        reverse = d[i - 1] if up else e[i - 1]
        return lam(levels[t+1], lambda r: at(r, levels[u+1],
            lam(arr(a, X), lambda m:
                left(c, lam(c, lambda z: call(m, call(reverse, z))))),
            lam(X, lambda z: right(c, z))))

    for i in range(1, n + 1):
        d.append(change(i, False))
        e.append(change(i, True))
    p = levels[n]
    h = gen(lambda a: lam(arr(p, a), lambda k: lam(arr(p, X), lambda m:
        call(k, call(d[n], left(p, m))))))
    # After a first opening, the actual s = λ_.y and x (m (e(s))) remains.
    # Store y for the next use, raising m by precomposition with d.
    k = lam(X, lambda y: lam(p, lambda w: at(w, X,
        lam(arr(levels[n-1], X), lambda m:
            call(x, call(m, call(d[n-1], call(d[n], right(p, y)))))),
        identity(X))))
    return p, h, k


def expensive():
    typ = arr(X, X)
    env = {"x": typ, "b": O}

    def evaluate(name, w, h, k, ok=True):
        first = all_t(lambda a: arr(arr(w, a), arr(w, X), a))
        ensure(alpha(f.infer(h, {"X"}, env)) == alpha(first), name)
        ensure(alpha(f.infer(k, {"X"}, env)) == alpha(arr(X, w, X)), name)
        t = lam(X, lambda y: at(h, X, call(k, y), call(k, y)))
        (compare if ok else changed)(name, t, x, typ, env, {"X"})

    for height in range(2, 7):
        g = F(height, X)
        d = arr(g, g)
        c = arr(d, X)
        w = arr(c, c)
        h = gen(lambda a: lam(arr(w, a), lambda k: lam(arr(w, X), lambda m:
            call(k, lam(c, lambda s: const(d, call(x, call(m, const(c, s)))))))))
        k = lam(X, lambda y: lam(w, lambda z: call(z, const(d, y), identity(g))))
        evaluate("private " + str(height), w, h, k)

    for n in range(1, 4):
        evaluate("specialized " + str(n), *caller(n), ok=n > 1)
    evaluate("omit upward record", *caller(3, True), ok=False)


if __name__ == "__main__":
    reclassify()
    local()
    expensive()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
