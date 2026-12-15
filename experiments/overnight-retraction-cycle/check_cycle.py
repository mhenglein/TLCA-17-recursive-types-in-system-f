"""Bounded System F examples for #117. Run with python3.12 -B from the root."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "positive_encoding"))
import check as f
from check import all_t, alpha, arr, at, call, const, ensure, gen, identity, lam, nf

types, terms = set(), {}
checks = 0


def atom():
    key = next(f.ids)
    types.add(key)
    return ("T", key)


def term(ty):
    f.wf(ty, types)
    key = next(f.ids)
    terms[key] = ty
    return ("v", key)


def test(name, ty, left, right, same=True):
    global checks
    f.wf(ty, types)
    for expr in (left, right):
        for t in (expr, nf(expr)):
            ensure(alpha(f.infer(t, types, terms)) == alpha(ty), name + " typing")
    ensure((alpha(nf(left)) == alpha(nf(right))) == same, name + " conversion")
    print("PASS", name, "equal" if same else "distinct")
    checks += 1


def marked():
    X, T = atom(), all_t(lambda a: arr(arr(a, a), a, a))
    S = all_t(lambda d: arr(arr(X, d), arr(T, d), d))
    x, t = term(X), term(T)
    a = gen(lambda d: lam(arr(X, d), lambda l: const(arr(T, d), call(l, x))))
    b = lam(T, lambda y: gen(lambda d: const(arr(X, d), lam(arr(T, d), lambda r: call(r, y)))))
    j = [term(arr(X, T)) for _ in range(3)]
    p = [lam(S, lambda w: at(w, T, i, identity(T))) for i in j]
    for i, pi in enumerate(p):
        test(f"section {i}", T, call(pi, call(b, t)), t)
    # Transport forall Z.(T->Z)->(Z->T)->T->T across all four leaves.
    original = gen(lambda z: lam(arr(T, z), lambda m: lam(arr(z, T), lambda n:
        lam(T, lambda y: call(n, call(m, y))))))

    def mixed(i, k, l):
        move = gen(lambda z: lam(arr(S, z), lambda m: lam(arr(z, S), lambda n:
            lam(S, lambda v: call(b, at(original, z,
                lam(T, lambda y: call(m, call(b, y))),
                lam(z, lambda y: call(p[i], call(n, y))), call(p[k], v)))))))
        return call(p[l], at(move, S, identity(S), identity(S), a))

    for i, k, l in [(0, 1, 2), (2, 0, 1), (1, 1, 1)]:
        test(f"copy or permutation {i}{k}{l}", T, mixed(i, k, l), call(j[k], x))
    test("wrong occurrence", T, mixed(0, 1, 2), call(j[0], x), False)
    bad = const(T, a)
    test("missing section", T, call(p[2], call(bad, call(p[1], a))), call(j[1], x), False)
    test("impredicative identity and both eta", T,
         gen(lambda z: lam(arr(z, z), lambda h: lam(z, lambda y: at(t, z, h, y)))), t)


def crossings():
    X, U, Y = atom(), atom(), atom()
    T = all_t(lambda z: arr(z, z))
    x, j, jp = term(X), term(arr(X, T)), term(arr(U, T))
    a, b, c = term(arr(X, U)), term(arr(U, X)), term(arr(X, U))

    def encode(v, m):
        return lam(arr(v, v), lambda h: lam(v, lambda y: call(m, call(h, y))))

    test("mixed field on original index", arr(X, T), call(encode(X, j), identity(X)), j)
    transported = lam(arr(X, X), lambda h: lam(X, lambda y:
        call(encode(U, jp), lam(U, lambda u: call(c, call(h, call(b, u)))), call(a, y))))
    found = call(transported, identity(X), x)
    test("three crossings", T, found, call(jp, call(c, call(b, call(a, x)))))
    test("cannot discard the middle", T, found, call(jp, call(a, x)), False)
    # Dropping a fresh argument can preserve a closed result even when copied.
    z, r = term(T), term(arr(X, X))
    e = const(X, z)
    test("drop fresh input", T, call(e, call(r, call(r, x))), z)
    test("change a visible input", T, call(j, call(r, x)), call(j, x), False)
    # The same reduction of the proposed converse with a real split A <= B.
    # A is independent of G(B) in this example. No recursive split is assumed.
    A = all_t(lambda y: arr(all_t(lambda u: arr(arr(u, T), y)), y))
    B = all_t(lambda y: arr(arr(A, T, y), y))
    value = gen(lambda y: identity(y))
    embed = lam(A, lambda u: gen(lambda y: lam(arr(A, T, y), lambda k: call(k, u, value))))
    decode = lam(B, lambda w: at(w, A, lam(A, lambda u: const(T, u))))
    m = term(arr(X, A))
    s = term(all_t(lambda u: arr(arr(u, A), Y)))
    packed = gen(lambda y: lam(all_t(lambda u: arr(arr(u, B), y)), lambda h:
        at(h, X, lam(X, lambda y: call(embed, call(m, y))))))
    unpack = gen(lambda u: lam(arr(u, B), lambda f:
        at(s, u, lam(u, lambda y: call(decode, call(f, y))))))
    test("postcompose through a real split", Y, at(packed, Y, unpack), at(s, X, m))


def P(x):
    return all_t(lambda b: arr(b, x))


def H(a):
    return all_t(lambda v: arr(arr(v, a), P(v), a))


def cycle():
    Y = atom()
    T = all_t(lambda a: arr(H(a), a))
    W = all_t(lambda d: arr(arr(Y, T, d), d))
    G = all_t(lambda v: arr(arr(v, T), arr(v, Y), P(v), Y))
    g, p, x = term(G), term(P(T)), term(T)
    C = lam(P(T), lambda q: gen(lambda a: lam(H(a), lambda h:
        at(h, T, lam(T, lambda y: at(y, a, h)), q))))

    def left(w):
        return at(w, Y, lam(Y, lambda a: const(T, a)))

    def right(w):
        return at(w, T, const(Y, identity(T)))

    def pair(a, b):
        return gen(lambda d: lam(arr(Y, T, d), lambda l: call(l, a, b)))

    def first(v, u):
        return lam(v, lambda z: right(call(u, z)))

    def rec(v, u):
        return lam(v, lambda z: left(call(u, z)))

    h = gen(lambda v: lam(arr(v, W), lambda u: lam(P(v), lambda q:
        pair(at(g, v, first(v, u), rec(v, u), q),
             call(C, gen(lambda b: lam(b, lambda z: right(call(u, at(q, b, z))))))))))
    F = lam(T, lambda t: left(at(t, W, h)))
    u0 = lam(T, lambda z: at(z, W, h))
    star = lam(T, lambda z: pair(call(F, z), z))
    full = at(g, T, identity(T), F, p)
    computed = call(F, call(C, p))
    test("local tuple", Y, at(g, T, first(T, star), rec(T, star), p), full)
    test("actual call and payload", Y, computed, at(g, T, first(T, u0), F, p))
    test("actual free child", T, call(first(T, u0), x), x, False)
    test("full law", Y, computed, full, False)
    # One field alone encodes an arbitrary map at the chosen W.
    X = atom()
    j, y = term(arr(X, T)), term(Y)
    coded = lam(X, lambda z: pair(y, call(j, z)))
    test("single field", arr(X, T), first(X, coded), j)


def V(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b))


def K(a):
    return all_t(lambda z: arr(arr(z, V(a)), a))


def compatibility():
    N = all_t(lambda a: arr(K(a), a))
    X, Xp, L = atom(), atom(), atom()
    z, x, k = term(N), term(X), term(K(L))
    j, jp = term(arr(X, N)), term(arr(Xp, N))
    # Actual encoder at the compatibility carrier.
    def move(a, b, up, down, v):
        return gen(lambda d: lam(arr(d, a), lambda u: lam(arr(a, d), lambda l:
            at(v, d, lam(d, lambda y: call(down, call(u, y))),
               lam(b, lambda y: call(l, call(up, y)))))))

    def pull(a, b, up, down, h):
        return gen(lambda r: lam(arr(r, V(b)), lambda t:
            call(down, at(h, r, lam(r, lambda y: move(a, b, up, down, call(t, y)))))))

    def observe(a, h, w):
        return gen(lambda b: lam(arr(b, a), lambda up: lam(arr(a, b), lambda down:
            at(w, b, pull(a, b, up, down, h)))))

    def field(r, m, a, h):
        return lam(r, lambda y: observe(a, h, call(m, y)))

    encoder = gen(lambda r: lam(arr(r, N), lambda m: gen(lambda a: lam(K(a), lambda h:
        at(h, r, field(r, m, a, h))))))
    test("encoder", N, at(encoder, X, j), gen(lambda a: lam(K(a), lambda h:
        at(h, X, field(X, j, a, h)))))
    test("fixed observation", L, at(observe(L, k, z), L, identity(L), identity(L)), at(z, L, k))
    # Later A is allowed to mention an earlier, independently renamed index.
    later = at(encoder, Xp, jp)
    test("dependent later call", X, at(later, X, const_handler(X, x)), x)
    test("split calls", N, call(lam(N, lambda _: call(j, x)), later), call(j, x))
    try:
        f.infer(call(jp, x), types, terms)
    except ValueError as exc:
        ensure(str(exc) == "domain mismatch", "unexpected failure")
        f.passed("independent index rejects wrong map")
    else:
        raise AssertionError("confused X and X'")
    I = all_t(lambda a: arr(a, a))
    l, o = term(L), term(f.O)
    ask = gen(lambda r: lam(arr(r, V(L)), lambda m:
        at(call(m, at(o, r)), L, identity(L), identity(L))))
    reply = const(I, gen(lambda b: const(arr(b, L), lam(arr(L, b), lambda d: call(d, l)))))
    test("fresh answer", L, at(ask, I, reply), l)
    test("lost input", L, at(ask, I, const(I, at(o, V(L)))), l, False)


def church_depth():
    # C150 / C153 use H, N and D different from the local cycle example.
    def hidden(u):
        return all_t(lambda a: arr(all_t(lambda b:
            arr(arr(b, u), arr(b, a), P(b), a)), a))

    def package(u):
        return all_t(lambda y: arr(all_t(lambda x: arr(arr(x, u), hidden(x), y)), y))

    def body(u):
        return all_t(lambda a: arr(arr(hidden(a), package(u), a), a))

    def action(source, target, j):
        def mapped(n):
            return gen(lambda y: lam(all_t(lambda x: arr(arr(x, target), hidden(x), y)),
                lambda g: at(n, y, gen(lambda x: lam(arr(x, source), lambda w:
                    lam(hidden(x), lambda h: at(g, x,
                        lam(x, lambda z: call(j, call(w, z))), h)))))))
        return lam(body(source), lambda p: gen(lambda a:
            lam(arr(hidden(a), package(target), a), lambda u: at(p, a,
                lam(hidden(a), lambda h: lam(package(source), lambda n: call(u, h, mapped(n))))))))

    C = all_t(lambda y: arr(arr(body(y), y), y))
    e = lam(body(C), lambda p: gen(lambda y: lam(arr(body(y), y), lambda h:
        call(h, call(action(C, y, lam(C, lambda z: at(z, y, h))), p)))))
    d = lam(C, lambda z: at(z, body(C), action(body(C), C, e)))
    p, z = term(body(C)), term(C)
    test("C153 identity action", body(C), call(action(C, C, identity(C)), p), p)
    test("C153 actual composite", body(C), call(d, call(e, p)),
         call(action(C, C, lam(C, lambda t: call(e, call(d, t)))), p))
    test("C153 open input", body(C), call(d, call(e, p)), p, False)
    test("C153 open child", C, call(e, call(d, z)), z, False)


def const_handler(a, x):
    return gen(lambda r: const(arr(r, V(a)), x))


if __name__ == "__main__":
    marked()
    crossings()
    cycle()
    compatibility()
    church_depth()
    print(f"{checks} conversion checks, {f.checks} rejection, {f.steps} cached contractions")
