"""Open checks on a reader and on a *heterogeneous* chain of genuine splits."""
from functools import cache

import activations as a
from activations import (arr, all_t, alpha, atom, at, call, check, compose, const,
                         ensure, free, G, gen, H, identity, infer, lam, mapped,
                         nf, pack, sf, two, I, unit)


@cache
def Q(r):
    return all_t(lambda b: arr(arr(b, r), arr(r, b), b, r))


U = all_t(lambda r: arr(arr(Q(r), r), r))
outer = U[1]
inner = Q(("T", outer))[1]


def move(src, dst, f, g, q):
    return gen(lambda l: two(arr(l, dst), arr(dst, l), lambda u, v: lam(l,
        lambda b: call(f, at(q, l, compose(l, g, u), compose(src, v, f), b)))))


def enc(x):
    def body(r, h, b, f, g):
        recur = lam(Q(b), lambda q: call(g, call(h, move(b, r, f, g, q))))
        return const(b, call(f, at(x, b, recur)))
    return gen(lambda r: lam(arr(Q(r), r), lambda h: call(h, gen(lambda b:
        two(arr(b, r), arr(r, b), lambda f, g: body(r, h, b, f, g))))))


def dec(y):
    def body(r, k):
        sel = arr(r, r, r)
        w = arr(sel, r)
        put = lam(r, lambda s: lam(sel, lambda d: call(d, s, s)))
        fst = lam(w, lambda t: call(t, lam(r, lambda x: const(r, x))))
        snd = lam(w, lambda t: call(t, const(r, identity(r))))
        h = lam(Q(w), lambda p: lam(sel, lambda d:
            call(d, call(fst, at(p, r, put, snd, at(y, r, k))),
                 call(k, move(w, r, fst, put, p)))))
        return call(fst, at(y, w, h))
    return gen(lambda r: lam(arr(Q(r), r), lambda k: body(r, k)))


e0, d0 = lam(U, enc), lam(U, dec)
L = atom()
domain, point = arr(L, L), identity(L)


def mark(ty, t, counts, env=None, direction=True):
    """Expand one cut. Each marked choice adds (L -> L) -> to the operand."""
    if env is None:
        env = {}
    if ty[0] == "all":
        _, b, child = ty

        def enter(x):
            n = counts.get(b, 0)
            y = arr(*([domain] * n), x)
            return mark(child, at(t, y), counts, {**env, b: (direction, x, y, n)}, direction)
        return gen(enter)
    if ty[0] == "arr":
        _, arg, dst = ty
        bound = arg
        for i, (original, x, y, _) in env.items():
            bound = sf.sub(bound, i, x if original == direction else y)
        return lam(bound, lambda u: mark(dst, call(t, mark(arg, u, counts, env, not direction)),
                                         counts, env, direction))
    if ty[1] not in env:
        return t  # Unchanged free type parameter.
    original, _, _, n = env[ty[1]]
    for _ in range(n):
        t = call(t, point) if original == direction else const(domain, t)
    return t


@cache
def option(x):
    return all_t(lambda r: arr(arr(x, r), r, r))


@cache
def step(x, y):
    return all_t(lambda z: arr(arr(z, x), arr(z, y), G(z), y))


@cache
def witness(x):
    return all_t(lambda y: arr(step(x, y), y, y))


def nothing(x):
    return gen(lambda r: const(arr(x, r), identity(r)))


def some(x, t):
    return gen(lambda r: lam(arr(x, r), lambda f: const(r, call(f, t))))


def nil(x):
    return gen(lambda y: const(step(x, y), identity(y)))


@cache
def star(t):
    if t[0] == "T":
        return t
    if t[0] == "arr":
        return arr(star(t[1]), star(t[2]))
    x = ("T", t[1])
    return ("all", t[1], arr(option(x), witness(x), star(t[2])))


def translate(t, env=None):
    if env is None:
        env = {}
    op = t[0]
    if op == "v":
        return t
    if op == "app":
        return call(translate(t[1], env), translate(t[2], env))
    if op == "lam":
        return ("lam", t[1], star(t[2]), translate(t[3], env))
    if op == "gen":
        x = ("T", t[1])
        return ("gen", t[1], two(option(x), witness(x), lambda p, m:
            translate(t[2], {**env, x: (p, m)})))
    ensure(op == "at", "term")
    x = star(t[2])
    args = env[x] if x[0] == "T" else (nothing(x), nil(x))
    return at(translate(t[1], env), x, *args)


def closed(expr, ty):
    ensure(alpha(infer(expr, set(), {})) == alpha(ty), "closed typing")


def direct():
    z = free(U)
    for op in (e0, d0):
        closed(op, arr(U, U))
        closed(translate(op), star(arr(U, U)))
    for tag, ty, e, d, x in (("ordinary", U, e0, d0, z),
                             ("translated", star(U), translate(e0), translate(d0), free(star(U)))):
        coded = call(e, x)
        check(tag + " open self-retraction", ty, call(d, coded), x)
        for k in [1, 2, 3]:
            actual = call(d, mark(ty, coded, {inner: k}))
            want = mark(ty, x, {inner: k, outer: k})
            check(tag + f" double activation {k}", ty, actual, want)
            for key in (outer, inner):
                check(tag + f" omission {key} at {k}", ty, actual, mark(ty, x, {key: k}), False)


@cache
def layer(n):
    return U if n == 0 else G(layer(n - 1))


@cache
def lifted(n, encoder):
    if n == 0:
        return e0 if encoder else d0
    smaller = layer(n - 1)
    f = lifted(n - 1, encoder)
    return lam(layer(n), lambda t: mapped(smaller, smaller, f, t))


@cache
def stage(n):
    # A real open encoding of G(layer(n-1)) at layer(n). The type decreases!
    prev = layer(n - 1)
    e = gen(lambda x: lam(arr(x, prev), lambda j:
        pack(prev, x, compose(x, lifted(n - 1, True), j))))
    c = translate(e)
    d = translate(lifted(n, False))
    closed(c, star(all_t(lambda x: arr(arr(x, prev), layer(n)))))
    closed(d, star(arr(layer(n), G(prev))))
    return c, d


def close(n, x, p, m, j):
    c, _ = stage(n)
    if n == 1:
        return at(c, x, p, m, j)
    return at(c, I, some(I, unit), nil(I), const(I, close(n - 1, x, p, m, j)))


def handler(source, body):
    return gen(lambda z: two(option(z), witness(z), lambda p, m:
        lam(arr(z, source), lambda j: body(z, p, m, j))))


def expose(n, t, y, h):
    _, d = stage(n)
    h0 = h
    if n > 1:
        older = star(layer(n - 1))
        end = star(U)
        fallback = at(h, sf.O, nothing(sf.O), nil(sf.O), lam(sf.O, lambda o: at(o, end)))
        h0 = handler(older, lambda z, p, m, k: at(p, y,
            lam(z, lambda u: expose(n - 1, call(k, u), y, h)), fallback))
    return at(call(d, t), y, nothing(y), nil(y), h0)


def lift_step(source, y, g, j):
    return gen(lambda z: lam(arr(z, source), lambda i: at(g, z, compose(z, j, i))))


def process(n, code, y, g):
    end = star(U)
    empty = pack(sf.O, sf.O, identity(sf.O))
    fallback = at(g, sf.O, lam(sf.O, lambda o: at(o, end)),
                  lam(sf.O, lambda o: at(o, y)), empty)
    h = handler(end, lambda z, p, m, j: at(m, y, lift_step(z, y, g, j), fallback))
    return expose(n, code, y, h)


def chain():
    x, y = atom(), atom()
    end = star(U)
    j, h = free(arr(x, end)), free(H(end, y))
    payload, g = free(G(end)), free(step(end, y))
    # Use a free family instead of selecting any particular recursion map.
    rec = free(all_t(lambda t: arr(step(end, t), end, t)))
    method = gen(lambda t: lam(step(end, t), lambda k:
        const(t, at(k, end, identity(end), at(rec, t, k), payload))))
    accept = handler(end, lambda z, p, m, k: at(h, z, k))

    for n in (1, 2, 3):
        top = star(layer(n))
        encoded = close(n, x, nothing(x), nil(x), j)
        message = close(n, end, nothing(end), method, identity(end))
        key_ops = {inner: 1}
        for index in range(1, n + 1):
            tree = layer(index)
            key_ops[tree[2][1][1]] = 1  # hidden index, at each layer
        for changed in (False, True):
            tagged = key_ops if changed else {}
            title = f"chain {n} " + ("marked" if changed else "plain")
            actual = expose(n, mark(top, encoded, tagged), y, accept)
            size = {outer: 1, inner: 1} if changed else {}
            arg = arr(domain, x) if changed else x
            val = lam(arg, lambda z: mark(end, call(j, call(z, point) if changed else z), size))
            check(title + " map", y, actual, at(h, arg, val))
            seen = process(n, mark(top, message, tagged), y, g)
            effect = lam(end, lambda v: mark(end, v, size))
            with_effect = lift_step(end, y, g, effect)
            check(title + " step", y, seen, at(g, end, effect, at(rec, y, with_effect), payload))
            if changed:
                check(title + " first argument", y, seen, at(g, end, identity(end),
                      at(rec, y, with_effect), payload), False)
                check(title + " recursion parameter", y, seen, at(g, end, effect,
                      at(rec, y, g), payload), False)


if __name__ == "__main__":
    direct()
    chain()
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
