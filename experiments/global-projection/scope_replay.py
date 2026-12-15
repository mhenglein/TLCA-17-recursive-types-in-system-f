"""Tests for global-step-scope.md, explicit System F, Python 3.11+."""
from actual_step import E, K, g, p, some
from continuation import I, unit, check_scope
from spines import (Bool, O, P, all_t, alpha, arr, at, call, compare, const, ensure, f,
                    gen, identity, lam, readers, spine)
from typed_lists import D, N, Z, nil, zero

tt, ff = f.true, f.false
B = ("T", "B")
L = all_t(lambda a: arr(arr(a, a), a, a))
Y = arr(L, B)
v, y = ("v", "v"), ("v", "y")


def neg(b):
    return gen(lambda a: lam(a, lambda x: lam(a, lambda z: at(b, a, z, x))))


def reverse_fields(b, u):
    return neg(b), lam(Bool, lambda w: call(u, neg(w)))


def select(a, b, h, k):
    return at(b, a, call(h, tt), call(k, ff))


def flipping():
    """An actual iterator, one site, with two different payload occurrences."""
    def slot(a):
        return all_t(lambda x: arr(arr(x, a), Bool, arr(Bool, E(x)), a))

    t = all_t(lambda a: arr(slot(a), a))

    def update(a, k):
        return gen(lambda x: lam(arr(x, a), lambda r: lam(Bool, lambda b:
            lam(arr(Bool, E(x)), lambda h: at(k, x, r, *reverse_fields(b, h))))))

    c = lam(E(t), lambda q: gen(lambda a: lam(slot(a), lambda k:
        at(k, t, lam(t, lambda z: at(z, a, update(a, k))), tt, const(Bool, q)))))

    def use(a, k):
        return gen(lambda x: lam(arr(x, a), lambda r: lam(Bool, lambda b:
            lam(arr(Bool, E(x)), lambda h: at(k, x, r, select(E(x), b, h, h))))))

    run = gen(lambda a: lam(K(a), lambda k: lam(t, lambda z: at(z, a, use(a, k)))))
    return E, K, t, c, run


def names():
    body, step, t, c, run = flipping()
    check_scope("one site, two uses", (body, step, t, c, run), [0])
    ctx = {"p": E(t), "v": E(t)}
    b, h, k = tt, const(Bool, p), const(Bool, v)
    for n in range(6):
        compare(f"color at {n}", select(E(t), b, h, k), (p, v)[n % 2], E(t), ctx)
        _, k = reverse_fields(b, k)
        b, h = reverse_fields(b, h)
    b, h, k = ("v", "b"), ("v", "h"), ("v", "k")
    w, r = reverse_fields(b, h)
    _, s = reverse_fields(b, k)
    compare("backward color", select(E(t), w, r, s), select(E(t), b, k, h), E(t),
            {"b": Bool, "h": arr(Bool, E(t)), "k": arr(Bool, E(t))})


def covariant(x, w, a, q):
    return lam(N, lambda i: gen(lambda r: lam(r, lambda e: lam(arr(Z(w), r), lambda k:
        at(call(q, i), r, e, lam(Z(x), lambda z: call(k, gen(lambda d:
            lam(arr(w, d), lambda t: at(z, d, lam(x, lambda u: call(t, call(a, u)))))))))))))


def H(x):
    return arr(Bool, Y, x, E(I))


def package(r):
    return all_t(lambda x: arr(arr(I, x), arr(x, I), Bool, H(x), arr(I, x), r))


S = all_t(lambda r: arr(package(r), r))


def hide(x, a, j, b, h, d):
    return gen(lambda r: lam(package(r), lambda k: at(k, x, a, j, b, h, d)))


def branch(fn):
    return gen(lambda x: lam(arr(I, x), lambda a: lam(arr(x, I), lambda j:
        lam(Bool, lambda b: lam(H(x), lambda h: lam(arr(I, x), lambda d:
            fn(x, a, j, b, h, d)))))))


def initial(q):
    return hide(I, identity(I), identity(I), tt, const(Bool, const(Y, const(I, q))),
                identity(I))


def update():
    return lam(S, lambda s: at(s, S, branch(lambda x, a, j, b, h, d:
        hide(x, a, j, *reverse_fields(b, h), d))))


def numeral(n):
    def times(k, z):
        for _ in range(n):
            z = call(k, z)
        return z
    return gen(lambda a: lam(arr(a, a), lambda k: lam(a, lambda z: times(k, z))))


def replay():
    """Local test only. The field a:I→X exists here by assumption."""
    def edit(x, a, j, b, h, d):
        def restore(w, _a, _j, _b, u, e):
            new = lam(Bool, lambda z: lam(Y, lambda r: lam(x, lambda t:
                call(u, z, r, call(e, call(j, t))))))
            raw = call(select(arr(Y, x, E(I)), b, new, h), y, call(a, unit))
            return covariant(x, I, j, covariant(I, x, a, raw))
        return lam(S, lambda shadow: at(shadow, E(I), branch(restore)))
    ty = arr(S, E(I))
    changed = lam(S, lambda live: at(live, ty, branch(edit)))
    env = {"p": E(I), "v": E(I), "y": Y}
    for n in range(6):
        def state(q):
            return at(numeral(n), S, update(), initial(q))
        result = call(changed, state(p), state(v))
        compare(f"replay at {n}", result, (v, p)[n % 2], E(I), env, {"B"})
    ensure(alpha(f.infer(changed, {"B"}, env)) == alpha(arr(S, ty)), "abstract scopes")
    f.passed("two unrelated existential scopes")


def controls():
    for joint in (True, False):
        label = "Joint" if joint else "Binary"
        body, step, t, c, run, rec = readers(joint, terms_only=True)
        check_scope(label, (body, step, t, c, run), [0])
        compare(label + " recovery", call(rec, call(c, p)), p, body(t), {"p": body(t)})
        # Select fresh input in the actual recursive field after a call.
        it = at(run, Y, g)
        _, args = spine(f.nf(call(it, call(c, p))))
        compare(label + " second call", call(args[-2][1], call(c, v)), at(g, t, it, v), Y,
                {"p": body(t), "v": body(t), "g": step(Y)}, {"B"})


def boxes(bare):
    """Check the two composites before any split is assumed."""
    field = (lambda x: x) if bare else D
    tag = "X" if bare else "D(X)"
    t = ("T", "T")
    c, d = ("v", "c"), ("v", "d")

    def handler(a):
        return all_t(lambda x: arr(arr(x, t), arr(x, a), arr(x, E(x)), field(x), a))

    u = all_t(lambda a: arr(arr(E(t), a), handler(a), a))
    step = all_t(lambda x: arr(arr(x, u), arr(x, B), E(x), B))
    env = {"c": arr(u, t), "d": arr(t, u), "p": E(u), "g": step}
    names = {"T", "B"}
    box = gen(lambda a: lam(arr(E(t), a), lambda m: const(handler(a),
        call(m, covariant(u, t, c, p)))))
    blank = gen(lambda x: const(arr(x, t), const(arr(x, E(u)),
        const(arr(x, E(x)), const(field(x), nil(Z(u)))))))
    read = lam(u, lambda z: at(z, E(u), lam(E(t), lambda w: covariant(t, u, d, w)), blank))
    h = box if bare else some(u, box)
    ctor = gen(lambda a: lam(arr(E(t), a), lambda m: lam(handler(a), lambda k:
        at(k, u, c, lam(u, lambda z: at(z, a, m, k)), read, h))))
    other = at(g, O, lam(O, lambda z: at(z, u)), lam(O, lambda z: at(z, B)), nil(Z(O)))

    def q(x, l, y):
        return call(l, y) if bare else at(call(y, zero), E(x), nil(Z(x)), l)

    active = gen(lambda x: lam(arr(x, t), lambda j: lam(arr(x, B), lambda s:
        lam(arr(x, E(x)), lambda l: lam(field(x), lambda y:
            at(g, x, lam(x, lambda z: call(d, call(j, z))), s, q(x, l, y)))))))
    run = lam(u, lambda z: at(z, B, const(E(t), other), active))
    dc = lam(u, lambda z: call(d, call(c, z)))
    out = covariant(u, u, dc, p)
    compare(tag + " box projection", call(read, box), out, E(u), env, names)
    compare(tag + " projected law", call(run, ctor), at(g, u, dc, run, out), B, env, names)
    compare(tag + " dead branch", call(run, box), other, B, env, names)
    compare(tag + " erased projection", covariant(u, u, identity(u), p), p, E(u), env, names)


def reader_boxes(joint, bare):
    """Adapt the two reader terms in spines.py to use a separate code branch."""
    label = ("Joint" if joint else "Binary") + (" X" if bare else " D(X)")
    field = (lambda x: x) if bare else D

    def F(t):
        return P(t) if joint else arr(Bool, t)

    def read(body):
        build = lambda z: lam(z, lambda x: body(z, x))
        return gen(build) if joint else build(Bool)

    def get(p, z, x):
        return at(p, z, x) if joint else call(p, x)

    def step_type(a):
        return all_t(lambda x: arr(arr(x, a), F(x), a))

    def K(a):
        return all_t(lambda x: arr(arr(x, a), arr(x, F(x)), field(x), F(x), a))

    def L(b):
        return arr(F(b), arr(K(b), b), b)

    def Q(a):
        return all_t(lambda b: arr(arr(b, a), arr(a, b), L(b), a))

    def step(a):
        return arr(Q(a), a)

    N = all_t(lambda a: arr(step(a), a))

    def pack(a, body):
        return gen(lambda b: lam(arr(b, a), lambda u: lam(arr(a, b), lambda v:
            lam(L(b), lambda l: body(b, u, v, l)))))

    def up(a, b, u, v, w):
        return pack(a, lambda z, m, n, l: call(u, at(w, z,
            lam(z, lambda x: call(v, call(m, x))),
            lam(b, lambda x: call(n, call(u, x))), l)))

    def child(a, h, b, u, v, z):
        return at(z, b, lam(Q(b), lambda w: call(v, call(h, up(a, b, u, v, w)))))

    def recover(z, c, x, r, k):
        sel = arr(r, r, r)
        W = arr(sel, r)

        def pair(u, v):
            return lam(sel, lambda d: call(d, u, v))

        dup = lam(r, lambda t: pair(t, t))
        fst = lam(W, lambda w: call(w, lam(r, lambda t: const(r, t))))
        snd = lam(W, lambda w: call(w, const(r, identity(r))))
        pick = lam(F(r), lambda q: const(arr(K(r), r), get(q, c, x)))
        handle = lam(Q(W), lambda w: pair(call(fst, at(w, r, dup, snd, pick)),
                                         call(k, up(r, W, fst, dup, w))))
        return call(fst, at(z, W, handle))

    decode = lam(N, lambda z: read(lambda c, x: gen(lambda r: lam(step(r), lambda k:
        recover(z, c, x, r, k)))))

    def node(other, q, a, k, b, m, n, l):
        keep = read(lambda z, x: child(a, k, b, m, n, get(q, z, x)))
        if other:
            z = get(q, I, unit) if joint else get(q, Bool, tt)
            point = read(lambda _z, _x: unit)
            run = lam(K(b), lambda h: at(h, I, const(I, call(n, at(z, a, k))),
                const(I, point), unit if bare else nil(I), point))
        else:
            code = call(box, q)
            run = lam(K(b), lambda h: at(h, N, lam(N, lambda x: call(n, at(x, a, k))),
                decode, code if bare else some(N, code), q))
        return call(m, call(l, keep, run))

    def make(other):
        return lam(F(N), lambda q: gen(lambda a: lam(step(a), lambda k:
            call(k, pack(a, lambda *args: node(other, q, a, k, *args))))))

    box = make(True)
    c = make(False)

    def output(x, l, h, fallback):
        return call(l, h) if bare else at(call(h, zero), F(x), fallback, l)

    def active(a, op):
        return gen(lambda x: lam(arr(x, a), lambda s: lam(arr(x, F(x)), lambda l:
            lam(field(x), lambda h: lam(F(x), lambda q: at(op, x, s, output(x, l, h, q)))))))

    def observe(a, op):
        return lam(Q(a), lambda w: at(w, a, identity(a), identity(a),
            const(F(a), lam(arr(K(a), a), lambda run: call(run, active(a, op))))))

    it = gen(lambda a: lam(step_type(a), lambda op: lam(N, lambda z: at(z, a, observe(a, op)))))
    for term, which in [(c, "constructor"), (box, "box")]:
        compare(label + " " + which, call(decode, call(term, p)), p, F(N), {"p": F(N)})
    check_scope(label, (F, step_type, N, c, it), [0])
    alt = call(at(it, B, g), call(box, p))
    ensure(alpha(f.infer(alt, {"B"}, {"p": F(N), "g": step_type(B)})) == alpha(B), label)
    hd, args = spine(f.nf(alt))
    ensure(hd == g and alpha(args[0][1]) == alpha(I) != alpha(N), "separate code")
    f.passed(label + " different tag")
    code = call(box, p)
    op = at(it, B, g)
    use = at(active(B, g), N, op, decode, code if bare else some(N, code), v)
    compare(label + " separate fallback", use, at(g, N, op, p), B,
            {"p": F(N), "v": F(N), "g": step_type(B)}, {"B"})


if __name__ == "__main__":
    names()
    replay()
    controls()
    for bare in (True, False):
        boxes(bare)
        for joint in (True, False):
            reader_boxes(joint, bare)
    print("checks", f.checks, "cached contractions", f.steps)
