"""Concrete open checks for notes/global-projection.md. Python 3.11+, no packages."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "positive_encoding"))
import check as f
from check import Bool, O, all_t, alpha, arr, at, call, const, ensure, gen, identity, lam


def P(t):
    return all_t(lambda z: arr(z, t))


def alg(t, a):
    return all_t(lambda x: arr(arr(x, t), arr(x, a), P(x), a))


def H(t):
    return all_t(lambda a: arr(alg(t, a), a))


def lift(source, target, m, p):
    return gen(lambda a: lam(alg(target, a), lambda k:
        at(p, a, gen(lambda x: lam(arr(x, source), lambda j:
            at(k, x, lam(x, lambda v: call(m, call(j, v)))))))))


def spine(t):
    args = []
    while t[0] in ("app", "at"):
        args.append((t[0], t[2]))
        t = t[1]
    return t, args[::-1]


def long(t, typ, env):
    """Expand by the expected type. Recurse on arguments only at an atomic goal."""
    if typ[0] == "all":
        return gen(lambda z: long(at(t, z), f.sub(typ[2], typ[1], z), env))
    if typ[0] == "arr":
        return lam(typ[1], lambda y: long(call(t, y), typ[2], env | {y[1]: typ[1]}))
    hd, args = spine(f.head(t))
    ensure(hd[0] == "v", "expected neutral")
    out = hd
    ty = env[hd[1]]
    for op, arg in args:
        if op == "at":
            ensure(ty[0] == "all", "universal expected")
            out = at(out, arg)
            ty = f.sub(ty[2], ty[1], arg)
        else:
            ensure(ty[0] == "arr", "arrow expected")
            out = call(out, long(arg, ty[1], env))
            ty = ty[2]
    ensure(ty == typ, "atomic result")
    return out


def calls(t, goal, ctx=()):
    if t[0] in ("lam", "gen"):
        yield from calls(t[-1], goal, ctx + (t[1],))
        return
    hd, args = spine(t)
    if hd == goal:
        yield args, set(ctx)
    for op, arg in args:
        if op == "app":
            yield from calls(arg, goal, ctx)


def inspect(name, source, target, enc, expected):
    p = ("v", "probe")
    t = call(enc, p)
    env = {"probe": H(source)}
    ensure(alpha(f.infer(t, set(), env)) == alpha(target), name + " encoder")
    out = long(t, target, env)
    ensure(alpha(f.infer(out, set(), env)) == alpha(target), name + " long type")
    ensure(alpha(f.nf(t)) == alpha(f.nf(out)), name + " expansion")
    flags = []
    for args, _ in calls(out, p):
        ans, k = args[0][1], args[1][1]
        ensure(k[0] == "gen" and k[-1][0] == "lam", "handler")
        j = ("v", k[-1][1])
        body = k[-1][-1][-1][-1]
        for slots, late in calls(body, j):
            types = [a for op, a in slots[1:] if op == "at"]
            fresh = all(a[0] == "T" and a[1] in late for a in types)
            term = all(f.free(a) & late for op, a in slots[1:] if op == "app")
            flags.append((ans[0] == "T" and fresh and len(set(types)) == len(types)
                          and term, bool(f.free(slots[0][1]) & late)))
    ensure(flags == expected, (name, flags))
    f.passed(name, "late slots and late first input", flags)


def compare(name, left, right, typ, ctx, types=frozenset()):
    for a in (left, right):
        for u in (a, f.nf(a)):
            ensure(alpha(f.infer(u, types, ctx)) == alpha(typ), name + " typing")
    ensure(alpha(f.nf(left)) == alpha(f.nf(right)), name + " open equation")
    f.passed(name, "open equation")


def layers():
    church = all_t(lambda a: arr(arr(H(a), a), a))
    simple = lam(H(church), lambda p: gen(lambda a: lam(arr(H(a), a), lambda g:
        call(g, lift(church, a, lam(church, lambda z: at(z, a, g)), p)))))
    inspect("Church", church, church, simple, [(False, True)])

    U = all_t(lambda a: arr(arr(O, a), arr(H(a), a), a))
    I = all_t(lambda b: arr(b, b))
    down = lam(H(O), lambda y: at(y, O, gen(lambda x:
        lam(arr(x, O), lambda j: const(arr(x, O), lam(P(x), lambda q:
            call(j, at(q, I, gen(identity)))))))))
    types = [O]
    for n in range(1, 4):
        types.append(H(types[-1]))

        def level(i, a, leaf, g, arg):
            if not i:
                return call(leaf, arg)
            t = types[i - 1]
            m = lam(t, lambda x: level(i - 1, a, leaf, g, x))
            return call(g, lift(t, a, m, arg))

        enc = lam(types[-1], lambda p: gen(lambda a: lam(arr(O, a), lambda l:
            lam(arr(H(a), a), lambda g: level(n, a, l, g, p)))))
        name = "H^" + str(n) + "(O)"
        inspect(name, types[-2], U, enc, [(True, True)])
        V = all_t(lambda z: arr(arr(*types, z), z))

        def pack(xs):
            return gen(lambda z: lam(arr(*types, z), lambda k: call(k, *xs)))

        def select(i, j=0, acc=None):
            if j == len(types):
                return acc
            return lam(types[j], lambda x: select(i, j + 1, x if j == i else acc))

        def proj(i):
            return lam(V, lambda z: at(z, types[i], select(i)))

        leaf = lam(O, lambda b: pack([b] + [at(b, t) for t in types[1:]]))

        def algebra(p):
            xs = [lift(V, t, proj(i), p) for i, t in enumerate(types[:-1])]
            return pack([call(down, xs[0])] + xs)

        dec = lam(U, lambda z: call(proj(n), at(z, V, leaf, lam(H(V), algebra))))
        p = ("v", "p")
        compare(name + " recovery", call(dec, call(enc, p)), p, types[-1], {"p": types[-1]})



def readers(joint, *, terms_only=False):
    name = "Joint" if joint else "Binary"

    def F(t):
        return P(t) if joint else arr(Bool, t)

    def read(body):
        build = lambda z: lam(z, lambda x: body(z, x))
        return gen(build) if joint else build(Bool)

    def get(p, z, x):
        return at(p, z, x) if joint else call(p, x)

    def K(a):
        return all_t(lambda x: arr(arr(x, a), F(x), a))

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

    def node(p, a, h, b, u, v, l):
        keep = read(lambda z, x: child(a, h, b, u, v, get(p, z, x)))
        run = lam(K(b), lambda k: at(k, N, lam(N, lambda x: call(v, at(x, a, h))), p))
        return call(u, call(l, keep, run))

    make = lam(F(N), lambda p: gen(lambda a: lam(step(a), lambda h: call(h,
        pack(a, lambda *args: node(p, a, h, *args))))))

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
    it = gen(lambda y: lam(K(y), lambda k: lam(N, lambda z: at(z, y,
        lam(Q(y), lambda w: at(w, y, identity(y), identity(y),
            const(F(y), lam(arr(K(y), y), lambda run: call(run, k)))))))))
    if terms_only:
        return F, K, N, make, it, decode
    p, y, k = ("v", "p"), ("T", "Y"), ("v", "k")
    compare(name + " recovery", call(decode, call(make, p)), p, F(N), {"p": F(N)})
    fold = at(it, y, k)
    compare(name + " iteration", call(fold, call(make, p)), at(k, N, fold, p), y,
            {"p": F(N), "k": K(y)}, {"Y"})

    # A different candidate targeting H(N) instead of the reader F(N).
    def inside(a, h, x, j, r, q, b, u, v, l):
        keep = read(lambda z, t: call(v, call(r, at(q, z, t))))
        run = lam(K(b), lambda k: at(k, x, lam(x, lambda t:
            child(a, h, b, u, v, call(j, t))), q if joint else at(q, Bool)))
        return call(u, call(l, keep, run))

    def handler(a, h):
        return gen(lambda x: lam(arr(x, N), lambda j: lam(arr(x, a), lambda r:
            lam(P(x), lambda q: call(h, pack(a, lambda *args:
                inside(a, h, x, j, r, q, *args)))))))

    candidate = lam(H(N), lambda w: gen(lambda a: lam(step(a), lambda h:
        at(w, a, handler(a, h)))))
    inspect(name + " H candidate", N, N, candidate, [(True, True)])
    return F, K, N, make, it


def opacity():
    # Two independently instantiated hidden types. A whole j is packaged at Z.
    def K(a):
        return all_t(lambda x: all_t(lambda z: arr(
            arr(z, a), P(z), arr(x, a), P(x), a)))

    T = all_t(lambda a: arr(K(a), a))
    I = all_t(lambda a: arr(a, a))

    def body(k, x, j, r, q):
        ignored = const(arr(x, T), call(r, at(q, I, gen(identity))))
        box = gen(lambda b: const(b, j))
        return at(at(k, x), arr(x, T), ignored, box, r, q)

    def handler(a, k):
        return gen(lambda x: lam(arr(x, T), lambda j: lam(arr(x, a), lambda r:
            lam(P(x), lambda q: body(k, x, j, r, q)))))

    candidate = lam(H(T), lambda p: gen(lambda a: lam(K(a), lambda k:
        at(p, a, handler(a, k)))))
    inspect("opaque", T, T, candidate, [(True, True)])
    # Open the whole boxed map on an independent variable, without the hidden type.
    x, j = ("T", "X"), ("v", "j")
    box = gen(lambda b: const(b, j))
    compare("opaque if box type disclosed", at(box, I, gen(identity)), j,
            arr(x, T), {"j": arr(x, T)}, {"X"})


def factor():
    # Nonrecursive source H(O) to check the logical steps alone.
    U = H(O)
    W = all_t(lambda a: arr(arr(U, a), a))
    enc = lam(U, lambda p: gen(lambda a: lam(arr(U, a), lambda k: call(k, p))))
    p, s, z, y = ("v", "p"), ("v", "s"), ("v", "z"), ("T", "Y")
    p0, s0 = ("v", "p0"), ("v", "s0")
    ty = alg(O, y)
    ctx = {"p": U, "p0": U, "s": ty, "s0": ty}
    direct = at(z, y, lam(U, lambda q: at(q, y, s)))
    trailing = at(at(z, U, identity(U)), y, s)
    # The first call returns a pair of expressions containing further calls.
    pair = arr(arr(y, y, y), y)
    left = lam(y, lambda u: const(y, u))
    duplicate = call(at(z, pair, lam(U, lambda _: lam(arr(y, y, y), lambda d:
        call(d, direct, trailing)))), left)
    for name, d, index in (("direct", direct, 1), ("trailing", trailing, 3),
                           ("duplicate", duplicate, 1)):
        ensure(alpha(f.infer(d, {"Y"}, ctx | {"z": W})) == alpha(y), "decoder")
        # Insert one copy at a time only at the head, keeping the last cut.
        openings = 0
        hd, args = spine(f.head(d))
        while hd == z:
            openings += 1
            saved = args
            h = call(enc, p)
            for op, u in args:
                h = (op, h, u)
            hd, args = spine(f.head(h))
        ensure(hd == p and openings == (2 if name == "duplicate" else 1), name)
        # The initial expansion in duplicate discards its p. In each test the
        # selected input is the only surviving copy using p.
        marked = call(enc, p)
        for i, (op, u) in enumerate(saved):
            u = f.sub(f.sub(u, "z", call(enc, p0)), "p", p0)
            marked = (op, marked, u if i == index else f.sub(u, "s", s0))
        compare(name + " isolated call", marked, at(p, y, s), y, ctx, {"Y"})

    # Both occurrences survive normalization of this one argument. On the
    # selected encoded input only the second is needed.
    enc2 = lam(U, lambda t: gen(lambda a: lam(arr(U, Bool, a), lambda k: call(k, t, f.false))))
    arg = lam(U, lambda q: lam(Bool, lambda b:
        at(b, y, at(q, y, s0), at(q, y, s))))
    ensure(all(n in f.free(f.nf(arg)) for n in ("s", "s0")), "free occurrences")
    compare("two occurrences", at(call(enc2, p), y, arg), at(p, y, s), y, ctx, {"Y"})


if __name__ == "__main__":
    opacity()
    factor()
    layers()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
