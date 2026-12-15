"""Check open continuation replays. Python 3.11+, no packages."""
from dependence import depth
from spines import H, O, P, all_t, alpha, arr, at, call, compare, const, ensure, f, gen, identity, lam


def Z(s):
    return all_t(lambda a: arr(arr(s, a), a))


def lift(s, t, m, p):
    return gen(lambda a: lam(arr(t, a), lambda h:
        at(p, a, lam(s, lambda x: call(h, call(m, x))))))


def changed(name, term, target, typ, env, ctx):
    for u in (term, target):
        ensure(alpha(f.infer(u, ctx, env)) == alpha(typ), name)
    ensure(alpha(f.nf(term)) != alpha(f.nf(target)), name)
    f.passed(name, "distinct open forms")


def replace(term, env):
    for name, repl in env.items():
        term = f.sub(term, name, repl)
    return term


def reduce_pair(term, pairs, used):
    """Normalize by beta and the indicated transport contractions, without eta."""
    def go(t):
        op = t[0]
        if op == "v":
            return t
        if op in ("lam", "gen"):
            return (*t[:-1], go(t[-1]))
        fn = go(t[1])
        if (op, fn[0]) in (("at", "gen"), ("app", "lam")):
            return go(f.sub(fn[-1], fn[1], t[2]))
        if op == "at":
            return ("at", fn, t[2])
        arg = go(t[2])
        if fn[0] == "v" and arg[0] == "app" and arg[1][0] == "v":
            key = (fn[1], arg[1][1])
            if key in pairs:
                used.append(key)
                return arg[2]
        return ("app", fn, arg)
    return go(term)


Y = ("T", "Y")
p, h, y, x, b = (("v", a) for a in ("p", "h", "y", "x", "b"))
I, unit = all_t(lambda a: arr(a, a)), gen(identity)
S = H(H(O))
W = Z(S)
env = {"p": W, "h": arr(S, Y), "y": Y, "b": O}
goal = at(p, Y, h)
tau = lam(W, lambda w: at(w, Y, h))


def pair(t, z):
    return gen(lambda a: lam(arr(W, Y, a), lambda k: call(k, t, z)))


product = all_t(lambda a: arr(arr(W, Y, a), a))
fst = lam(product, lambda q: at(q, W, lam(W, lambda w: const(Y, w))))
snd = lam(product, lambda q: at(q, Y, const(W, identity(Y))))


def current(name, term):
    compare(name, term, goal, Y, env, {"Y"})


def base_checks():
    e = lam(Z(O), lambda q: at(q, O, identity(O)))
    d = lam(O, lambda t: gen(lambda a: lam(arr(O, a), lambda k: call(k, t))))
    pure = gen(lambda a: lam(arr(O, a), lambda k: call(k, x)))
    f.check("pure input only", call(d, call(e, pure)), pure, Z(O), ctx={"x": O})
    f.check("open input lost", call(d, call(e, p)), p, Z(O), False, {"p": Z(O)})

    # The actual full step after the open computation rule.
    mapped = lift(S, S, identity(S), p)
    current("identity map", at(mapped, Y, h))
    ktype = lambda a: all_t(lambda t: arr(arr(t, S), arr(t, a), P(t), a))
    enc = gen(lambda a: lam(ktype(a), lambda k:
        at(p, a, lam(S, lambda z: at(k, I, const(I, z), const(I, at(b, a)),
                                      gen(lambda c: const(c, unit)))))))
    handler = gen(lambda t: lam(arr(t, S), lambda j: const(arr(t, Y),
        lam(P(t), lambda q: call(h, call(j, at(q, I, unit)))))))
    current("open Z through H", at(enc, Y, handler))


def result_case(pass_on):
    # Two occurrences returning A and one occurrence consuming it.
    # The private result W carries the entire source.
    e = gen(lambda a: lam(arr(W, a), lambda k: lam(arr(a, a), lambda g:
        call(g, call(k, p)) if pass_on else call(k, p))))
    name = "used" if pass_on else "unused"
    current(name + " old tail", call(tau, at(e, W, identity(W), identity(W))))
    r = ("T", "R")
    u0, u1, v = (("v", a) for a in ("u0", "u1", "v"))
    symbolic = at(e, r, u0, lam(r, lambda a: call(u1, call(v, a))))
    ctx = env | {"u0": arr(W, r), "u1": arr(W, r), "v": arr(r, W)}
    ensure(f.infer(symbolic, {"Y", "R"}, ctx) == r, "symbolic result")
    used = []
    out = reduce_pair(symbolic, {("v", "u0"), ("v", "u1")}, used)
    ensure(out == call(u1 if pass_on else u0, p), "head")
    ensure(used == ([("v", "u0")] if pass_on else []), "edges")
    current(name + " stripped", call(tau, out[2]))
    send = lam(W, lambda w: pair(w, call(tau, w)))
    hide = lam(W, lambda w: pair(w, y))
    args = {"R": product, "u0": hide if pass_on else send,
            "u1": send if pass_on else hide, "v": fst}
    current(name + " replay", call(snd, replace(symbolic, args)))
    small = replace(symbolic, {"R": Y, "u0": tau, "u1": const(W, y),
                               "v": const(Y, at(b, W))})
    if pass_on:
        changed("dropping a used relay", small, goal, Y, env, {"Y"})
    else:
        current("mixed operand eliminated", small)
    # Changing the arguments beyond the prescribed transport can succeed.
    current(name + " independent shortcut", at(e, Y, tau, identity(Y)))

def internal_case():
    # E p at Y,B=S,id,h has the form p[Y] (lambda s. h (id s)).
    e = gen(lambda a: gen(lambda c: lam(arr(S, c), lambda k:
        lam(arr(c, a), lambda l: at(p, a, lam(S, lambda t: call(l, call(k, t))))))))
    c, u, v = ("T", "C"), ("v", "u"), ("v", "v")
    term = at(at(e, Y), c, u, lam(c, lambda t: call(h, call(v, t))))
    types = env | {"u": arr(S, c), "v": arr(c, S)}
    ensure(f.infer(term, {"C", "Y"}, types) == Y, "private relay")
    used = []
    current("internal relay", reduce_pair(term, {("v", "u")}, used))
    ensure(used == [("v", "u")], "internal edge")
    current("internal original", replace(term, {"C": S, "u": identity(S),
                                                "v": identity(S)}))
    changed("internal omission", replace(term, {"C": Y, "u": const(S, y),
            "v": const(Y, at(b, S))}), goal, Y, env, {"Y"})
    current("move handler", at(at(e, Y), Y, h, identity(Y)))
    ensure(depth(arr(c, Y)) == (0, 0) and depth(arr(S, Y)) == (1, 2),
           "private rank")


def endpoints():
    # One operand is used twice in the same domain. The first endpoint drops out.
    e = gen(lambda a: gen(lambda c: lam(arr(W, c), lambda k: lam(arr(c, c, a),
        lambda l: call(l, call(k, p), call(k, p))))))
    c = ("T", "C")
    u, v0, v1 = (("v", z) for z in ("u", "v0", "v1"))
    old = const(W, tau)
    term = at(at(e, Y), c, u, lam(c, lambda i: lam(c, lambda j:
        call(old, call(v0, i), call(v1, j)))))
    types = env | {"u": arr(W, c), "v0": arr(c, W), "v1": arr(c, W)}
    ensure(f.infer(term, {"C", "Y"}, types) == Y, "sibling relay")
    used = []
    current("recorded endpoint", reduce_pair(term, {("v0", "u"), ("v1", "u")}, used))
    ensure(used == [("v1", "u")], "only selected projection is forced")
    middle = const(Y, call(old, at(b, W)))
    ensure(alpha(f.infer(middle, {"Y"}, env)) == alpha(arr(Y, W, Y)), "S*")
    current("erasing sibling", at(at(e, Y), W, identity(W), const(W, call(middle, y))))
    bad = const(W, const(W, call(middle, y, at(b, W))))
    changed("erasing selected", at(at(e, Y), W, identity(W), bad), goal, Y, env, {"Y"})


def layers():
    # Finite Z layers on O, retracted into a single Church type.
    t = all_t(lambda a: arr(arr(O, a), arr(Z(a), a), a))
    fold = lambda a, z, l, k: at(z, a, l, k)
    lower = lam(Z(O), lambda q: at(q, O, identity(O)))
    source = O
    for n in range(1, 5):
        source = Z(source)

        def encode(i, q, a, l, k, typ):
            if i == 0:
                return call(l, q)
            # The domain of the first slot of the Z continuation.
            inner = typ[2][1][1]
            m = lam(inner, lambda z: encode(i - 1, z, a, l, k, inner))
            return call(k, lift(inner, a, m, q))

        enc = gen(lambda a: lam(arr(O, a), lambda l: lam(arr(Z(a), a),
            lambda k: encode(n, p, a, l, k, source))))
        # Pick the (n-1)th projection using an n+1-register Church tuple.
        ts = [O]
        for _ in range(n):
            ts.append(Z(ts[-1]))
        reg = all_t(lambda a: arr(arr(*ts, a), a))

        def tuple_of(vals):
            return gen(lambda a: lam(arr(*ts, a), lambda k: call(k, *vals)))

        def get(z, i):
            def handler(j, xs):
                if j == len(ts):
                    return xs[i]
                return lam(ts[j], lambda a: handler(j + 1, xs + [a]))
            return at(z, ts[i], handler(0, []))

        leaf = lam(O, lambda z: tuple_of([z] + [at(z, a) for a in ts[1:]]))

        def step(q):
            vals = [lift(reg, ts[i], lam(reg, lambda z: get(z, i)), q)
                    for i in range(n)]
            return tuple_of([call(lower, vals[0]), *vals])

        decoded = get(fold(reg, enc, leaf, lam(Z(reg), step)), n)
        ensure(alpha(f.infer(enc, set(), {"p": source})) == alpha(t), "Church type")
        f.check("finite layer " + str(n), decoded, p, source, ctx={"p": source})


if __name__ == "__main__":
    base_checks()
    result_case(False)
    result_case(True)
    internal_case()
    endpoints()
    layers()
    print("checks", f.checks, "cached contractions", f.steps)
