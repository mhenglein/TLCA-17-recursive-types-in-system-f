"""Open checks of finite unfolding, one handler with an arbitrary mixed field."""
from dependence import depth
from spines import (Bool, H, O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers, spine)

q, y = ("T", "Q"), ("T", "Y")
u, v, k, b = (("v", s) for s in ("u", "v", "k", "b"))


def transport(name, t, a, c, up, down, x):
    """t[a] to t[c]. The recursive arrow call exchanges both the maps and types."""
    if name not in f.free(t):
        return x
    op, *fields = t
    if op == "T":
        return call(up, x)
    arg, result = fields
    if op == "arr":
        return lam(f.sub(arg, name, c), lambda z:
            transport(name, result, a, c, up, down,
                      call(x, transport(name, arg, c, a, down, up, z))))
    return gen(lambda z: transport(name, f.sub(result, arg, z), a, c, up, down, at(x, z)))


def normalize(t, handler, move, use, trace):
    """One leftmost outermost reduction at a time. Count only the two new rules."""
    def step(z):
        if z[0] == "v":
            return None
        if z[0] in ("lam", "gen"):
            s = step(z[-1])
            return (*z[:-1], s) if s is not None else None
        op, h, arg = z
        if (op, h[0]) in (("app", "lam"), ("at", "gen")):
            return f.sub(h[-1], h[1], arg)
        if h == v and arg[0] == "app":
            if arg[1] == k:
                trace.append("node")
                return call(handler, move(q, use, v, u, arg[2]))
            if arg[1] == u:
                trace.append("leaf")
                return arg[2]
        s = step(h)
        if s is not None:
            return op, s, arg
        if op == "app":
            s = step(arg)
            if s is not None:
                return op, h, s
        return None

    for _ in range(5000):
        reduced = step(t)
        if reduced is None:
            return t
        t = reduced
    raise TimeoutError("symbolic reduction unknown")


def run(name, t, z, w, handler, tail, target, typ, env, expected, shortage=False):
    # t = forall A.(field(A) -> A) -> A
    _, index, body = t
    template = body[1][1]

    def field(a):
        return f.sub(template, index, a)

    def move(a, c, forward, backward, x):
        return transport(index, template, a, c, forward, backward, x)

    ctx = {"Y"}
    env = env | {"b": O}
    compare(name + " original", call(tail, at(z, w, handler)), target, typ, env, ctx)
    old = call(tail, call(v, at(z, q, k)))
    types = env | {"v": arr(q, w), "u": arr(w, q), "k": arr(field(q), q)}
    ensure(alpha(f.infer(old, ctx | {"Q"}, types)) == alpha(typ), "symbolic typing")
    trace = []
    result = normalize(old, handler, move, w, trace)
    compare(name + " symbolic", result, target, typ, env, ctx)
    print(name, trace)
    ensure(trace == expected, name + " trace")

    def replay(n, leaf):
        def layer(base):
            return all_t(lambda a: arr(arr(w, a), arr(field(base), a), a)
                         if leaf else arr(arr(field(base), a), a))

        def cases(t0, a, left, right):
            return at(t0, a, left, right) if leaf else at(t0, a, right)

        def node(base):
            return lam(field(base), lambda x: gen(lambda a: const(arr(w, a),
                lam(arr(field(base), a), lambda c: call(c, x))) if leaf else
                lam(arr(field(base), a), lambda c: call(c, x))))

        def inject(base):
            return lam(w, lambda x: gen(lambda a: lam(arr(w, a), lambda l:
                const(arr(field(base), a), call(l, x)))))

        p = w if leaf else O
        vn = identity(w) if leaf else const(p, at(b, w))
        dn = lam(layer(p), lambda r: cases(r, p, identity(w), const(field(p), at(b, p))))
        en = inject(p) if leaf else const(p, at(b, layer(p)))
        un = identity(w) if leaf else const(w, at(b, p))
        for _ in range(n):
            nxt = layer(p)
            new_v = lam(nxt, lambda r: cases(r, w, identity(w), lam(field(p), lambda x:
                call(handler, move(p, w, vn, un, x)))))
            new_d = lam(layer(nxt), lambda r: cases(r, nxt, inject(p),
                lam(field(nxt), lambda x: call(node(p), move(nxt, p, dn, en, x)))))
            new_e = lam(nxt, lambda r: cases(r, layer(nxt), inject(nxt),
                const(field(p), at(b, layer(nxt)))))
            new_u = inject(p) if leaf else const(w, at(b, nxt))
            p, vn, dn, en, un = nxt, new_v, new_d, new_e, new_u
        kn = lam(field(p), lambda x: call(dn, call(node(p), x)))
        return call(tail, call(vn, at(z, p, kn)))

    n = trace.count("node")
    leaf = "leaf" in trace
    compare(name + " replay", replay(n, leaf), target, typ, env, ctx)
    if shortage or leaf:
        bad = replay(n, False) if leaf else replay(n-1, False)
        ensure(alpha(f.infer(bad, ctx, env)) == alpha(typ), "negative control typing")
        ensure(alpha(f.nf(bad)) != alpha(f.nf(target)), name + " omission")
        f.passed(name, "distinct when omitting " + ("leaf" if leaf else "layer"))

def controller():
    s = H(O)
    w = all_t(lambda a: arr(arr(s, a), a))
    p, h = ("v", "p"), ("v", "h")
    env = {"p": w, "h": arr(s, y)}
    # A field constant in A.
    t = all_t(lambda a: arr(arr(w, a), a))
    z = gen(lambda a: lam(arr(w, a), lambda c: call(c, p)))
    tail = lam(w, lambda r: at(r, y, h))
    run("positive", t, z, w, identity(w), tail, at(p, y, h), y, env, ["node"], True)
    run("answer atom", t, z, y, tail, identity(y), at(p, y, h), y, env, ["node"], True)

    # The handler calls the supplied transformer on a private value.
    def g(a):
        return arr(arr(w, a), a)

    # g contains A both positively and negatively.
    t = all_t(lambda a: arr(arr(g(a), a), a))
    z = gen(lambda a: lam(arr(g(a), a), lambda c:
        call(c, lam(arr(w, a), lambda m: call(m, p)))))
    handler = lam(g(w), lambda r: call(r, identity(w)))
    run("mixed", t, z, w, handler, tail, at(p, y, h), y, env, ["node", "leaf"])


def selector(joint):
    _, _, t, make, _, decode = readers(joint, terms_only=True)
    c, h, t0 = ("v", "c"), ("v", "h"), ("v", "t0")
    z = ("v", "z")
    src = gen(lambda a: const(a, z)) if joint else const(Bool, z)
    r = call(decode, t0)
    opened = at(r, Bool, c) if joint else call(r, c)
    hd, args = spine(f.head(at(opened, y, h)))
    ensure(hd == t0 and [op for op, _ in args] == ["at", "app", "app"], "observer")
    w, handler, last = [a for op, a in args]
    env = {"z": t, "c": Bool, "h": f.sub(t[2][1], t[1], y)}
    name = "Joint" if joint else "Binary"
    run(name, t, call(make, src), w, handler, lam(w, lambda r: call(r, last)),
        at(z, y, h), y, env, ["node", "leaf", "node", "leaf", "leaf", "leaf"])


def simultaneous():
    """Two handler results, impredicative fields and an interleaved negative slot."""
    s = H(O)
    w = all_t(lambda a: arr(arr(s, a), a))
    p, h = ("v", "p"), ("v", "h")
    env = {"p": w, "h": arr(s, y), "b": O}

    def K(a, c):
        return all_t(lambda x: arr(arr(x, c), x, a))

    def D(a):
        return all_t(lambda x: arr(a, x, x))

    def layer(c):
        return all_t(lambda a: arr(K(a, c), a))

    def node(c):
        return gen(lambda x: lam(arr(x, c), lambda j: lam(x, lambda t:
            gen(lambda a: lam(K(a, c), lambda g: at(g, x, j, t))))))

    a1, b1 = layer(O), layer(w)
    a2, b2 = layer(b1), layer(w)

    def make(a, d, k1, k2):
        step = lam(w, lambda r: at(k2, w, identity(w), r))
        return at(d, a, at(k1, w, step, p), at(k1, w, step, p))

    e = gen(lambda a: lam(D(a), lambda d: gen(lambda c:
        lam(K(a, c), lambda g: lam(K(c, w), lambda l: make(a, d, g, l))))))
    select = gen(lambda x: lam(arr(x, w), lambda j: lam(x, lambda t: call(j, t))))
    skip = gen(lambda x: const(w, identity(x)))
    tail = lam(w, lambda r: at(r, y, h))
    compare("two results original", call(tail, at(at(e, w, skip), w, select, select)),
            at(p, y, h), y, env, {"Y"})

    def evaluate(a, c, value):
        return lam(layer(c), lambda z: at(z, a, gen(lambda x:
            lam(arr(x, c), lambda j: lam(x, lambda t: call(value, call(j, t)))))))

    def replay(a, c, down, val):
        # c is P_n,B and down maps it to P_(n-1),B.
        ka = gen(lambda x: lam(arr(x, c), lambda j: lam(x, lambda t:
            at(node(down[0]), x, lam(x, lambda r: call(down[1], call(j, r))), t))))
        transported = gen(lambda x: lam(a, lambda r: at(skip, x, call(val, r))))
        return call(tail, call(val, at(at(e, a, transported), c, ka, node(w))))

    vb = evaluate(w, w, identity(w))
    va = evaluate(w, b1, vb)
    lowered = lam(b2, lambda z: at(z, b1, node(w)))
    compare("two results replay", replay(a2, b2, (b1, lowered), va),
            at(p, y, h), y, env, {"Y"})
    short = replay(a1, b1, (O, const(b1, b)), evaluate(w, O, const(O, at(b, w))))
    ensure(f.infer(short, {"Y"}, env) == y, "one level typing")
    ensure(alpha(f.nf(short)) != alpha(f.nf(at(p, y, h))), "one level omission")
    f.passed("two results", "one layer too short")


def ranks():
    for attached in (True, False):
        t = all_t(lambda a: arr(all_t(lambda x:
            arr(arr(x, a), H(x if attached else O), a)), a))
        pair = depth(t), depth(t[2][1])
        print("attached" if attached else "detached", pair)
        ensure(pair == (((4, 3), (3, 2)) if attached else ((2, 1), (1, 2))),
               "depth check")


if __name__ == "__main__":
    ranks()
    simultaneous()
    controller()
    selector(True)
    selector(False)
    print("checks", f.checks, "cached contractions", f.steps)
