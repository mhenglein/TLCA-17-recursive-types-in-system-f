"""Test the scope equation on open iterators. Python 3.11+, no packages."""
from spines import (H, P, all_t, alpha, arr, at, call, const, ensure, f, gen,
                    identity, lam, long, readers, spine)

Y, k, p = ("T", "Y"), ("v", "k"), ("v", "p")
I, unit = all_t(lambda z: arr(z, z)), gen(identity)


def close(ctx, tail, term=True):
    for binder in reversed(ctx):
        if term:
            tail = (*binder, tail)
        elif binder[0] == "gen":
            tail = ("all", binder[1], tail)
        else:
            tail = arr(binder[2], tail)
    return tail


def use(t, args):
    for op, u in args:
        t = (op, t, u)
    return t


def params(ctx):
    for op, i, *_ in ctx:
        yield ("at", ("T", i)) if op == "gen" else ("app", ("v", i))


def replace(t, ks, values):
    for i, u in enumerate(ks):
        t = f.sub(t, u[1], ("v", "tmp" + str(i)))
    for i, v in enumerate(values):
        t = f.sub(t, "tmp" + str(i), v)
    return t


def same(t, u):
    return alpha(f.nf(t)) == alpha(f.nf(u))


def visit(t, fn, ctx=()):
    """Walk the visible tree only. fn can add or skip scope arguments."""
    if t[0] in ("gen", "lam"):
        return (*t[:-1], visit(t[-1], fn, ctx + (t[:-1],)))
    h, args = spine(t)
    new, rest = fn(ctx, h, args)
    return use(new, ((op, visit(u, fn, ctx) if op == "app" else u) for op, u in rest))


def check_scope(name, terms, expected, first=0, levels=0):
    D, K, T, C, run = terms
    # On these controls the step has the last two fields (recursion, payload).
    env = {"k": K(Y), "p": D(T)}
    op = at(run, Y, k)
    inp = call(C, p)
    fn = long(op, arr(T, Y), env)
    ensure(same(op, fn), name + " expansion")
    ensure(same(call(op, inp), at(k, T, op, p)), name + " open iteration")
    names, scopes, patterns = [], [], []

    def add(ctx, hd, args):
        if hd != k:
            return hd, args
        ensure([a[0] for a in args] == ["at", "app", "app"], "unsaturated step")
        v = args[0][1]
        i = len(names)
        var = ("v", "site" + str(i))
        env[var[1]] = close(ctx, arr(arr(v, Y), D(v), Y), False)
        names.append(var)
        scopes.append(ctx)
        patterns.append(v)
        return use(var, params(ctx)), args[1:]

    decorated = visit(fn, add)

    def typed(t, ty):
        ensure(alpha(f.infer(t, {"Y"}, env)) == alpha(ty), name + " typing")

    typed(decorated, arr(T, Y))
    erase = [close(ctx, at(k, v)) for ctx, v in zip(scopes, patterns)]
    ensure(same(replace(decorated, names, erase), op), name + " erasure")
    left = call(decorated, inp)
    typed(left, Y)
    hd, args = spine(long(left, Y, env))
    ensure(hd == names[first], name + " outer source")
    rho, rec, data = args[:-2], args[-2][1], args[-1][1]
    ensure(len(rho) == len(scopes[first]) and same(data, p), name + " head")
    ensure(same(rho[0][1], inp), name + " outer input")
    sources, psi = [], []

    def extract(ctx, head, elims):
        if head not in names:
            return head, elims
        i = len(psi)
        j = names.index(head)
        ensure(len(elims) == len(scopes[j]) + 2, "scope length")
        ensure(same(elims[0][1], inp), name + " input in update")
        shifted = close(ctx, use(head, elims[:-2]))
        typed(shifted, env[names[i][1]])
        psi.append(shifted)
        sources.append(j)
        return head, elims[-2:]

    visit(rec, extract)
    ensure(sources == expected and len(sources) == len(names), name + " sources")
    shifted = replace(decorated, names, psi)
    typed(shifted, arr(T, Y))
    ensure(same(shifted, rec), name + " simultaneous update")
    rhs = call(use(hd, rho), shifted, p)
    typed(rhs, Y)
    ensure(same(left, rhs), name + " scope equation")
    # Also test the open equations on the payload terms alone. A constant
    # step makes every update on the step vector reduce to the same constants.
    y0 = ("v", "y0")
    env["y0"] = Y
    zeros = [close(ctx, const(arr(v, Y), const(D(v), y0)))
             for ctx, v in zip(scopes, patterns)]
    payload = []
    original_ctx = []

    def save(ctx, head, args):
        if head in names:
            payload.append(close(ctx, replace(args[-1][1], names, zeros)))
            original_ctx.append(ctx)
            return head, args[-2:]
        return head, args

    visit(decorated, save)
    ensure(original_ctx == scopes, "site indexing")
    head_q = replace(use(payload[first], rho), names, zeros)
    typed(head_q, D(T))
    ensure(same(head_q, p), name + " current payload")
    for i, j in enumerate(sources):
        ensure(same(replace(psi[i], names, zeros), zeros[i]), name + " constant step")
        proj = psi[i]
        ctx = []
        while proj[0] in ("gen", "lam"):
            ctx.append(proj[:-1])
            proj = proj[-1]
        base, args = spine(proj)
        ensure(base == names[j], "original site")
        up = close(ctx, replace(use(payload[j], args), names, zeros))
        typed(up, close(scopes[i], D(patterns[i]), False))
        ensure(same(up, payload[i]), name + " update preserves the payload expression")
    f.passed(name, "head", first, "recursive sources", sources,
             "leading type forms", [v[0] for v in patterns])

    if not levels:
        return
    # Look up the actual data at the identity. Recompute the number of leading
    # applications of the free function on each independently formed term.
    env["depth"] = arr(Y, Y)
    h = ("v", "depth")
    pick = [close(ctx, lam(arr(v, Y), lambda r: lam(P(v), lambda q:
        call(h, call(r, at(q, I, unit)))))) for ctx, v in zip(scopes, patterns)]
    observe = replace(decorated, names, pick)
    typed(observe, arr(T, Y))
    heights = []
    source = p
    for i in range(levels + 1):
        t = call(observe, call(C, source))
        typed(t, Y)
        n = 0
        red = f.nf(t)
        while red[0] == "app" and red[1] == h:
            n += 1
            red = red[2]
        heights.append(n)
        if i:
            ensure(same(t, call(h, prev)), name + " decrease")
        prev = t
        source = gen(lambda z: const(z, call(C, source)))
    ensure(heights == list(range(1, levels + 2)), name + " lengths")
    f.passed(name, "leading depths", heights)


def K(a):
    return all_t(lambda x: arr(arr(x, a), P(x), a))


def swap():
    T = all_t(lambda a: arr(K(a), K(a), a))
    C = lam(P(T), lambda q: gen(lambda a: lam(K(a), lambda b: lam(K(a), lambda c:
        at(b, T, lam(T, lambda z: at(z, a, c, b)), q)))))
    run = gen(lambda y: lam(K(y), lambda g: lam(T, lambda t: at(t, y, g, g))))
    return P, K, T, C, run


def copy():
    def small(a):
        return arr(arr(I, a), P(I), a)

    T = all_t(lambda a: arr(K(a), small(a), a))
    C = lam(P(T), lambda q: gen(lambda a: lam(K(a), lambda b: const(small(a),
        at(b, T, lam(T, lambda z: at(z, a, b, at(b, I))), q)))))
    run = gen(lambda y: lam(K(y), lambda g: lam(T, lambda t: at(t, y, g, at(g, I)))))
    return P, K, T, C, run


def proper():
    def V(x):
        return arr(I, x)

    def step(a):
        return all_t(lambda z: arr(arr(V(z), a), P(V(z)), a))

    M = all_t(lambda a: arr(step(a), a))
    T = V(M)
    C = lam(P(T), lambda q: lam(I, lambda i: gen(lambda a: lam(step(a), lambda b:
        at(b, M, lam(T, lambda z: at(call(z, i), a, b)), q)))))
    run = gen(lambda y: lam(K(y), lambda g: lam(T, lambda t:
        at(call(t, unit), y, gen(lambda z: at(g, V(z)))))))
    return P, K, T, C, run


def harder():
    def step(a):
        return all_t(lambda x: arr(arr(x, a), H(x), a))

    T = all_t(lambda a: arr(step(a), a))
    C = lam(H(T), lambda q: gen(lambda a: lam(step(a), lambda b:
        at(b, T, lam(T, lambda z: at(z, a, b)), q))))
    run = gen(lambda y: lam(step(y), lambda g: lam(T, lambda t: at(t, y, g))))
    return H, step, T, C, run


if __name__ == "__main__":
    check_scope("H iteration", harder(), [0])
    check_scope("swap", swap(), [1, 0], levels=5)
    check_scope("copy", copy(), [0, 0], levels=5)
    check_scope("proper", proper(), [0], levels=5)
    for joint in (True, False):
        check_scope("Joint" if joint else "Binary", readers(joint), [0])
    print("checks", f.checks, "cached contractions", f.steps)
