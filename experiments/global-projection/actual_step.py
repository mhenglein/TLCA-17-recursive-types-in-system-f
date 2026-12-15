"""Open iteration controls and pruning tests for global-actual-step.md."""
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure, f,
                    gen, identity, lam, long, readers, spine)
from typed_lists import D, N, Z, nil, zero


Y = ("T", "Y")
g, y, p, rho, t = [("v", s) for s in ("g", "y", "p", "rho", "t")]


def E(x):
    return D(Z(x))


def K(a):
    return all_t(lambda x: arr(arr(x, a), E(x), a))


def default(a, k):
    return at(k, O, lam(O, lambda z: at(z, a)), nil(Z(O)))


def some(tpe, v):
    return const(N, gen(lambda a: const(a, lam(arr(tpe, a), lambda k: call(k, v)))))


def eq(a, b):
    return alpha(f.nf(a)) == alpha(f.nf(b))


def merge(terms):
    """Use the first binder names, erasing at the first dummy in any tree."""
    if y in terms:
        return y
    hd = terms[0]
    op = hd[0]
    if op in ("v", "T", "all", "arr"):
        ensure(all(alpha(hd) == alpha(u) for u in terms), "different fixed node")
        return hd
    ensure(all(u[0] == op for u in terms), "shape")
    if op in ("gen", "lam"):
        if op == "lam":
            ensure(all(alpha(hd[2]) == alpha(u[2]) for u in terms), "annotation")
        v = ("v" if op == "lam" else "T", hd[1])
        return (*hd[:-1], merge([f.sub(u[-1], u[1], v) for u in terms]))
    return (op, merge([u[1] for u in terms]), merge([u[2] for u in terms]))


def experiment(swap):
    name = "cycle" if swap else "transient"
    carrier = all_t(lambda a: arr(K(a), a, a, a))
    actual = lam(carrier, lambda z: at(z, Y, g, default(Y, g), default(Y, g)))
    point = gen(lambda a: lam(K(a), lambda h: const(a, const(a, default(a, h)))))

    def ctor(v, a, h, b, c):
        u, w = (c, b) if swap else (default(a, h), c)
        return at(h, carrier, lam(carrier, lambda z: at(z, a, h, u, w)), v)

    c = lam(E(carrier), lambda v: gen(lambda a: lam(K(a), lambda h:
        lam(a, lambda b: lam(a, lambda u: ctor(v, a, h, b, u))))))
    q = some(carrier, point)
    m = gen(lambda a: lam(K(a), lambda h: gen(lambda x: const(arr(x, carrier),
        lam(arr(x, a), lambda r: lam(D(x), lambda v: lam(carrier, lambda z:
            at(z, a, h, at(call(v, zero), a, default(a, h), r), default(a, h)))))))))
    first = at(at(m, Y, g), carrier, identity(carrier), rho, q)
    env = {"g": K(Y), "y": Y, "p": E(carrier), "rho": arr(carrier, Y)}
    goal = arr(carrier, Y)

    compare(name + " fixed program", f.sub(first, "rho", actual), actual, goal, env, {"Y"})
    compare(name + " actual iterator", call(actual, call(c, p)),
            at(g, carrier, actual, p), Y, env, {"Y"})

    def next_program(v):
        hd, args = spine(f.nf(call(v, call(c, p))))
        ensure(hd == g and [op for op, _ in args] == ["at", "app", "app"], name)
        ensure(alpha(args[0][1]) == alpha(carrier) and args[-1][1] == p, name)
        return args[1][1]

    live = first
    for _ in range(3):
        live = next_program(live)
        ensure(eq(f.sub(live, "rho", actual), actual), name + " restore")
    f.passed(name + " open successive heads")
    history = []
    seen = {}
    probe = f.sub(first, "rho", const(carrier, y))
    for _ in range(5):
        tree = long(probe, goal, env)
        key = alpha(tree)
        if key in seen:
            break
        seen[key] = len(history)
        history.append(tree)
        probe = next_program(probe)
    else:
        raise ValueError("UNKNOWN, no repeated term in 5 steps")
    start = seen[key]
    ensure((start, len(history)) == ((0, 2) if swap else (1, 2)), "wrong period")
    cycle = merge(history[start:])
    compare(name + " recovered open law", call(cycle, call(c, p)),
            at(g, carrier, cycle, p), Y, env, {"Y"})
    all_time = merge(history)
    ensure(eq(next_program(all_time), all_time) == swap, "transient test")
    ensure(eq(f.sub(cycle, "y", default(Y, g)), actual), "closed dummy")
    f.passed(name + " transient and closing tests")


def control(joint):
    name = "Joint" if joint else "Binary"
    body, step, u, constructor, run, _ = readers(joint, terms_only=True)
    r = at(run, Y, g)
    env = {"g": step(Y), "rho": arr(u, Y), "t": u, "p": body(u)}
    method = gen(lambda x: const(arr(x, u), lam(arr(x, Y), lambda fn:
        lam(D(x), lambda v: lam(u, lambda s:
            at(call(v, zero), Y, call(r, s), fn))))))
    use = at(method, u, identity(u), rho)
    fixed = call(use, nil(u))
    compare(name + " fixed reader", fixed, r, arr(u, Y), env, {"Y"})
    compare(name + " fixed open step", call(fixed, call(constructor, p)),
            at(g, u, fixed, p), Y, env, {"Y"})
    # Deliberately allow q to vary with the current input.
    varied = call(use, some(u, t), t)
    compare(name + " changed input", varied, call(rho, t), Y, env, {"Y"})
    compare(name + " restoration", f.sub(varied, "rho", r), call(r, t), Y, env, {"Y"})


def cooperation():
    """Two full-interface methods, with an actual iterator as the final target."""
    carrier = all_t(lambda b: arr(K(b), b, b, b))
    method = lambda b: all_t(lambda x: arr(arr(x, carrier), arr(x, b), D(x), b))
    base = gen(lambda a: lam(K(a), lambda h: const(a, const(a, default(a, h)))))

    def inner(a, h, j, s, x):
        return at(call(j, x), a, h, call(s, x), call(s, x))

    def produce(use_first):
        def feed(a, h, x, j, s, q):
            fn = s if use_first else lam(x, lambda u: inner(a, h, j, s, u))
            return at(call(q, zero), a, default(a, h), fn)

        return gen(lambda a: lam(K(a), lambda h: gen(lambda x:
            lam(arr(x, carrier), lambda j: lam(arr(x, a), lambda s:
                lam(D(x), lambda q: feed(a, h, x, j, s, q)))))))

    def fallback(a, k):
        return at(k, O, lam(O, lambda v: at(v, carrier)),
                  lam(O, lambda v: at(v, a)), nil(O))

    def context(a, h1, h2, arg):
        send = lambda v: at(h2, carrier, identity(carrier),
                             const(carrier, fallback(a, h1)), some(carrier, v))
        return at(h1, carrier, identity(carrier), lam(carrier, send), some(carrier, arg))

    F = gen(lambda a: lam(method(a), lambda h1: lam(method(a), lambda h2:
        lam(carrier, lambda x: context(a, h1, h2, x)))))
    c = lam(E(carrier), lambda v: gen(lambda a: lam(K(a), lambda h:
        lam(a, lambda b: lam(a, lambda d:
            at(h, carrier, lam(carrier, lambda x: at(x, a, h, d, b)), v))))))
    L1, L2 = produce(True), produce(False)
    one, two = at(L1, Y, g), at(L2, Y, g)
    whole = at(F, Y, one, two)
    inp = call(c, p)
    env = {"g": K(Y), "y": Y, "p": E(carrier), "rho": arr(carrier, Y)}
    compare("two methods on free t", whole, lam(carrier, lambda x:
        at(x, Y, g, default(Y, g), default(Y, g))), arr(carrier, Y), env, {"Y"})
    compare("two methods on constructor", call(whole, inp), at(g, carrier, whole, p),
            Y, env, {"Y"})

    def run(m, u, k, q):
        return at(m, u, identity(u), k, q)

    marked_first = run(one, carrier, rho, some(carrier, inp))
    compare("first method returns through its argument", marked_first, call(rho, inp),
            Y, env, {"Y"})
    J, g0, bridge = ("T", "J"), ("v", "g0"), ("v", "bridge")
    earlier = at(L1, J, g0)
    return_through = const(carrier, call(bridge, fallback(J, earlier)))
    colored = run(two, carrier, return_through, some(carrier, inp))
    mark = call(bridge, default(J, g0))
    colored_rec = lam(carrier, lambda x: at(x, Y, g, mark, mark))
    extra = {"bridge": arr(J, Y), "g0": K(J)}
    compare("second method after answer separation", colored,
            at(g, carrier, colored_rec, p), Y, env | extra, {"Y", "J"})
    merged = f.sub(f.sub(f.sub(colored, "J", Y), "bridge", identity(Y)), "g0", g)
    compare("recover both cooperating methods", merged,
            call(whole, inp), Y, env, {"Y"})

    erased = run(two, carrier, const(carrier, y), some(carrier, inp))
    kept = lam(carrier, lambda x: at(x, Y, g, y, y))
    compare("retain only second method", erased, at(g, carrier, kept, p), Y, env, {"Y"})
    compare("open law after deletion", call(kept, inp), at(g, carrier, kept, p), Y, env, {"Y"})

    # Here the outside head has to survive erasure of the bridge itself.
    other = at(one, J, const(J, base), bridge, some(J, default(J, g0)))
    compare("intervening bridge", other, mark, Y, env | extra, {"Y", "J"})
    stripped = f.sub(f.sub(other, "J", Y), "bridge", identity(Y))
    compare("outside head remains outside", stripped, default(Y, g0), Y,
            env | {"g0": K(Y)}, {"Y"})
    ensure(spine(f.nf(stripped))[0] == g0, "wrong supplying call")
    f.passed("wrong supplying call excluded")


if __name__ == "__main__":
    cooperation()
    experiment(True)
    experiment(False)
    control(True)
    control(False)
    print(f.checks, "checks,", f.steps, "contractions")
