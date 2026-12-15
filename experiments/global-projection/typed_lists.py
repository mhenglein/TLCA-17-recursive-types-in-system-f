"""Open βη probes for global-typed-lists.md, using the existing syntax checker."""
from spines import (f, alpha, arr, at, call, gen, all_t, lam, const, identity,
                    compare, ensure, readers, spine)


def Q(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), b, a))


def H(a):
    return arr(Q(a), a)


N = all_t(lambda a: arr(H(a), a))
three = all_t(lambda a: arr(a, a, a, a))


def tag(i):
    return gen(lambda a: lam(a, lambda x: lam(a, lambda y:
        lam(a, lambda z: (x, y, z)[i]))))


def package(a, body):
    return gen(lambda b: lam(arr(b, a), lambda u: lam(arr(a, b), lambda v:
        lam(b, lambda c: body(b, u, v, c)))))


def lift(a, b, u, v, q):
    return package(a, lambda d, i, j, c: call(u, at(q, d,
        lam(d, lambda x: call(v, call(i, x))),
        lam(b, lambda x: call(j, call(u, x))), c)))


zero = gen(lambda a: lam(H(a), lambda h:
    call(h, package(a, lambda b, u, v, c: call(u, c)))))


def increment(n, a, h):
    body = package(a, lambda b, u, v, c: call(u, at(n, b,
        lam(Q(b), lambda q: call(v, call(h, lift(a, b, u, v, q)))))))
    return call(h, package(a, lambda b, u, v, c: call(u, call(v, call(h, body)))))


succ = lam(N, lambda n: gen(lambda a: lam(H(a), lambda h: increment(n, a, h))))


def predecessor(n, a, k):
    w = arr(three, a)
    dup = lam(a, lambda x: const(three, x))
    proj = lambda i: lam(w, lambda v: call(v, tag(i)))

    def handle(p):
        route = lambda i: call(at(p, a, dup, proj(i+1), at(n, a, k)), tag(i))
        return lam(three, lambda s: at(s, a, route(0), route(1),
            call(k, lift(a, w, proj(2), dup, p))))

    return call(at(n, w, lam(Q(w), handle)), tag(0))


pred = lam(N, lambda n: gen(lambda a: lam(H(a), lambda k: predecessor(n, a, k))))
choose = gen(lambda r: lam(r, lambda c: lam(arr(N, r), lambda l:
    lam(N, lambda n: at(n, r, lam(Q(r), lambda q:
        at(q, r, identity(r), const(r, call(l, call(pred, n))), c)))))))


def option(x):
    return all_t(lambda a: arr(a, arr(x, a), a))


def D(x):
    return arr(N, option(x))


def nil(x):
    return const(N, gen(lambda a: lam(a, lambda z: const(arr(x, a), z))))


def push(x, v, t):
    some = gen(lambda a: const(a, lam(arr(x, a), lambda k: call(k, v))))
    return at(choose, option(x), some, t)


def shift(n, k):
    for _ in range(k):
        n = call(succ, n)
    return n


def drop(x, v, k):
    return lam(N, lambda n: call(v, shift(n, k)))


def prefix(x, values, p):
    for u in reversed(values):
        p = push(x, u, p)
    return p


def compilation():
    x, y, p = ("T", "X"), ("T", "Y"), ("v", "p")
    z, k = ("v", "z"), ("v", "k")
    values = [("v", i) for i in ["u", "v", "w"]]
    env = {"p": D(x), "z": y, "k": arr(x, y)} | {i: x for _, i in values}
    pref = prefix(x, values, p)
    compare("drop three", drop(x, pref, 3), p, D(x), env, {"X", "Y"})
    for i, u in enumerate(values):
        test = at(call(pref, shift(zero, i)), y, z, k)
        compare("reserved slot " + str(i), test, call(k, u), y, env, {"X", "Y"})

    # Test the step projection equation before using the hypothetical open law.
    def step(a, b):
        return all_t(lambda t: arr(arr(t, a), arr(t, b), D(t), b))
    g, r = ("v", "g"), ("v", "r")
    change = gen(lambda t: lam(arr(t, x), lambda j: lam(arr(t, y), lambda rec:
        lam(D(t), lambda q: at(g, t, j, rec, drop(t, q, 3))))))
    compare("actual recursive field", at(change, x, identity(x), r, pref),
            at(g, x, identity(x), r, p), y,
            env | {"r": arr(x, y), "g": step(x, y)}, {"X", "Y"})


def pressure(joint):
    name = "Joint" if joint else "Binary"
    body, step, carrier, constructor, iterator, _ = readers(joint, terms_only=True)
    y, p, k = ("T", "Y"), ("v", "p"), ("v", "k")
    env = {"p": body(carrier), "k": step(y)}
    r = at(iterator, y, k)
    target = at(k, carrier, r, p)
    t = ("v", "t")
    head, items = spine(f.nf(call(r, t)))
    ensure(head == t and all("t" not in f.free(v) for _, v in items), name)
    fixed = call(constructor, p)
    for op, v in items:
        fixed = at(fixed, v) if op == "at" else call(fixed, v)
    compare(name + " fixed iterator list", fixed, target, y, env, {"Y"})

    # The two different uses of p give the same result after merging.
    # Separating head and list shows which supplies it.
    other = ("v", "other")
    env["other"] = body(carrier)
    compare(name + " change head", f.sub(fixed, "p", other),
            at(k, carrier, r, other), y, env, {"Y"})
    direct = at(call(constructor, other), y, const(Q_reader(body, step, y), target))
    compare(name + " change head in constant list", direct, target, y, env, {"Y"})
    ensure(alpha(f.nf(direct)) != alpha(f.nf(f.sub(fixed, "p", other))), name)


def Q_reader(body, step, a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b),
                               arr(body(b), arr(step(b), b), b), a))


if __name__ == "__main__":
    compilation()
    pressure(True)
    pressure(False)
    print(f.checks, "checks,", f.steps, "contractions")
