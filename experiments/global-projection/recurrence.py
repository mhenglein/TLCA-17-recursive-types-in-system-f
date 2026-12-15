"""A fixed pair gives all successive open heads but fails at the leaf."""
from cps import Z, changed, lift
from deep import rule
from specialization import I, b, pure, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers, spine)


def handler(r):
    return all_t(lambda a: arr(arr(a, Z(a)), a, r))


N = all_t(lambda r: arr(handler(r), r))
W = Z(N)
p = ("v", "p")
tick = ("v", "tick")


def pack(x, a, y):
    return gen(lambda r: lam(handler(r), lambda k: at(k, x, a, y)))


d = lam(N, lambda u: at(u, W, gen(lambda x: lam(arr(x, Z(x)), lambda a:
    lam(x, lambda v: lift(x, N, lam(x, lambda y: pack(x, a, y)), call(a, v)))))))


def encoder(mark):
    # Signal every invocation of the originally supplied step on its state.
    return lam(W, lambda x: pack(W, lam(W, lambda u:
        lift(N, W, d, call(tick, u) if mark else u)), x))


e = encoder(False)
j = lam(N, lambda x: call(e, call(d, x)))


def times(r, u):
    for _ in range(r):
        u = call(j, u)
    return u


def mapped(n, r, ts, u):
    if n == 0:
        return times(r, u)
    a = ts[n-1]
    return lift(a, a, lam(a, lambda v: mapped(n-1, r, ts, v)), u)


def iterates(n, ts, mark=False):
    def enc(m, u):
        if not m:
            return u
        a = ts[m-1]
        return call(encoder(mark and m == n),
                    lift(a, N, lam(a, lambda y: enc(m-1, y)), u))

    def dec(m, u):
        if not m:
            return u
        a = ts[m-1]
        return lift(N, a, lam(N, lambda y: dec(m-1, y)), call(d, u))

    return enc(n, p), lambda u: dec(n, u)


def prefix(n, u):
    """Direct head traversal under the fresh binders without eta shortening."""
    times_seen = []
    expected = p

    def expose(t, clock):
        for _ in range(500):
            hd, args = spine(f.head(t))
            if hd != tick:
                return hd, args
            times_seen.append(clock)
            ensure(args[0][0] == "app", "mark")
            t = args[0][1]
            for op, a in args[1:]:
                t = (op, t, a)
        raise TimeoutError("marker traversal UNKNOWN")

    for i in range(n):
        a = ("T", next(f.ids))
        g = ("v", next(f.ids))
        hd, args = expose(at(u, a, g), 2*i)
        ensure(hd == expected and len(args) == 2 and args[0] == ("at", a), "state head")
        expected = ("v", next(f.ids))
        hd, args = expose(call(args[1][1], expected), 2*i+1)
        ensure(hd == g and len(args) == 1, "observer head")
        u = args[0][1]
    if n:
        r, k = ("T", next(f.ids)), ("v", next(f.ids))
        hd, _ = expose(at(u, r, k), 2*n)
        ensure(hd == k and hd != expected, "failure on open base")
    ensure(times_seen == list(range(0, 2*n, 2)), times_seen)
    print("outer step at", times_seen, "rebuild" if n else "base")


def check():
    ensure(rule(N), "consumer exclusion applies")
    for u, t in [(d, arr(N, W)), (e, arr(W, N)), (j, arr(N, N))]:
        ensure(alpha(f.infer(u, set(), {})) == alpha(t), "closed typing")
    ts = [N]
    for _ in range(7):
        ts.append(Z(ts[-1]))
    for n, t in enumerate(ts):
        env = {"p": t}
        v, use = iterates(n, ts)
        for k in (0, 1, 3):
            lhs = use(times(k, v))
            rhs = mapped(n, n+k, ts, p)
            compare("n=%s k=%s" % (n, k), lhs, rhs, t, env)
        if n:
            changed("open leaf " + str(n), use(v), p, t, env, set())
        marked, run = iterates(n, ts, True)
        u = run(marked)
        ensure(alpha(f.infer(u, set(), env | {"tick": arr(W, W)})) == alpha(t), "marked")
        prefix(n, u)
    data = []
    for x, v in ((I, unit), (arr(I, I), identity(I))):
        alt = pack(x, lam(x, lambda y: pure(x, y)), v)
        compare("pure state", call(d, alt), pure(N, alt), W, {})
        data.append(pack(x, const(x, gen(lambda a: const(arr(x, a), at(b, a)))), v))
    env = {"b": O}
    changed("two packages", *data, N, env, set())
    compare("same observation", *(call(d, x) for x in data), W, env)
    compare("same reconstruction", *(call(j, x) for x in data), N, env)


def collisions():
    for r in range(1, 7):
        x = all_t(lambda a: arr(*([a]*(r+2))))

        def proj(a, i, args=()):
            if len(args) == r+1:
                return args[i]
            return lam(a, lambda v: proj(a, i, args+(v,)))

        vs = [gen(lambda a: proj(a, i)) for i in range(r+1)]
        a = lam(x, lambda y: pure(x, at(y, x, vs[0], *vs[:-1])))
        pair = [pack(x, a, vs[i]) for i in (r-1, r)]
        changed("before loss " + str(r), *(times(r-1, u) for u in pair),
                N, {}, set())
        compare("after loss " + str(r), *(times(r, u) for u in pair), N, {})


if __name__ == "__main__":
    check()
    collisions()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
