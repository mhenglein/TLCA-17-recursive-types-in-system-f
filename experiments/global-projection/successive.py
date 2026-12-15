"""Successive open heads in a fixed finite iterator. Python 3.11+."""
from cps import Z, changed, lift
from specialization import I, pure
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers, spine)

p, alg, leaf = (("v", name) for name in ("p", "alg", "leaf"))
U = all_t(lambda x: arr(arr(I, x), arr(Z(x), x), x))


def depth(t):
    match t:
        case ("T", _):
            return 0
        case ("all", _, a):
            return depth(a)
        case ("arr", a, b):
            return max(1 + depth(a), depth(b))
    raise ValueError(t)


def trace(term, expected, limit=1000):
    """Ignore inert unary markers when reached, computing only the long branch."""
    clock = 0
    visits = []
    external = p
    types = {}
    args = []
    for _ in range(limit):
        if expected[0] == "all":
            a = ("T", next(f.ids))
            args.append(a)
            term = at(term, a)
            expected = f.sub(expected[2], expected[1], a)
        elif expected[0] == "arr":
            v = ("v", next(f.ids))
            args.append(v)
            types[v[1]] = expected[1]
            term = call(term, v)
            expected = expected[2]
        else:
            hd, es = spine(f.head(term))
            if hd in (alg, leaf):
                visits.append((hd[1], clock))
                ensure(es[0][0] == "app", "marked term")
                term = es[0][1]
                for op, u in es[1:]:
                    term = (op, term, u)
                continue
            ensure(hd == external, ("wrong next head", clock))
            ensure(len(es) == len(args), "spine")
            for (op, u), v in zip(es, args):
                if op == "at":
                    ensure(u == v, "type not passed bare")
            clock += 1
            actual = [(u, v) for (op, u), v in zip(es, args) if op == "app"]
            if not actual:
                return visits, clock
            ensure(len(actual) == 1, "unary branch")
            (term, external), = actual
            expected = types[external[1]]
            args = []
    raise TimeoutError("branch UNKNOWN")


def iterator(n):
    ts = [I]
    for _ in range(n + 1):
        ts.append(Z(ts[-1]))
    w = ts[n]

    def encode(a, l, k, i, x):
        if not i:
            return call(l, x)
        m = lam(ts[i-1], lambda y: encode(a, l, k, i-1, y))
        return call(k, lift(ts[i-1], a, m, x))

    sender = gen(lambda a: lam(arr(I, a), lambda l:
        lam(arr(Z(a), a), lambda k: encode(a, l, k, n, p))))
    ensure(alpha(f.infer(sender, set(), {"p": w})) == alpha(U), "encoder")
    bottom = lam(ts[1], lambda a: at(a, I, identity(I)))
    base = identity(I)
    for i in range(n):
        bottom = lam(ts[i+2], lambda x: lift(ts[i+1], ts[i], bottom, x))
        base = lam(I, lambda x: pure(ts[i], call(base, x)))
    recovered = at(sender, w, base, bottom)
    compare("iterator " + str(n), recovered, p, w, {"p": w})
    marked = at(sender, w, lam(I, lambda x: call(leaf, call(base, x))),
                lam(ts[n+1], lambda x: call(alg, call(bottom, x))))
    ensure(alpha(f.infer(marked, set(), {"p": w, "alg": arr(w, w),
                                        "leaf": arr(w, w)})) == alpha(w), "marked")
    visits, count = trace(marked, w)
    want = [("alg", 2*i) for i in range(n)] + [("leaf", 2*n)]
    ensure(visits == want and count == 2*n + 2, (n, visits, count))
    ensure(count <= (depth(U)+1)*max(1, visits[-1][1]) + 1, "age")
    print("heads", count, "root choice at ages", [k for _, k in visits])
    if n == 3:
        broken = at(sender, w, const(I, at(("v", "b"), w)), bottom)
        changed("missing leaf", broken, p, w, {"p": w, "b": O}, set())


if __name__ == "__main__":
    ensure(depth(U) == 4, "public depth")
    for n in range(10):
        iterator(n)
    for joint in (True, False):
        readers(joint)
    print("checks", f.checks, "cached contractions", f.steps)
