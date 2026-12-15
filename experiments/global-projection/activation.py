"""Regression for a small image activating a group, Python 3.11+, no packages."""
from cps import Z, lift
from dependence import small
from relative import ranks
from spines import arr, call, compare, ensure, f, identity, lam

X, L = ("T", "X"), ("T", "L")
x = ("v", "x")


def check():
    w = arr(arr(X, X), X)
    up = lam(X, lambda a: lam(arr(X, X), lambda _: a))
    down = lam(w, lambda r: call(r, identity(X)))
    ensure(ranks(lambda a: f.sub(w, "X", a)) == (0, 0), "low image")
    for neg in (False, True):
        def host(a):
            return arr(Z(a), X) if neg else Z(a)

        typ = host(X)
        if neg:
            h = lam(Z(w), lambda z: call(x, lift(w, X, down, z)))
            t = lam(Z(X), lambda y: call(h, lift(X, w, up, y)))
        else:
            h = lift(X, w, up, x)
            t = lift(w, X, down, h)
        compare("negative" if neg else "positive", t, x, typ, {"x": typ}, {"X"})
        ensure(ranks(lambda a: f.sub(host(L), "X", a)) == (0, 0), "no direct source")
        ensure(ranks(host) == ((0, 1) if neg else (1, 0)), "host from L")
        ensure(ranks(lambda a: f.sub(host(w), "X", a)) == ranks(host), "active")


def signs(t, s=1):
    if t[0] == "T":
        return {s} if t == L else set()
    if t[0] == "arr":
        return signs(t[1], -s) | signs(t[2], s)
    return signs(t[2], s)


def graft():
    # Test the exact decomposition on a host with only L free.
    images = []
    for n in range(1, 6):
        for t in small(n, (X,)):
            images.append((t, ranks(lambda a: f.sub(t, "X", a))))
    count, newly = 0, 0
    for n in range(1, 8):
        for host in small(n, (L,)):
            old = ranks(lambda a: f.sub(host, "L", a))
            occ = signs(host)
            for t, pair in images:
                paths = [old if "X" in f.free(t) else (0, 0)]
                paths.extend(pair if s == 1 else pair[::-1] for s in occ)
                result = tuple(map(max, zip(*paths)))
                actual = ranks(lambda a: f.sub(host, "L", f.sub(t, "X", a)))
                ensure(actual == result, (host, t))
                newly += max(actual) > max(pair) == 0
                count += 1
    print("grafts", count, "active from rank zero", newly)


if __name__ == "__main__":
    check()
    graft()
    print("checks", f.checks, "cached contractions", f.steps)
