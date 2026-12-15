"""Relative heights and the open hidden-field equations. Python 3.11+."""
from absorption import P, X, package, shape
from cps import Z, changed, lift, reduce_pair
from dependence import F, small
from relative import relative
from specialization import I
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)


def anchored(builder):
    depths = []
    for _, parents, _ in relative(builder):
        depths.append(1 + max((depths[i] for i in parents), default=0))
    return max(depths, default=0)


def tests():
    count = [0] * 4

    def check(w, first, second):
        h1 = anchored(lambda x: w(x, P))
        h2 = anchored(lambda p: w(X, p))
        left = anchored(lambda p: package(lambda x: w(x, p)))
        ensure(left == (max(1 + h1, h2) if second else 0), "hidden height")
        right = anchored(lambda x: w(x, F(3, O)))
        ensure(right == h1, "closed insertion")
        if second:
            ensure(left > right, "strict inequality")
        if not first:
            ensure(right == 0, "vacuous field index")
        return left, right

    for n in range(1, 9):
        for t in small(n, (X, P)):
            first = "X" in f.free(t)
            second = "P" in f.free(t)
            count[2 * first + second] += 1
            check(lambda x, p: f.sub(f.sub(t, "X", x), "P", p), first, second)
    print("neither, second, first, both", count)
    print("previous rank example", check(shape, True, True))


def scheme():
    # The two fields are P and P -> U. This decoder needs both, even with one copy of z.
    u = package(lambda x: x)
    handler = lambda a: all_t(lambda p: arr(p, arr(p, u), a))
    t = all_t(lambda a: arr(handler(a), a))
    p, z, h, b, w = (("v", name) for name in ("p", "z", "h", "b", "w"))
    y = ("T", "Y")
    env = {"z": u, "b": O, "p": Z(u), "w": t, "h": arr(u, y)}
    d = gen(lambda s: lam(s, lambda x: lam(arr(s, u), lambda m: call(m, x))))
    pure = gen(lambda a: lam(arr(u, a), lambda k: call(k, z)))
    encode = lambda r: gen(lambda a: lam(handler(a), lambda k:
        at(r, a, lam(u, lambda v: at(k, u, v, identity(u))))))
    observe = lambda v: at(v, y, gen(lambda s: lam(s, lambda x:
        lam(arr(s, u), lambda m: call(h, at(d, s, x, m))))))
    ensure(alpha(f.infer(encode(p), set(), {"p": Z(u)})) == alpha(t), "encoder")
    ensure(alpha(f.infer(d, set(), {})) == alpha(handler(u)), "decoder")
    compare("open fields", at(d, u, z, identity(u)), z, u, env, {"Y"})
    compare("open continuation", observe(encode(p)), at(p, y, h), y, env, {"Y"})
    compare("pure at Y", observe(encode(pure)), call(h, z), y, env, {"Y"})
    compare("pure at U", at(encode(pure), u, d), z, u, env, {"Y"})
    changed("drop the payload", at(d, u, at(b, u), identity(u)), z, u, env, {"Y"})
    changed("drop the function", at(d, u, z, const(u, at(b, u))), z, u, env, {"Y"})
    pack = gen(lambda s: lam(s, lambda x: lam(arr(s, u), lambda m:
        gen(lambda a: lam(handler(a), lambda k: at(k, s, x, m))))))
    changed("repack an arbitrary package", at(w, t, pack), w, t, env, {"Y"})


def joint_fields():
    u = Z(I)
    v, h, z, b, w = (("v", name) for name in ("v", "h", "z", "b", "w"))
    env = {"z": u, "b": O, "v": arr(P, I), "h": arr(I, P), "w": arr(I, I)}
    # Two required fields, even though the second has no z.
    compare("connected", lift(I, I, identity(I), z), z, u, env, {"P"})
    marked = lift(P, I, v, lift(I, P, h, z))
    ensure(alpha(f.infer(marked, {"P"}, env)) == alpha(u), "marked")
    steps = []
    result = reduce_pair(marked, {("v", "h")}, steps)
    ensure(steps == [("v", "h")], steps)
    compare("joint cancellation", result, z, u, env, {"P"})
    first = gen(lambda a: lam(a, lambda x: at(z, a, const(I, x))))
    second = gen(lambda a: lam(arr(P, a), lambda k: at(first, a, call(k, at(b, P)))))
    compare("factor first", second, lift(I, P, const(I, at(b, P)), z), Z(P), env, {"P"})
    compare("factor second", const(P, call(w, at(b, I))),
            lam(P, lambda x: call(w, call(const(P, at(b, I)), x))),
            arr(P, I), env, {"P"})
    changed("default first", lift(I, I, const(I, at(b, I)), z), z, u, env, {"P"})


if __name__ == "__main__":
    tests()
    scheme()
    joint_fields()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
