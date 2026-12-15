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


def lift(target, m, p):
    return gen(lambda a: lam(alg(target, a), lambda k:
        at(p, a, gen(lambda x: lam(arr(x, f.infer_input) if False else arr(x, target), lambda j:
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
