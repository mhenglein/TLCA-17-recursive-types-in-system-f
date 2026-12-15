"""Consumer products at a mixed negative position. Python 3.11+."""
from cps import Z, changed
from dependence import distinct, small
from fresh_result import signs
from interfaces import top
from phases import permitted
from specialization import I, b, pure, unit
from spines import (Bool, O, all_t, alpha, arr, at, call, compare, const,
                    ensure, f, gen, identity, lam, readers)

Y = ("T", "Y")
p, h, z = (("v", name) for name in ("p", "h", "z"))


def check_split(s, fields, w, terms, consume, label):
    handler = lambda a: all_t(lambda x: arr(*fields(x), a))
    t = all_t(lambda a: arr(handler(a), a))
    e = gen(lambda a: lam(handler(a), lambda k:
        at(p, a, lam(s, lambda v: at(k, w, *terms(v))))))

    def params(x, rest, args):
        if not rest:
            return call(h, consume(x, *args))
        return lam(rest[0], lambda u: params(x, rest[1:], args + [u]))

    d = gen(lambda x: params(x, fields(x), []))
    ensure(alpha(f.infer(e, set(), {"p": Z(s), "b": O})) == alpha(t), "sender")
    compare(label, at(e, Y, d), at(p, Y, h), Y,
            {"p": Z(s), "b": O, "h": arr(s, Y)}, {"Y"})
    return t


def failures():
    s = arr(O, I)
    check_split(s, lambda x: [arr(x, x), arr(x, s)], s,
                lambda v: [const(s, v), identity(s)],
                lambda x, r, t: lam(O, lambda y: call(t, call(r, at(y, x)), y)),
                "consumer after ignored input")


def both():
    # One handler tests its first argument on the true choice alone.
    s = I
    send = lambda v: lam(s, lambda x: lam(Bool, lambda c: at(c, s, x, v)))

    def use(x, a, r1, r2):
        strong = at(a, s, lam(x, lambda u: call(r1, u, f.true)))
        return at(strong, s, call(r2, at(b, x), f.false))

    t = check_split(s, lambda x: [Z(x), arr(x, Bool, s)], I,
                    lambda v: [pure(I, unit), send(v)],
                    lambda x, a, r: use(x, a, r, r), "both uses")
    ensure(rule(t) and not permitted(t), "deep transfer")
    orig = send(z)
    strict = lam(I, lambda u: at(u, arr(Bool, I), call(orig, u)))
    ignore = const(I, call(orig, at(b, I)))
    env = {"b": O, "z": s}
    for name, a, c in (("specialize", strict, ignore),
                       ("force both", strict, strict), ("ignore both", ignore, ignore)):
        test = compare if name == "specialize" else changed
        test(name, use(I, pure(I, unit), a, c), z, s, env, set())

    # Product of one entry Bool→I. The two possible origins of z can be
    # separated; only the reduced consumer on the second call needs z.
    q = Z(arr(Bool, I))
    u = pure(q, pure(arr(Bool, I), call(strict, unit)))
    read = lam(q, lambda a: at(a, arr(Bool, I), identity(arr(Bool, I))))
    compare("use product", use(q, u, read, const(q, call(orig, at(b, I)))),
            z, I, env)
    compare("keep reduced consumer", use(q, f.sub(u, "z", unit), read,
            const(q, call(orig, at(b, I)))), z, I, env)
    changed("drop reduced consumer", use(q, u, read,
            const(q, call(send(unit), at(b, I)))), z, I, env, set())


def layers():
    s = Bool
    w = Z(s)
    t = check_split(s, lambda x: [Z(x), arr(x, x), arr(x, s)], w,
                    lambda v: [pure(w, pure(s, v)), identity(w),
                               lam(w, lambda v: at(v, s, identity(s)))],
                    lambda x, a, r, i: at(a, s, lam(x, lambda v: call(i, call(r, v)))),
                    "two strict consumers")
    ensure(rule(t) and not permitted(t), "two direct inputs in separate fields")

    def prod(a):
        return all_t(lambda y: arr(arr(a, s, y), y))

    def pair(a, v, j):
        return gen(lambda y: lam(arr(a, s, y), lambda k: call(k, v, j)))

    def left(a, value):
        return at(value, a, lam(a, lambda u: const(s, u)))

    def right(a, value):
        return at(value, s, const(a, identity(s)))

    q = [O]
    enc = [b]
    for n in range(1, 5):
        q.append(prod(q[-1]))
        enc.append(pair(q[n-1], enc[n-1], z))

        def raise_to(j, v):
            if j == 1:
                return at(b, q[1])
            ty = q[j-2]
            return pair(q[j-1], raise_to(j-1, left(ty, v)), right(ty, v))

        field = pure(q[n], enc[n])
        result = at(field, s, lam(q[n], lambda v:
            right(q[n-1], raise_to(n, left(q[n-1], v)))))
        (compare if n >= 2 else changed)(
            "budget " + str(n), result, z, s, {"b": O, "z": s}, set())

def rule(t):
    def go(u, sign):
        local = set()
        args = top(u)
        while u[0] != "T":
            if u[0] == "all":
                local.add(u[1])
            u = u[2]
        inputs = [v for a in args for v in top(a)]
        mixed = {x for x in local if len(set().union(*(signs(a, x) for a in args))) == 2}
        if sign == 1:
            if any(-1 in signs(v, x) for v in inputs for x in mixed):
                return False
        else:
            if any(sum(v[0] == "T" and v[1] in mixed for v in top(a)) > 1 for a in args):
                return False
            if any(v[0] != "T" and 1 in signs(v, x) for v in inputs for x in mixed):
                return False
        return all(go(d, -sign) for d in args)
    return go(distinct(t), 1)


def direct(t):
    data = []
    serial = 0

    def walk(u, path, scope):
        nonlocal serial
        if u[0] == "T":
            n, seen = scope[u[1]]
            if len(path) > n:
                seen.append((len(path)-n, path[n][0], path[-1][1]))
        elif u[0] == "arr":
            serial += 1
            walk(u[1], path + ((serial, u[1][0] == 'T'),), scope)
            walk(u[2], path, scope)
        else:
            data.append((len(path), []))
            walk(u[2], path, scope | {u[1]: data[-1]})

    walk(t, (), {})
    used = set()
    for n, paths in data:
        if len({d % 2 for d, _, _ in paths}) < 2:
            continue
        for d, j, atom in paths:
            if n % 2:
                if not d % 2:
                    if d != 2 or not atom or j in used:
                        return False
                    used.add(j)
            elif d % 2 and d > 1:
                return False
    return True


def shapes():
    total = yes = added = 0
    for n in range(2, 13):
        for t in small(n):
            ok = rule(t)
            ensure(ok == direct(t), ("rule", t))
            total += 1
            yes += ok
            added += ok and not permitted(t)
            if total % 2000 == 0:
                f.free.cache_clear()
    print("cases, meet rule, new over immediate", total, yes, added)
    for j in (True, False):
        t = readers(j)[2]
        print("reader meets both conditions", rule(t))
    negative = all_t(lambda a: arr(all_t(lambda x: arr(Z(x), arr(x, x, a), a)), a))
    ensure(not rule(negative) and not direct(negative), "two in one")


if __name__ == "__main__":
    failures()
    both()
    layers()
    shapes()
    print("checks", f.checks, "cached contractions", f.steps)
