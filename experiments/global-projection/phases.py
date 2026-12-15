"""Two times of use at a public argument. Python 3.11+, no dependencies."""
from cps import Z, changed
from dependence import distinct, small
from fresh_result import signs
from interfaces import top
from mixed import profile
from nesting import F, G, admissible
from residual import T as packet_target
from specialization import I, b, unit
from spines import (O, all_t, alpha, arr, at, call, compare, ensure, f, gen,
                    identity, lam, readers)

Y = ("T", "Y")
p, h, z = (("v", key) for key in ("p", "h", "z"))


def double(t):
    op, a, *rest = t
    if op == "T":
        return t
    body = double(rest[0])
    if op == "all":
        return "all", a, body
    d = double(a)
    return arr(d, d, body)


def permitted(t):
    def go(u):
        ds = top(u)
        while u[0] != "T":
            if u[0] == "all":
                x = u[1]
                if (any(-1 in signs(a, x) for a in ds)
                        and any(-1 in signs(v, x) for a in ds for v in top(a))):
                    return False
            u = u[2]
        return all(go(d) for d in ds)
    return go(distinct(t))


def alternative(t):
    uses = []

    def walk(u, n, scope):
        if u[0] == "T":
            start, ds = scope[u[1]]
            ds.add(n-start)
        elif u[0] == "arr":
            walk(u[1], n+1, scope)
            walk(u[2], n, scope)
        else:
            uses.append((n, set()))
            walk(u[2], n, scope | {u[1]: uses[-1]})

    walk(t, 0, {})
    return not any(any(d >= 2 and not d % 2 for d in ds)
                   and any(d >= 3 and d % 2 for d in ds) for _, ds in uses)


def split_time():
    s = all_t(lambda a: arr(I, a, a))
    t = all_t(lambda a: arr(arr(s, s, a), a))
    # One call r[B], with B=Y at the first visit and fresh at the second.
    w = gen(lambda a: lam(I, lambda r: lam(a, lambda x: at(r, a, x))))
    e = gen(lambda a: lam(arr(s, s, a), lambda k: at(p, a,
        lam(s, lambda j: call(k, w, j)))))

    def eta(v):
        return gen(lambda a: lam(I, lambda r: lam(a, lambda x:
            at(z, a, gen(lambda c: lam(c, lambda y: at(v, c, r, y))), x))))

    def arg(v, j):
        return f.sub(eta(v), "z", j)

    d = lam(s, lambda v: lam(s, lambda j: at(v, Y, unit, call(h, arg(v, j)))))
    env = {"p": Z(s), "h": arr(s, Y)}
    ensure(alpha(f.infer(e, set(), {"p": Z(s)})) == alpha(t), "sender")
    compare("original two visits", at(e, Y, d), at(p, Y, h), Y, env, {"Y"})

    i2, s2 = double(I), double(s)
    before = gen(lambda a: lam(i2, lambda r: lam(i2, lambda _:
        lam(a, lambda x: lam(a, lambda __: at(at(r, I, unit, unit), a, x))))))
    after = gen(lambda a: lam(i2, lambda _: lam(i2, lambda r:
        lam(a, lambda x: lam(a, lambda y: at(r, a, x, y))))))
    select = gen(lambda a: lam(a, lambda x: lam(a, lambda _: x)))

    def dup(r):
        return gen(lambda a: lam(a, lambda _: lam(a, lambda y: at(r, a, y))))

    # A single fresh time-1 slot must pass through to the external r.
    def residual(v):
        return gen(lambda a: lam(I, lambda r: lam(a, lambda x:
            at(z, a, gen(lambda c: lam(c, lambda y:
                at(v, c, dup(r), dup(r), y, y))), x))))

    for label, op in (("separate", after), ("same early choice", before)):
        ensure(alpha(f.infer(op, set(), {})) == alpha(s2), label)
        later = residual(op)
        early = at(before, I, select, select, unit, unit)
        combined = at(early, Y, call(h, later))
        test = compare if label == "separate" else changed
        test(label, combined, call(h, z), Y, {"h": arr(s, Y), "z": s}, {"Y"})
        test(label + " cut", later, z, s, {"z": s}, set())


def mixed_choice():
    # At the negative mixed binder Q the original private choice is bare P.
    s = arr(I, I)
    ktype = lambda a: all_t(lambda q: arr(arr(I, q), arr(q, I), a))
    t = all_t(lambda a: all_t(lambda c:
        arr(arr(I, c), arr(c, I), ktype(a), a)))
    ensure(permitted(t), "immediate uses")

    def send(j, c, g, u, k, mode):
        if mode == "bare":
            return at(k, c, g, lam(c, lambda q: call(j, call(u, q))))
        # Keep the stored I field. The Q callback need not keep P.
        save = lam(I, lambda a: gen(lambda v: lam(arr(I, v), lambda l: call(l, a))))
        take = lam(Z(I), lambda q: at(q, I, lam(I, lambda a:
            call(j, call(u, call(g, a))))))
        return at(k, Z(I), save if mode == "record" else at(b, arr(I, Z(I))), take)

    for mode in ("bare", "record", "drop"):
        e = gen(lambda a: gen(lambda c: lam(arr(I, c), lambda g: lam(arr(c, I), lambda u:
            lam(ktype(a), lambda k: at(p, a, lam(s, lambda j: send(j, c, g, u, k, mode))))))))
        d = gen(lambda q: lam(arr(I, q), lambda l: lam(arr(q, I), lambda r:
            call(h, lam(I, lambda x: call(r, call(l, x)))))))
        env = {"p": Z(s), "h": arr(s, Y), "b": O}
        ensure(alpha(f.infer(e, set(), {"p": Z(s), "b": O})) == alpha(t), mode)
        (changed if mode == "drop" else compare)(
            "mixed " + mode, at(at(e, Y), I, identity(I), identity(I), d),
            at(p, Y, h), Y, env, {"Y"})


def sizes():
    total = accepted = extra = 0
    for n in range(2, 13):
        for t in small(n):
            ok = permitted(t)
            ensure(ok == alternative(t), ("class", t))
            if n <= 10:
                ensure(ok == alternative(double(t)), "expansion")
            total += 1
            accepted += ok
            if ok and not admissible(t) and profile(t)[1]:
                extra += 1
            if total % 3000 == 0:
                f.free.cache_clear()
    print("total, meeting condition, beyond both earlier classes", total, accepted, extra)
    for t in (F(G), packet_target):
        ensure(permitted(t) and alternative(double(t)), "nested/packet")
    # Both directions, one of them deep.
    bad = all_t(lambda x: arr(arr(arr(x, O), O), arr(x, O), x))
    ensure(not permitted(bad) and not alternative(double(bad)), "outside")


if __name__ == "__main__":
    split_time()
    mixed_choice()
    for joint in (True, False):
        reader = readers(joint)[2]
        print("reader meets condition", permitted(reader))
    sizes()
    print("checks", f.checks, "cached contractions", f.steps)
