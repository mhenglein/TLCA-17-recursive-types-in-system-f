"""Checks on the moved cases and the repeated-subdomain test. Python 3.11+."""
from cps import Z, changed
from dependence import distinct, small
from fresh_result import levels, signs
from interfaces import leaf, top
from menu_game import demand, edges
from residual import S as packet_source, T as packet_target
from spines import (Bool, O, all_t, alpha, arr, at, call, compare, ensure,
                    f, gen, identity, lam, readers)


def profile(t):
    """Depths of mixed binders, and failure of one of the two conditions."""
    active, bad = [], []

    def visit(u, n, earlier):
        binders, args = set(), []
        while u[0] != "T":
            op, a, u = u
            if op == "arr":
                args.append(a)
            else:
                binders.add(a)
        here = False
        for x in binders:
            if len(set().union(*(signs(d, x) for d in args))) == 2:
                active.append(n)
                here = True
                if earlier or any(-1 in signs(c, x) for d in args for c in top(d)):
                    bad.append(n)
        for d in args:
            visit(d, n+1, here or earlier)

    visit(distinct(t), 0, False)
    return sorted(active), bool(bad)


def alternate(t):
    # Record the intervening arrow positions from each binder to its uses.
    table = []
    positions = []

    def walk(u, path, scope):
        if u[0] == "T":
            if u[1] in scope:
                start, ds = scope[u[1]]
                if len(path) > len(start):
                    ds.add(len(path)-len(start))
        elif u[0] == "arr":
            positions.append(None)
            walk(u[1], path+(len(positions),), scope)
            walk(u[2], path, scope)
        else:
            entry = (path, set())
            table.append(entry)
            walk(u[2], path, scope | {u[1]: entry})

    walk(t, (), {})
    active = [(p, ds) for p, ds in table if {d % 2 for d in ds} == {0, 1}]
    deep = any(d > 1 and d % 2 for p, ds in active for d in ds)
    nested = any(len(p) < len(q) and q[:len(p)] == p
                 for p, _ in active for q, _ in active)
    return sorted(len(p) for p, _ in active), deep or nested


def mixed(t):
    return len(profile(t)[0])


def domains(t):
    for outer in top(t):
        for inner in top(outer):
            yield inner
            yield from domains(inner)


def arrows(t):
    if t[0] == "T":
        return 0
    return arrows(t[2]) + (1 + arrows(t[1]) if t[0] == "arr" else 0)


def fill(v):
    for x in f.free(v):
        v = f.sub(v, x, O)
    return v


def count():
    plain = total = admissible = parts = 0
    boundary = {}
    for n in range(2, 13):
        for t in small(n):
            total += 1
            active, bad = profile(t)
            ensure((active, bad) == alternate(t), ("mixed", t))
            plain += not active
            if not bad:
                admissible += 1
                for v in domains(t):
                    actual = fill(v)
                    after, failure = profile(actual)
                    ensure(not failure, "hereditary")
                    if active:
                        ensure(max(after, default=-1) < max(active), "depth loss")
                    else:
                        ensure(not after and arrows(actual) < arrows(t), "arrow loss")
                    parts += 1
            if active and levels(t) == (3, 3) and demand(t) <= edges(t):
                if any(f.free(v) or levels(v) == (3, 3) for v in domains(t)
                       if v[0] != "T"):
                    boundary[n, bad] = boundary.get((n, bad), 0)+1
                    print("boundary", t)
            if total % 3000 == 0:
                f.free.cache_clear()
                f.sub.cache_clear()
    print("total", total, "no mixed domain uses", plain, "both conditions", admissible,
          "steps at O", parts)
    print("coarse test by size and failure of either condition", boundary)


def C(l):
    return all_t(lambda r: arr(arr(r, l), r, l))


def U(s, x):
    return all_t(lambda l: arr(C(l), arr(x, l), s, l))


def V(s):
    return all_t(lambda x: arr(U(s, x), x))


def K(s, a):
    return arr(arr(V(s), arr(s, a), a), arr(s, a), a)


def repeat(s):
    # One lexical call of v, two visits with distinct continuations.
    t = all_t(lambda a: arr(arr(K(s, a), a), a))
    p, h, y = ("v", "p"), ("v", "h"), ("T", "Y")
    env = {"p": Z(s), "h": arr(s, y)}

    def v(z):
        return gen(lambda x: lam(U(s, x), lambda u:
            at(u, x, gen(lambda r: lam(arr(r, x), lambda g: g)), identity(x), z)))

    def cont(a, z):
        return lam(arr(V(s), arr(s, a), a), lambda w: lam(arr(s, a), lambda g:
            call(w, v(z), lam(s, lambda z1: call(w, v(z1), g)))))

    e = gen(lambda a: lam(arr(K(s, a), a), lambda k:
        at(p, a, lam(s, lambda z: call(k, cont(a, z))))))
    ensure(alpha(f.infer(e, set(), {"p": Z(s)})) == alpha(t), "sender")

    def calc(mode):
        w = Z(s) if mode == "pending" else y

        def deliver(k, a):
            if mode == "pending":
                return gen(lambda q: lam(arr(s, q), lambda o: call(o, a)))
            return call(h if mode == "wrong" else k, a)

        def u(k):
            def layer(l, c, g, a):
                # A different record keeps the supplied s while the outer
                # choice is waiting. Open it before supplying the g argument.
                packet = gen(lambda q: lam(arr(s, q), lambda o: call(o, a)))
                test = lam(Z(s), lambda r: at(r, l, lam(s, lambda z:
                    call(g, deliver(k, z)))))
                return at(c, Z(s), test, packet)

            return gen(lambda l: lam(C(l), lambda c: lam(arr(w, l), lambda g:
                lam(s, lambda a: layer(l, c, g, a)))))

        def use(vv, k):
            body = at(vv, w, u(k))
            return at(body, y, k) if mode == "pending" else body

        return lam(V(s), lambda vv: lam(arr(s, y), lambda k: use(vv, k)))

    m = ("v", "m")
    for mode in ("pending", "moved", "wrong"):
        op = calc(mode)
        g = lam(K(s, y), lambda a: call(a, op, h))
        compare("two visits " + mode, at(e, y, g), at(p, y, h), y, env, {"Y"})
        # Make the second visit observable with an extra neutral map.
        a = ("v", "a")
        redo = call(op, v(a), lam(s, lambda z: call(op, v(call(m, z)), h)))
        (changed if mode == "wrong" else compare)(
            "caller check " + mode, redo, call(h, call(m, a)), y,
            {"h": arr(s, y), "a": s, "m": arr(s, s)}, {"Y"})
    ensure(mixed(V(s)) == mixed(U(s, O)) == 2 + mixed(s), "outer X unmixed")


if __name__ == "__main__":
    repeat(Bool)
    ensure(mixed(packet_target) and not mixed(packet_source), "record example")
    ensure(not mixed(Z(Z(Bool))), "bare answer family")
    for joint in (True, False):
        n = readers(joint)[2]
        ensure(mixed(n) and mixed(leaf(n, "reader")), "mixed controls")
    count()
    print("checks", f.checks, "cached contractions", f.steps)
