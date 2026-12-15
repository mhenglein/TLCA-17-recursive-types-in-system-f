"""Open controls for directed descent at nested mixed choices. Python 3.11+."""
from cps import Z, changed
from dependence import distinct, small
from fresh_result import signs
from interfaces import top
from mixed import profile
from specialization import I, b, pure
from spines import (Bool, O, all_t, alpha, arr, at, call, compare, const,
                    ensure, f, gen, lam, readers)


def F(x):
    return all_t(lambda a: arr(arr(x, a, a), a))


G = all_t(lambda r: arr(all_t(lambda x: arr(F(x), r)), r))
Y = ("T", "Y")
h, z, p = (("v", x) for x in ("h", "z", "p"))


def admissible(t):
    def go(u, n):
        vs = set()
        args = top(u)
        while u[0] != "T":
            if u[0] == "all":
                vs.add(u[1])
            u = u[2]
        for x in vs:
            if len(set().union(*(signs(a, x) for a in args))) == 2:
                if n % 2 or any(-1 in signs(c, x) for a in args for c in top(a)):
                    return False
        return all(go(a, n+1) for a in args)
    return go(distinct(t), 0)


def independent(t):
    uses = []

    def walk(u, n, scope):
        if u[0] == "T":
            start, ds = scope[u[1]]
            if n > start:
                ds.add(n-start)
        elif u[0] == "arr":
            walk(u[1], n+1, scope)
            walk(u[2], n, scope)
        else:
            uses.append((n, set()))
            walk(u[2], n, scope | {u[1]: uses[-1]})

    walk(t, 0, {})
    for n, ds in uses:
        if any(d % 2 for d in ds) and any(d % 2 == 0 for d in ds):
            if n % 2 or any(d % 2 and d > 1 for d in ds):
                return False
    return True


def cycle():
    # Excessively generous rule: insert the whole leading layer at X under G.
    w = G
    for i in range(8):
        t = F(w)
        ensure(admissible(t) and profile(t) == ([0, 4+2*i], True), "shape")
        part = top(top(t)[0])[0]
        for _ in range(i):
            part = top(top(part)[0])[0]
        ensure(alpha(part) == alpha(G), "closed block")
        k = top(part)[0]
        x = k[1]
        v = top(k)[0]
        next_w = all_t(lambda r: arr(arr(w, O, r), r))
        ensure(alpha(f.sub(v, x, next_w)) == alpha(F(next_w)), "cycle of choices")
        ensure(signs(v, x) == {1}, "one-sided transfer")
        w = next_w


def nested():
    # A real split with the smaller source I and target F(G).
    def packet(a):
        return gen(lambda r: lam(all_t(lambda x: arr(F(x), r)), lambda hnd:
            at(hnd, O, gen(lambda w: lam(arr(O, w, w), lambda l:
                at(a, w, call(l, b, at(b, w))))))))

    def project(v):
        return at(v, I, gen(lambda x: lam(F(x), lambda u: gen(lambda r:
            lam(r, lambda y: at(u, r, const(x, const(r, y))))))))

    e = gen(lambda a: lam(arr(G, a, a), lambda k: at(p, a,
        lam(I, lambda t: call(k, packet(t), at(b, a))))))
    env = {"b": O, "p": Z(I), "h": arr(I, Y)}
    ensure(alpha(f.infer(e, set(), {"b": O, "p": Z(I)})) == alpha(F(G)), "encoding")
    k = lam(G, lambda v: const(Y, call(h, project(v))))
    compare("nested smaller source", at(e, Y, k), at(p, Y, h), Y, env, {"Y"})
    bad = const(G, const(Y, call(h, project(at(b, G)))))
    changed("drop hidden value", at(e, Y, bad), at(p, Y, h), Y, env, {"Y"})


def marked():
    # Compute one head step at a time, counting the indicated type redexes.
    def cost(t, labels):
        stack, used = [], 0
        for _ in range(200):
            op = t[0]
            if op in ("at", "app"):
                stack.append(t[2])
                t = t[1]
            elif op in ("gen", "lam"):
                used += op == "gen" and t[1] in labels
                t = f.sub(t[-1], t[1], stack.pop())
            else:
                ensure(t == h and len(stack) == 1, "head")
                return used
        raise RuntimeError("inconclusive head test")

    env = {"b": O, "h": arr(Bool, Y), "z": Bool}
    target = call(h, z)
    # W is a record. A terminal change moves its tail into the argument.
    # A nonterminal change and a mixed transfer are checked separately.
    value = pure(Bool, z)
    first = gen(lambda x: lam(x, lambda u: u))
    w = Z(Bool)
    old = at(at(first, w, value), Y, h)
    moved = at(first, Y, at(value, Y, h))
    labels = {first[1], value[1]}
    for name, t in (("terminal", old), ("tail moved", moved)):
        compare(name, t, target, Y, env, {"Y"})
        ensure(cost(t, labels) == 2, "before consuming moved head")
    ensure(cost(at(value, Y, h), labels) == 1, "after consuming moved head")
    ensure(cost(target, labels) == 0, "after second change")

    for w in (Y, Z(Bool)):
        test = gen(lambda q: lam(arr(q, Y), lambda g: call(g, at(b, q))))
        k = const(w, target)
        orig = at(test, w, k)
        new = at(test, O, lam(O, lambda _: call(k, at(b, w))))
        compare("one sign", orig, target, Y, env, {"Y"})
        compare("supply O", new, target, Y, env, {"Y"})

    # A genuine two-direction transfer cannot use the same shortcut.
    test = gen(lambda q: lam(arr(q, Y), lambda k: lam(q, lambda a: call(k, a))))
    w = Z(Bool)
    k = lam(w, lambda r: at(r, Y, h))
    compare("both signs", at(test, w, k, value), target, Y, env, {"Y"})
    altered = at(test, O, const(O, call(k, at(b, w))), b)
    changed("both constant maps", altered, target, Y, env, {"Y"})


def sizes():
    total = accepted = extra = 0
    for n in range(2, 13):
        for t in small(n):
            yes = admissible(t)
            ensure(yes == independent(t), ("directed", t))
            total += 1
            accepted += yes
            extra += yes and profile(t)[1]
            if total % 3000 == 0:
                f.free.cache_clear()
    print("total, admitted, outside preceding class", total, accepted, extra)


if __name__ == "__main__":
    cycle()
    nested()
    marked()
    for joint in (True, False):
        readers(joint)
    sizes()
    print("checks", f.checks, "cached contractions", f.steps)
