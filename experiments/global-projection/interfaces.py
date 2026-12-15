"""Finite checks of the public argument game. Python 3.11+, no packages."""
from itertools import product
from cps import Z
from dependence import choices, distinct, small
from relative import ranks
from spines import (Bool, all_t, alpha, arr, at, call, compare, ensure,
                    f, gen, identity, lam, readers)


def top(t):
    args = []
    while t[0] != "T":
        op, x, t = t
        if op == "arr":
            args.append(x)
    return args


def condition(t):
    # Calling choices on each domain deletes the leading spine. Reverse signs.
    for dom in top(t):
        g = choices(dom)
        sets = [set() for _ in g]
        for i, (_, ps, _) in enumerate(g):
            for j in ps:
                sets[i].add(j)
                sets[j].add(i)
        for v, (s, ps, size) in enumerate(g):
            if s == 1:
                continue
            if ps or size != 1:
                return False
            reach, connected = {v}, {v}
            for _ in g:
                connected |= {j for i in connected for j in sets[i]}
                reach |= {j for j, (_, parents, _) in enumerate(g) if parents & reach}
            if reach != connected or any(g[j][0] == -1 for j in reach - {v}):
                return False
    return True


def direct(t):
    # No grouping. In each leading domain connect individual binders which
    # occur together in one arrow input somewhere in their common scope.
    def walk(u, scope, sign, ancestors, here=frozenset()):
        if u[0] == "T":
            return
        op, a, b = u
        if op == "all":
            label = len(info)
            info[label] = (sign, ancestors)
            walk(b, scope | {a: label}, sign, ancestors, here | {label})
        else:
            together = {scope[x] for x in f.free(a) if x in scope}
            for j in together:
                links.setdefault(j, set()).update(together)
            walk(a, scope, -sign, ancestors | here)
            walk(b, scope, sign, ancestors, here)

    for dom in top(t):
        info, links = {}, {}
        walk(dom, {}, -1, set())
        for j, (sign, _) in info.items():
            if sign == 1:
                component = {j}
                for _ in info:
                    component |= set().union(*(links.get(i, set()) for i in component))
                if any(info[i][0] == 1 or j not in info[i][1] for i in component - {j}):
                    return False
    return True


def sizes():
    total = good = useful = 0
    for n in range(2, 12):
        for t in small(n):
            test = condition(t)
            ensure(test == direct(t), ("components", t, test))
            total += 1
            if total % 1000 == 0:
                f.sub.cache_clear()
                f.free.cache_clear()
            good += test
            if test and any(ranks(lambda x: f.sub(d, key, x))[1]
                            for d in top(distinct(t)) for key in f.free(d)):
                useful += 1
    print("types, component passes, both hypotheses", total, good, useful)


def relay():
    # Choose a source with a negative relative group in its leading field.
    def U(a):
        return arr(Z(a), a)

    s = all_t(lambda a: arr(U(a), a))
    r = all_t(lambda a: arr(s, U(a), a))
    j = all_t(lambda a: arr(r, U(a), a))
    t = Z(j)
    p, h, y = ("v", "p"), ("v", "h"), ("T", "Y")
    env = {"p": Z(s), "h": arr(s, y)}
    sender = lam(s, lambda z: gen(lambda a: lam(r, lambda g:
        lam(U(a), lambda u: at(g, a, z, u)))))
    e = gen(lambda a: lam(arr(j, a), lambda g:
        at(p, a, lam(s, lambda z: call(g, call(sender, z))))))
    m = gen(lambda a: lam(s, lambda z: lam(U(a), lambda u: at(z, a, u))))
    d = lam(j, lambda l: call(h, gen(lambda x: lam(U(x), lambda u: at(l, x, m, u)))))
    ensure(alpha(f.infer(e, set(), env)) == alpha(t), "relay encoding")
    compare("three transfers", at(e, y, d), at(p, y, h), y, env, {"Y"})
    ensure(ranks(U)[1] == 1 and not condition(t), "relay has a second positive binder")


def leaf(s, name):
    def field(q):
        return all_t(lambda a: arr(arr(s, q), arr(q, a), a))

    t = all_t(lambda q: arr(arr(field(q), q), q))
    p, h, y = ("v", "p"), ("v", "h"), ("T", "Y")
    env = {"p": Z(s), "h": arr(s, y)}
    w = all_t(lambda a: arr(arr(s, a), arr(y, a), a))

    def inject(ty, first):
        return lam(ty, lambda z: gen(lambda a: lam(arr(s, a), lambda l:
            lam(arr(y, a), lambda r: call(l if first else r, z)))))

    c = lam(w, lambda z: at(z, y, h, identity(y)))
    handler = lam(field(w), lambda g: call(inject(y, False),
        at(g, y, inject(s, True), c)))
    e = gen(lambda q: lam(arr(field(q), q), lambda k: call(k,
        gen(lambda a: lam(arr(s, q), lambda u: lam(arr(q, a), lambda g:
            at(p, a, lam(s, lambda z: call(g, call(u, z))))))))))
    ensure(alpha(f.infer(e, set(), env)) == alpha(t), "mixed encoding")
    compare(name + " late callback", call(c, at(e, w, handler)), at(p, y, h),
            y, env, {"Y"})
    return t


def games():
    # X roots a component. A is chosen by E then copied by D.
    # P heads an independent component, with choices interleaved.
    bits = range(2)

    def cell(m, i, j):
        return bool(m & (1 << (2 * i + j)))

    total = 0
    for g, h, u, v in product(range(16), range(4), range(16), range(16)):
        for x in bits:
            actual = all(cell(g, x, a) or any(
                bool(h & (1 << p)) and all(
                    cell(u, a, c) or all(cell(v, p, b) for b in bits)
                    for c in bits) for p in bits) for a in bits)
            some = bool(h)
            strong = any(bool(h & (1 << p)) and all(cell(v, p, b) for b in bits)
                         for p in bits)
            factored = all(cell(g, x, a) or strong or
                           (some and all(cell(u, a, c) for c in bits)) for a in bits)
            ensure(actual == factored, "interleaved components")
            total += 1
    print("interleaved binary game evaluations", total)


def controls():
    relay()
    j, k, m, x = [("T", a) for a in ("j", "k", "m", "x")]
    inner = ("all", "m", arr(arr(m, k), m))
    n = ("all", "k", arr(arr(j, k), ("all", "j", arr(arr(inner, k), k))))
    shadow = ("all", "x", arr(arr(("all", "j", arr(n, j)), x), x))
    ensure(condition(shadow) and direct(shadow), "shadowed ancestor")
    ensure(condition(leaf(Bool, "Bool")), "Bool control")
    for joint in (True, False):
        name = "Joint" if joint else "Binary"
        t = readers(joint)[2]
        ensure(condition(t) and direct(t), name + " components")
        d, = top(t)
        val = ranks(lambda x: f.sub(d, t[1], x))
        ensure(val == (1, 2), name + " leading argument")
        ensure(not condition(Z(t)), name + " identity split boundary")
        ensure(not condition(leaf(t, name)), name + " late callback boundary")
        print(name, "relative ranks", val)
    print("typed comparisons and expansions", f.checks, "cached steps", f.steps)


if __name__ == "__main__":
    controls()
    games()
    sizes()
