"""Tests of the last-group condition and an early-width counterexample."""
from itertools import permutations, product
from cps import Z, changed, lift
from dependence import choices, distinct, small
from pass_parents import Gates
from spines import all_t, arr, at, call, compare, ensure, f, gen, lam, readers


def binds(fn, n, body, items=()):
    if n == 0:
        return body(items)
    return fn(lambda a: binds(fn, n-1, body, items+(a,)))


def inputs(types, body, items=()):
    if not types:
        return body(items)
    return lam(types[0], lambda a: inputs(types[1:], body, items+(a,)))


def inst(t, types):
    for x in types:
        t = at(t, x)
    return t


def field(types):
    return all_t(lambda y: arr(*(arr(y, x) for x in types), y, types[0]))


def conversions(types, b):
    return [u for x in types for u in (arr(x, b), arr(b, x))]


def compress(n):
    def stage(b):
        return binds(all_t, n, lambda xs: arr(*xs, *conversions(xs, b), b))

    s = binds(all_t, n, lambda xs: arr(*xs, field(xs), xs[0]))
    t = all_t(lambda b: arr(field([b]*n), arr(stage(b), b), b))

    def relay(xs, g, ups, out):
        def body(y, fs):
            return lam(y, lambda y0: call(out, call(at(g, y), *(
                lam(y, lambda w: call(ups[j], call(fs[j], w)))
                for j in range(n)), y0)))
        return gen(lambda y: inputs([arr(y, x) for x in xs], lambda fs: body(y, fs)))

    def step(z, b, k, xs, base, maps):
        inc, proj = maps[::2], maps[1::2]
        adapted = relay(xs, k, inc, proj[0])
        return call(inc[0], call(inst(z, xs), *base, adapted))

    enc = lam(s, lambda z: gen(lambda b: lam(field([b]*n), lambda k:
        lam(arr(stage(b), b), lambda r: call(r, binds(gen, n, lambda xs:
            inputs(xs, lambda base: inputs(conversions(xs, b), lambda maps:
                step(z, b, k, xs, base, maps)))))))))

    def observe(z, xs, base, k, bad=False):
        b = all_t(lambda r: arr(arr(*xs, r), r))

        def store(j):
            return lam(xs[j], lambda v: gen(lambda r: lam(arr(*xs, r), lambda send:
                call(send, *(v if i == j and not (bad and j == n-1)
                             else base[i] for i in range(n))))))

        def read(j):
            return lam(b, lambda w: at(w, xs[j], inputs(xs, lambda args: args[j])))

        up, down = [store(i) for i in range(n)], [read(i) for i in range(n)]
        maps = [m for pair in zip(up, down) for m in pair]
        adapted = relay([b]*n, k, down, up[0])
        run = lam(stage(b), lambda l: call(inst(l, xs), *base, *maps))
        return call(down[0], at(z, b, adapted, run))

    def decoder(bad=False):
        return lam(t, lambda z: binds(gen, n, lambda xs: inputs(xs, lambda base:
            lam(field(xs), lambda k: observe(z, xs, base, k, bad)))))

    p, h = ("v", "p"), ("v", "h")
    sender = lift(s, t, enc, p)
    body = lift(t, s, decoder(), h)
    compare("width " + str(n), f.sub(body, "h", sender), p, Z(s), {"p": Z(s)})
    changed("dropped update " + str(n), lift(t, s, decoder(True), sender), p,
            Z(s), {"p": Z(s)}, set())
    gs, gt = choices(s), choices(t)
    ensure([k for _, _, k in gs] == [n, 1], gs)
    ensure(len(gt) == n+2 and all(k == 1 for _, _, k in gt), gt)
    log = Gates()
    log.expose(log.start(body, Z(t), sender), Z(s), p)
    ensure([a for a, _, _ in log.assignments] ==
           [(), (0, 0)] + [(0, 0, 1, 0)]*n + [(0, 0, 0)], "public transfers")
    ensure(log.links == {(1, j) for j in range(2, n+3)}, "one shared index")
    ensure(f.free(log.assignments[1][2]) ==
           {u[1] for _, _, u in log.assignments[2:-1]}, "whole product")
    print(n, "steps", log.steps, "early indices", n, "links", len(log.links))
    return s, t


def families(t, skip=False):
    result = []

    def occurrences(s, sign):
        if s[0] == "T":
            return {(s[1], sign)}
        if s[0] == "arr":
            return occurrences(s[1], -sign) | occurrences(s[2], sign)
        return occurrences(s[2], sign)

    def visit(s, earlier, sign, active):
        local, ds = set(), []
        while s[0] != "T":
            op, a, s = s
            if op == "all":
                local.add(a)
            else:
                ds.append(a)
        scopes = list(map(f.free, ds))
        positions = earlier.copy()
        if active:
            live = local & set.union({s[1]}, *scopes)
            while live:
                group = {live.pop()}
                for _ in range(len(local)):
                    for free in scopes:
                        if free & group:
                            group |= free & local
                live -= group
                labels = {x: i for i, x in enumerate(sorted(group))}
                depth, supports = 1, set()
                for d, free in zip(ds, scopes):
                    if not group & free:
                        continue
                    depth = max(depth, 1+max([0]+[earlier[x] for x in free if x in earlier]))
                    supports.add(frozenset((labels[x], pol)
                                           for x, pol in occurrences(d, 1) if x in group))
                positions.update(dict.fromkeys(group, depth))
                result.append((depth, sign, len(group), supports))
        for d in ds:
            visit(d, positions, -sign, True)

    visit(distinct(t), {}, 1, not skip)
    return result


def supported(left, right, how):
    d, s, w, sets = left
    if (d, s, w) != right[:3]:
        return False
    for perm in permutations(range(w)):
        src = [frozenset((perm[x], sign) for x, sign in support) for support in sets]
        if how == "separate":
            ok = set().union(*src) <= set().union(*right[3])
        elif how == "together":
            ok = all(any(group <= target for target in right[3]) for group in src)
        else:
            raise ValueError(how)
        if ok:
            return True
    return False


def test_order(s, t):
    source = families(s)
    target = families(t, True)
    h = max(d for d, _, _, _ in source)
    h0 = max([0]+[d for d, _, _, _ in target])
    if h0 != h:
        return 0 if h0 < h else 3
    result = 3
    for a in source:
        if a[0] != h:
            continue
        width = max([0]+[b[2] for b in target if a[:2] == b[:2]])
        if width < a[2]:
            return 0
        if width > a[2]:
            continue
        if not any(supported(a, b, "separate") for b in target):
            result = min(result, 1)
        if not any(supported(a, b, "together") for b in target):
            result = min(result, 2)
    return result


def enumerate_signs():
    seen = [0]*4
    for i in range(2, 11):
        for s in small(i):
            ensure(test_order(s, Z(s)) == 3, "identity")
            seen[test_order(s, s)] += 1
    print("shape, separate, joint failures, undecided", seen)


def examples():
    # The two signs of X have to occur in a single domain after transport.
    s = all_t(lambda x: arr(arr(x, x), x))
    t = all_t(lambda x: arr(x, arr(x, all_t(lambda b: b)), x))
    ensure(test_order(s, Z(t)) == 2, "both signs separately")
    detached = all_t(lambda x: arr(arr(x, x), arr(t, all_t(lambda b: b)), x))
    ensure(test_order(detached, detached) == 2, "separated at same carrier")
    # Two binders must be together in opposite roles AND together positively.
    o = all_t(lambda b: b)
    u = all_t(lambda x: all_t(lambda y: arr(arr(x, y), arr(arr(x, o), y), x)))
    v = all_t(lambda x: all_t(lambda y: arr(arr(x, y), x, y, x)))
    ensure(test_order(u, Z(v)) == 2, "shared roles")


def boolean_gate():
    # At a passing tuple every incident gate passes. If the positive ones
    # also passed at a failing tuple, a positive formula could not drop.
    count = 0
    for n in range(1, 6):
        for polarities in product((0, 1), repeat=n):
            for target in product((0, 1), repeat=n):
                before = list(polarities)
                after = [int(a == b) for a, b in zip(polarities, target)]
                must_fail = any(not b and a for a, b in zip(polarities, target))
                ensure(must_fail == any(a > b for a, b in zip(before, after)), "positive")
                count += 1
    print("gate comparisons", count)


if __name__ == "__main__":
    boolean_gate()
    examples()
    enumerate_signs()
    for n in (1, 2, 3, 6):
        s, t = compress(n)
        ensure(test_order(s, Z(t)) == 3, "earlier compression")
    for joint in (True, False):
        carrier = readers(joint)[2]
        ensure(test_order(carrier, Z(carrier)) == 3, "reader identity")
        print("reader test", test_order(carrier, carrier))
    print("checks", f.checks, "cached contractions", f.steps)
