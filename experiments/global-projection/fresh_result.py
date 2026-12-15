"""Finite syntax checks for the return condition. Python 3.11+, no packages."""
from cps import Z
from dependence import distinct, small
from menu_game import demand, edges
from residual import S, T
from spines import all_t, arr, ensure, f, readers


def signs(t, a, s=1):
    if t[0] == "T":
        return {s} if t[1] == a else set()
    if t[0] == "arr":
        return signs(t[1], a, -s) | signs(t[2], a, s)
    return signs(t[2], a, s)


def levels(t):
    return_strength = []

    def walk(u, n):
        vs, ds = set(), []
        while u[0] != "T":
            op, arg, u = u
            if op == "all":
                vs.add(arg)
            else:
                ds.append(arg)
        if not n % 2:
            use = set().union(*(signs(a, u[1]) for a in ds))
            strength = 0 if u[1] not in vs else 3 if 1 in use else 2 if use else 1
            return_strength.append(strength)
        for d in ds:
            walk(d, n+1)

    walk(distinct(t), 0)
    return return_strength[0], max([0] + return_strength[1:])


def lexical(t):
    # Locate the binder of each terminal by position in a traversal.
    # For that binder collect occurrence signs separately on side branches.
    owners, uses, ends = {}, {}, {}

    def walk(u, env, pos, depth):
        if u[0] == "T":
            owner, at, label = env[u[1]]
            if depth == owner:
                ends[pos] = label
            elif pos[:len(at)] == at:
                uses[label].add((depth-owner) % 2)
        elif u[0] == "all":
            label = len(owners)
            owners[label] = depth
            uses[label] = set()
            walk(u[2], env | {u[1]: (depth, pos, label)}, pos, depth)
        else:
            walk(u[1], env, pos + (len(owners),), depth+1)
            walk(u[2], env, pos, depth)

    walk(t, {}, (), 0)
    result = [0, 0]
    for label in ends.values():
        k = owners[label]
        if k % 2:
            continue
        s = uses[label]
        step = 3 if 1 in s else 2 if s else 1
        result[int(k > 0)] = max(result[int(k > 0)], step)
    return tuple(result)


def fallback(t):
    # If all leading domains are nonnegative in the result variable,
    # only the bare Y is needed there. The rest stay unconstrained.
    t = distinct(t)
    root, ds = t, []
    while root[0] != "T":
        if root[0] == "arr":
            ds.append(root[1])
        root = root[2]

    can_fix = all(-1 not in signs(u, root[1]) for u in ds)

    def walk(u, depth):
        if u[0] == "T":
            return False
        if depth and depth % 2 == 0:
            # This invocation is only at the beginning of a domain.
            free = f.free(u)
            if free and (not can_fix or free != {root[1]}):
                return True
            # Y may be assigned O. A graft of O adds no used result.
            if levels(u)[1] == 3:
                return True
        while u[0] != "T":
            if u[0] == "arr" and walk(u[1], depth+1):
                return True
            u = u[2]
        return False

    return walk(t, 0)


def finite():
    count = [0]*4
    new = [0]*4
    total = pending = 0
    for n in range(2, 12):
        for t in small(n):
            a, v = levels(t)
            ensure((a, v) == lexical(t), t)
            ensure(levels(Z(t))[1] >= a, "identity Z(S)")
            total += 1
            if a == 3:
                count[v] += 1
                if demand(t) <= edges(t):
                    new[v] += 1
                    if v == 3 and fallback(t):
                        pending += 1
                        print('remaining', t)
            if total % 2000 == 0:
                f.free.cache_clear()
    print("total", total, "positive leading", count, "passing menu test", new,
          "remaining after one descent", pending)


def controls():
    for joint in (False, True):
        _, _, n, _, _ = readers(joint)
        ensure(levels(n) == (3, 0), "reader shape")
    ensure(levels(S)[0] == levels(T)[1] == 3, "packet example")
    for v, expected in ((all_t(lambda a: a), 1),
                        (all_t(lambda a: arr(arr(a, S), a)), 2),
                        (all_t(lambda a: arr(a, a)), 3)):
        ensure(levels(Z(v)) == (3, expected), "result use")


if __name__ == "__main__":
    controls()
    finite()
    print("checks", f.checks, "cached contractions", f.steps)
