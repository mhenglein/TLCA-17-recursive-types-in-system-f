"""Open projection tests and labelled interval comparisons."""
from itertools import product
import origins
from composition import Visits
from cps import Z, changed, lift
from dependence import distinct, small
from recurrence import N, iterates
from specialization import I, b
from spines import (O, all_t, alpha, arr, at, call, compare, ensure, f, gen,
                    identity, lam, readers)

p, h = ("v", "p"), ("v", "h")


def trim(t, keep, remove=False):
    """Make (smaller type, projection, insertion) in context b : O."""
    def ty(u, a, i):
        if u[0] == "T":
            return u
        op, x, v = u
        if op == "all":
            smaller = ty(v, a, i)
            return smaller if remove and x not in f.free(smaller) else (op, x, smaller)
        rest = ty(v, a, i+1)
        return arr(ty(x, a+(i,), 0), rest) if a+(i,) in keep else rest

    def act(u, a, i, z, project):
        if u[0] == "T":
            return z
        op, x, v = u
        if op == "all":
            if remove and x not in f.free(ty(v, a, i)):
                # Substitution matters also in annotations of a deleted domain.
                if project:
                    return act(f.sub(v, x, O), a, i, at(z, O), True)
                return gen(lambda t: act(f.sub(v, x, t), a, i, z, False))
            return gen(lambda t: act(f.sub(v, x, t), a, i, at(z, t), project))
        child = a+(i,)
        if child not in keep:
            if project:
                return act(v, a, i+1, call(z, at(b, x)), True)
            return lam(x, lambda _: act(v, a, i+1, z, False))
        arg = ty(x, child, 0) if project else x
        return lam(arg, lambda y: act(v, a, i+1, call(z,
            act(x, child, 0, y, not project)), project))

    new = ty(t, (), 0)
    return new, lam(t, lambda z: act(t, (), 0, z, True)), lam(
        new, lambda z: act(t, (), 0, z, False))


def addresses(t, a=()):
    yield a
    j = 0
    while t[0] != "T":
        if t[0] == "arr":
            yield from addresses(t[1], a+(j,))
            j += 1
        t = t[2]


def check_maps():
    counts = [0, 0]
    for length in range(2, 8):
        for t in small(length):
            s = distinct(t)
            nodes = list(addresses(s))[1:]
            for bits in product((False, True), repeat=len(nodes)):
                keep = {()} | {u for u, flag in zip(nodes, bits) if flag}
                if any(u and u[:-1] not in keep for u in keep):
                    continue
                for remove in (False, True):
                    a, r, i = trim(s, keep, remove)
                    result = call(r, call(i, p))
                    ctx = {"b": O, "p": a}
                    ensure(alpha(f.infer(result, set(), ctx)) == alpha(a), "projection")
                    ensure(f.nf(result) == p, "projection result")
                    counts[remove] += 1
    print("open projection identities", counts)


def probe():
    number = all_t(lambda a: arr(arr(a, a), a, a))
    # A required lookup under a callback, before the surviving head.
    e = gen(lambda a: lam(arr(a, a), lambda g:
            lam(a, lambda y: call(g, at(p, a, y)))))
    body = gen(lambda a: lam(a, lambda z: at(h, a, identity(a), z)))
    compare("callback", f.sub(body, "h", e), p, I, {"p": I})
    log = Visits()
    log.expose(log.start(body, number, e), I, p)
    visits = [[addr for c, _, _, addr in log.moves if c == i] for i in range(2)]
    ensure(visits == [[(), (0,), (0, 0)], [(1,)]], "root needs callback")
    atom, rs, ins = trim(I, {()})
    for include in (False, True):
        kept = {(), (0,)} | ({(0, 0)} if include else set())
        _, rt, it = trim(number, kept)
        encoded = call(rt, f.sub(e, "p", call(ins, p)))
        decoded = call(rs, f.sub(body, "h", call(it, encoded)))
        args = (decoded, p, atom, {"p": atom, "b": O})
        if include:
            compare("callback after deletion", *args)
        else:
            changed("wrong callback deletion", *args, set())

    # A pair that fails the full identity before pruning.
    s = all_t(lambda a: all_t(lambda _: arr(arr(a, a), a, a)))
    tiny, r, i = trim(s, {(), (0,), (0, 0)}, True)
    bad = lift(s, s, lam(s, lambda z: call(i, call(r, z))), p)
    changed("exterior argument lost", bad, p, Z(s), {"p": Z(s), "b": O}, set())
    good = lift(s, tiny, r, f.sub(bad, "p", lift(tiny, s, i, p)))
    compare("proper subtree retained", good, p, Z(tiny), {"p": Z(tiny), "b": O})


def selected(words):
    """Match parentheses by actual execution. Return start/end indices."""
    pairs, stack = {}, []
    for index, (mark, positive) in enumerate(words):
        if positive:
            stack.append((index, mark))
        elif stack and stack[-1][1] == mark:
            pairs[stack.pop()[0]] = index
        else:
            return None
    return None if stack else pairs


def embeds(old, new):
    pairs, bigger = selected(old), selected(new)
    ensure(pairs is not None and bigger is not None, "invalid interval")

    def inside(a, b0, c, d):
        if a == b0:
            return True
        return any(new[j] == old[a] and bigger[j] < d and
                   inside(a+1, pairs[a], j+1, bigger[j]) and
                   inside(pairs[a]+1, b0, bigger[j]+1, d)
                   for j in range(c, d))
    return inside(0, len(old), 0, len(new))


def stacks():
    # A separate per-label check cannot detect crossing pairs.
    crossing = [(0, True), (1, True), (0, False), (1, False)]
    ensure(selected(crossing) is None, "wrong top")
    for label in (0, 1):
        ensure(selected([u for u in crossing if u[0] == label]) is not None, "balanced")
    logs = []

    class Recorder(Visits):
        def __init__(self):
            super().__init__()
            logs.append(self)

    old_visits = origins.Visits
    try:
        origins.Visits = Recorder
        origins.flagged(5, True)
    finally:
        origins.Visits = old_visits
    jlog, = logs
    for n in (1, 2, 4, 8, 12):
        ts = [N]
        for _ in range(n):
            ts.append(Z(ts[-1]))
        src, run = iterates(n, ts)
        log = Visits()
        log.expose(log.start(run(h), N, src), ts[-1], p, stop=2*n)
        logs.append(log)
    total = 0
    for log in logs:
        for k in range(log.clock//2):
            word = [(j, d % 2 == 0) for c, j, d, _ in log.moves if c//2 == k]
            ensure(selected(word) is not None, "balance of full head pair")
            total += len(word)
    print("visits on balanced pairs", total, "max steps", max(l.steps for l in logs))
    names = {j: c//2+1 for j, (a, c, _) in enumerate(jlog.assignments)
             if a in ((0,), (0, 0, 1))}

    def states(t, add=0):
        return [(names[j]+add, d % 2 == 0) for c, j, d, _ in jlog.moves
                if t == c and j in names]

    for t in (2, 4, 6):
        src, target = states(t, 1), states(t+2)
        scan = iter(target)
        ensure(all(v in scan for v in src), "ordered shift")
        ensure(embeds(src, target) == (t < 4), "interval shift")
    print("first interval failure in state words", 4, "to", 6)


def eligible(t):
    """For each binder seek an even use with no odd use on its path."""
    distances = {}

    def walk(u, depth, blocked):
        args = []
        while u[0] != "T":
            op, x, u = u
            if op == "all":
                distances[x] = (depth, set())
            else:
                args.append(x)
        x = u[1]
        origin, hits = distances[x]
        if (depth-origin) % 2:
            hits.add("odd")
            blocked = blocked | {x}
        else:
            hits.add("even" if x not in blocked else "blocked")
        for a in args:
            walk(a, depth+1, blocked)
    walk(distinct(t), 0, set())
    uses = [hits for _, hits in distances.values()]
    if not all(uses):
        return 0
    if any("odd" not in hits or not (hits & {"even", "blocked"}) for hits in uses):
        return 1
    if any("even" not in hits for hits in uses):
        return 2
    return 3


def census():
    count = [0]*4
    for length in range(2, 11):
        for s in small(length):
            count[eligible(s)] += 1
    print("vacuous, one sign, blocked, survives", count)


if __name__ == "__main__":
    check_maps()
    probe()
    stacks()
    census()
    for joint in (True, False):
        print("reader carrier shape", eligible(readers(joint)[2]))
    print("other typed checks", f.checks, "cached contractions", f.steps)
