"""Finite dependency bounds for System F predicates. Python 3.11+, no packages."""
from itertools import product

from continuation import harder
from spines import H, O, P, all_t, arr, ensure, f, readers


def distinct(t):
    """Use a different name at every binder, including disjoint scopes."""
    used = set(f.free(t))

    def go(u, env):
        op, x, *rest = u
        if op == "T":
            return env.get(x, u)
        if op == "arr":
            return arr(go(x, env), go(rest[0], env))
        name = -len(used) - 1
        while name in used:
            name -= 1
        used.add(name)
        return ("all", name, go(rest[0], env | {x: ("T", name)}))

    return go(t, {})


def choices(t):
    """Each entry gives sign, immediate predecessors and count of grouped binders."""
    graph = []

    def visit(s, sign, scope):
        children, local = [], set()
        while s[0] != "T":
            op, x, s = s
            if op == "all":
                local.add(x)
            else:
                children.append(x)
        live = local & {s[1]}
        uses = [f.free(a) for a in children]
        for vs in uses:
            live.update(vs & local)
        extend = {}
        while live:
            group = {live.pop()}
            related = set()
            while True:
                for vs in uses:
                    if group & vs:
                        related.update(vs)
                if related & local <= group:
                    break
                group.update(related & local)
            live.difference_update(group)
            extend.update(dict.fromkeys(group, len(graph)))
            graph.append((sign, {scope[x] for x in related if x in scope}, len(group)))
        for child in children:
            visit(child, -sign, scope | extend)

    visit(distinct(t), 1, {})
    return graph


def depth(t):
    graph = choices(t)
    lengths = []
    for i in reversed(range(len(graph))):
        sign = graph[i][0]
        lengths.insert(0, max([1] + [
            length + (sign != graph[j][0])
            for j, length in enumerate(lengths, i + 1) if i in graph[j][1]]))
    return tuple(max([0] + [n for (s, _, _), n in zip(graph, lengths) if s == want])
                 for want in (1, -1))


def exhaustive(graph, start):
    """Independent search for a shortest valid alternating prefix."""
    for k in range(len(graph) + 2):
        allowed = [range(1 if s == start else 2, k + 1, 2) for s, _, _ in graph]
        for schedule in product(*allowed):
            if all(schedule[j] <= schedule[i] for i, (_, ps, _) in enumerate(graph)
                   for j in ps):
                return k
    raise AssertionError("prefix missing")


def small(n, env=()):
    """Exactly n nodes, all closed at the root. Variables count as nodes."""
    if n == 1:
        yield from env
        return
    z = ("T", len(env))
    for u in small(n - 1, env + (z,)):
        yield ("all", z[1], u)
    for i in range(1, n - 1):
        for left in small(i, env):
            for right in small(n - i - 1, env):
                yield arr(left, right)


def F(k, t):
    def B(n, z):
        if n == 0:
            return P(z)
        return all_t(lambda x: arr(arr(x, z), B(n - 1, x), z))
    return all_t(lambda a: arr(all_t(lambda x:
        arr(arr(x, t), arr(x, a), B(k - 2, x), a)), a))


def controls():
    outer = ("T", 0)
    reused = ("all", 0, arr(arr(("all", 1, arr(("T", 1), outer)),
                                ("all", 1, ("T", 1))), outer))
    ensure(choices(reused) == [(1, set(), 1), (-1, set(), 1), (1, set(), 1)],
           "no edge to an unrelated later binder")
    separated = all_t(lambda a: arr(all_t(lambda x: arr(x, a)), a))
    coupled = all_t(lambda a: arr(all_t(lambda x: arr(arr(x, a), a)), a))
    merged = all_t(lambda a: arr(all_t(lambda x: all_t(lambda y: all_t(lambda z:
        arr(arr(a, x), arr(x, y), arr(y, z), z)))), a))
    ensure(depth(separated) == (1, 1), "result alone")
    ensure(depth(coupled) == (2, 1), "linked in a child")
    ensure(choices(merged) == [(1, set(), 1), (-1, {0}, 3)], "transitive group")
    empty = all_t(lambda a: ("T", "free"))
    ensure(depth(empty) == (0, 0), "vacuous")
    same = all_t(lambda a: arr(arr(all_t(lambda b: arr(arr(a, b), a)), a), a))
    ensure(choices(same) == [(1, set(), 1), (1, {0}, 1)], "skip, same sign")
    for k in range(2, 12):
        ensure(depth(F(k, O)) == (k, k - 1), f"F{k}")
    h = O
    for i in range(5):
        h = H(h)
        ensure(depth(h) == (2, 1), f"independent layer {i + 1}")
    for name, terms in (("H iterator", harder()), ("Joint", readers(True)),
                        ("Binary", readers(False))):
        body, _, t, _, _ = terms
        field = depth(body(("T", "X")))
        expected = {"H iterator": ((4, 3), (2, 1)), "Joint": ((2, 1), (1, 0)),
                    "Binary": ((2, 1), (0, 1))}
        ensure((depth(t), field) == expected[name], name)
        ensure(depth(t) == depth(body(t)), name + " payload")
        print(name, "carrier", depth(t), "reader or H field", field)


def gates():
    """Finite truth-table control for two links sharing a child with the next test."""
    # Two bits per row. The term input t carries a mismatching index and orientation.
    rows = range(4)
    seen = 0
    for a, b, c, main, enabled in product(rows, rows, rows, range(2), range(2)):
        # Use disjoint tuples. The first witness bit is in the domain and the
        # second is at the result. The main tuple has a downstream passage test.
        tuples = [(link, i, bit) for link in (0, 1) for i in (0, 1) for bit in (0, 1)]
        tuples += [("main",), ("bottom",)]

        def bad(u):
            if u == ("main",):
                return main and enabled
            if u == ("bottom",):
                return False
            link, i, bit = u
            x, y = ((a, b), (b, c))[link]
            passes = (x >> i) & 1 == bit
            rejects = (y >> i) & 1 != bit
            return passes and rejects

        actual = not any(map(bad, tuples))
        ensure(actual == (a == b == c and not (main and enabled)), "equality links")
        seen += 1
    print("two links with continuing test", seen)


def runs():
    """Compare a negated-existence test with direct quantification of Boolean rows."""
    cases = 0
    for n in range(1, 6):
        for kinds in product((False, True), repeat=n):
            if not any(kinds):
                continue
            active = [i for i, chosen in enumerate(kinds) if chosen]
            signs = [i % 2 == 0 for i in active]
            blocks = [s for i, s in enumerate(signs) if not i or s != signs[i-1]]
            # Some full truth tables if small, signed projections otherwise.
            m = 2 ** len(blocks)
            matrices = (range(2 ** m) if m <= 8 else
                        [1 << i for i in range(m)] + [(1 << m) - 1])
            for matrix in matrices:
                def direct(i, data):
                    if i == len(blocks):
                        return bool(matrix & (1 << data))
                    quant = all if blocks[i] else any
                    return quant(direct(i + 1, 2 * data + bit) for bit in (0, 1))

                def passage(i, data, last):
                    if not kinds[i]:
                        return not passage(i + 1, data, last)
                    positive = i % 2 == 0
                    extend = positive != last
                    options = (2 * data, 2 * data + 1) if extend else (data,)
                    if i == active[-1]:
                        return not any(bool(matrix & (1 << row)) != positive
                                       for row in options)
                    return not any(passage(i + 1, row, positive) for row in options)

                ensure(passage(0, 0, None) == direct(0, 0), "signed path")
                cases += 1
    print("path and Boolean matrix comparisons", cases)


if __name__ == "__main__":
    controls()
    gates()
    runs()
    total = 0
    for size in range(2, 10):
        for typ in small(size):
            a, b = depth(typ)
            g = choices(typ)
            ensure(exhaustive(g, 1) == max(a, b + bool(b)), "Pi")
            ensure(exhaustive(g, -1) == max(b, a + bool(a)), "Sigma")
            total += 1
    print("prefix comparisons", total, "types, both signs")
