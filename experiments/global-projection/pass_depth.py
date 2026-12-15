"""Finite tests of the tight depth argument. Python 3.11+, no packages."""
from itertools import permutations, product
from cps import Z
from dependence import distinct, small
from pass_width import compress, test_order
from spines import O, all_t, arr, ensure, f, readers


def paths(t, depth=0, applied=False):
    """One entry per occurrence. An arrow domain starts a new spine."""
    if t[0] == "T":
        yield t[1], depth, int(applied)
    else:
        if t[0] == "arr":
            yield from paths(t[1], depth+1)
        yield from paths(t[2], depth, True)


def groups(t, skip=False):
    out = []
    levels = {}

    def visit(u, distance):
        local, inputs = set(), []
        while u[0] != "T":
            op, x, u = u
            if op == "all":
                local.add(x)
            else:
                inputs.append(x)
        args = [set(paths(a)) for a in inputs]
        use = [{x for x, _, _ in row} for row in args]
        active = local & set.union({u[1]}, *use)
        parts = [{x} for x in active]
        for scope in use:
            touched = [p for p in parts if p & scope]
            if touched:
                parts = [p for p in parts if not p & scope]+[set.union(*touched)]
        for part in parts:
            if skip and distance == 0:
                continue
            previous = set.union(set(), *(s for s in use if s & part))
            level = 1 + max([0]+[levels[x] for x in previous if x in levels])
            levels.update(dict.fromkeys(part, level))
            rows = [{(x, d, e) for x, d, e in row if x in part}
                    for row in args if any(x in part for x, _, _ in row)]
            out.append((level, distance % 2, sorted(part), rows))
        for a in inputs:
            visit(a, distance+1)
    visit(distinct(t), 0)
    return out


def dominates(left, right, extra=True):
    def signs(row):
        return {(x, d % 2) for x, d, _ in row}
    for ordering in permutations(right[2]):
        rename = dict(zip(left[2], ordering))
        for row in left[3]:
            renamed = {(rename[x], d, e) for x, d, e in row}
            into = [other for other in right[3] if signs(renamed) <= signs(other)]
            possible = set.union(set(), *into)
            if not all(any(x == y and (k, l) >= (d, e if extra else 0)
                           for y, k, l in possible) for x, d, e in renamed):
                break
        else:
            return True
    return False


def compare_depth(s, t, extra=True):
    source, dest = groups(s), groups(t, True)
    height = max(g[0] for g in source)
    bound = max([0] + [g[0] for g in dest])
    if height != bound:
        return height < bound
    for a in source:
        if a[0] != height:
            continue
        match = [b for b in dest if a[:2] == b[:2]]
        if not any(len(b[2]) > len(a[2]) or
                   (len(b[2]) == len(a[2]) and dominates(a, b, extra))
                   for b in match):
            return False
    return True


def examples():
    simple = all_t(lambda y: arr(y, y))
    vacuous = all_t(lambda y: arr(all_t(lambda _: y), y))
    term = all_t(lambda y: arr(arr(O, y), y))
    repeated = all_t(lambda y: arr(arr(arr(y, y), y), y))
    shallow = all_t(lambda y: arr(arr(y, y), y))
    apart = all_t(lambda y: arr(arr(y, y), arr(arr(y, O), O), y))
    for s in (vacuous, term):
        ensure(compare_depth(s, Z(simple), False), "extra slot only")
        ensure(not compare_depth(s, Z(simple)), "missing slot")
        ensure(compare_depth(simple, Z(s)), "added slot")
    for t in (shallow, apart):
        ensure(test_order(repeated, Z(t)) == 3, "joint signs available")
        ensure(not compare_depth(repeated, Z(t)), "missing depth in joint child")
    for s in (simple, vacuous, term, repeated, shallow, apart):
        ensure(compare_depth(s, Z(s)), "identity")
    # Test the change of terminal spine along several arrows and universals.
    x = ("T", "x")
    probe = arr(arr(all_t(lambda _: x), x), arr(x, O), all_t(lambda _: x))
    ensure([(d, e) for y, d, e in paths(probe) if y == "x"] ==
           [(2, 1), (1, 1), (2, 0), (0, 1)], "spines")


def finite_logic():
    # Two choices of j. Compute the actual rejection tuples with booleans
    # for the passage of the two continuing child templates.
    n = 0
    for even, a, b, c, d, e, r in product((False, True), repeat=7):
        # a,b = main test at indexed children. c = any child flag (independent of j).
        # d,e = flags at the two siblings. r = favorable flag at the result.
        if even:
            child = [a and not c, b and not c]
            reject = [v and not d and not e and not r for v in child]
        else:
            child = [a or c, b or c]
            reject = child + [d, e, r]
        primary = not (a or b)
        flags = c or d or e or r
        expected = primary or flags if even else primary and not flags
        ensure((not any(reject)) == expected, "parent comparison")
        n += 1
    for even, a, b, first, second in product((False, True), repeat=5):
        # At the last Y, the first sibling also provides the index.
        if even:
            reject = [not v and not first and not second for v in (a, b)]
        else:
            reject = [not a, not b, first, second]
        expected = (a and b) or first or second if even else a and b and not first and not second
        ensure((not any(reject)) == expected, "terminal comparison")
        n += 1
    print("tuple tests", n)


def census():
    counts = [0]*4
    for i in range(2, 11):
        for s in small(i):
            ensure(compare_depth(s, Z(s)), "identity")
            if test_order(s, s) < 3:
                counts[0] += 1
                ensure(not compare_depth(s, s), "old comparison missed")
            elif not compare_depth(s, s, False):
                counts[1] += 1
            elif not compare_depth(s, s):
                counts[2] += 1
            else:
                counts[3] += 1
    print("earlier failures, depth, extra, undecided", counts)


if __name__ == "__main__":
    finite_logic()
    examples()
    census()
    for n in (1, 2, 3, 6):
        s, t = compress(n)
        ensure(compare_depth(s, Z(t)), "compressed prefix")
    for joint in (True, False):
        s = readers(joint)[2]
        ensure(compare_depth(s, Z(s)), "reader identity")
        print("reader self shape passes", compare_depth(s, s))
    print("typed checks", f.checks, "cached contractions", f.steps)
