"""Finite falsification tests of the menu comparison. Python 3.11+, no packages."""
from itertools import product
from cps import Z
from dependence import choices, distinct, small
from interfaces import condition, leaf, relay, top
from relative import ranks
from spines import Bool, all_t, arr, ensure, f, readers


def demand(s):
    """Signs required in the public type. Domains have opposite sign."""
    return {target for d in top(distinct(s)) for key in f.free(d)
            for target, count in zip((-1, 1), ranks(lambda x: f.sub(d, key, x)))
            if count}


def edges(t):
    """Delete leading groups by entering each domain separately."""
    return {-sign for u in top(t) for sign, parents, _ in choices(u) if parents}


def direct(t):
    # Some child uses a local and an earlier variable. Follow spines in order.
    result = set()

    def walk(u, earlier, local, sign):
        if u[0] == "T":
            return
        op, v, w = u
        if op == "all":
            walk(w, earlier, local | {v}, sign)
        else:
            if f.free(v) & local and f.free(v) & earlier:
                result.add(sign)
            walk(v, earlier | local, set(), -sign)
            walk(w, earlier, local, sign)

    for d in top(distinct(t)):
        walk(d, set(), set(), -1)
    return result


def carrier(field, sign):
    return all_t(lambda a: arr(arr(field(a), a) if sign > 0 else field(a), a))


def siblings(a):
    return all_t(lambda b: all_t(lambda c: arr(arr(b, a), arr(b, c), a)))


def later(a):
    return all_t(lambda b: arr(arr(b, a), arr(Z(b), b), a))


def controls():
    for sign in (1, -1):
        t = carrier(siblings, sign)
        ensure(demand(t) == {sign} and not edges(t), "siblings")
        ensure(condition(t) == (sign == -1), "old criterion")
        t = carrier(later, sign)
        ensure(demand(t) == edges(t) == {sign}, "later binder")
        ensure(demand(t) <= edges(Z(t)), "identity at full continuation")
    for joint in (True, False):
        n = readers(joint)[2]
        ensure(demand(n) == {1, -1} and edges(n) == {-1}, "reader signs")
        ensure(demand(n) <= edges(Z(n)), "detached whole carrier")
        ensure(demand(n) <= edges(leaf(n, "Joint" if joint else "Binary")), "callback")
    ensure(not demand(Bool), "no dependency")
    relay()
    print("controls and typed comparisons", f.checks, "cached steps", f.steps)


def enumeration():
    # A free slot under two different signs. The identity at Z(t) is an
    # independent necessary positive control on the direction of every edge.
    source = ("T", "free")
    count = cases = 0
    for size in range(1, 9):
        for u in small(size, (source,)):
            for sign in (-1, 1):
                t = carrier(lambda a: f.sub(u, "free", a), sign)
                ensure(edges(t) == direct(t), "syntactic edge check")
                needed = demand(t)
                ensure(needed <= edges(Z(t)), "no false exclusion at identity")
                cases += int(bool(needed - edges(t)))
                count += 1
    print("type comparisons, failing self tests", count, cases)


def cuts():
    for n in range(1, 8):
        nodes = {word for k in range(n) for word in product((0, 1), repeat=k)}
        previous = None
        for i, word in enumerate(product((0, 1), repeat=n)):
            left = {s for s in nodes if s + (0.5,) < word}
            ensure(len(left) == i, "cut size")
            if previous is not None:
                ensure(previous < left, "proper comparison")
            previous = left
    print("cut depths", n)


def gates():
    # W varies over rows. On a matching path the terminal rejection has
    # a matching row exactly when a non-dummy member agrees with the input.
    count = 0
    for word_length in range(1, 6):
        for active in product((0, 1), repeat=word_length - 1):
            steps = active + (1,)
            for w in range(16):
                for address in range(4):
                    current = not any(row == address and (w >> row) & 1
                                      for row in range(4))
                    for linked in reversed(steps[:-1]):
                        if linked:
                            current = not any(row == address and current
                                              for row in range(4))
                        else:
                            current = not current
                    member = bool((w >> address) & 1)
                    ensure(current == (member ^ (word_length % 2 == 1)), "row lookup")
                    count += 1
    print("signed row tests", count)


if __name__ == "__main__":
    controls()
    cuts()
    gates()
    enumeration()
