"""Finite predicate tables for global-omission.md. No model of System F."""
from itertools import product


def subsets(n):
    return [frozenset(i for i in range(n) if bits & (1 << i))
            for bits in range(1 << n)]


def require(cond, context):
    if not cond:
        raise AssertionError(context)


def check(n):
    indices = range(n)
    rows = subsets(n)
    # At H use two handlers, the translating handler and a harmless one.
    # L(x,0) records the translating handler. Bottom is None.
    signals = {("L", x, h) for x in indices for h in range(2)}
    top = signals | {None} | {(kind, i) for kind in "BC" for i in indices}

    def translate(z):
        return ("C", z[1]) if z and z[0] == "B" else None

    # The reader clauses for F_0, P_0, U_0 test their excluded tuples.
    # The map f_x into A rejects one signal and accepts the rest.
    allowed = {x: top - {("L", x, 0)} for x in indices}
    policies = 0
    for family in product(rows[1:], repeat=n):
        major = []
        keep = [top]
        for x, s in enumerate(family):
            q = (signals - {("L", x, 0)}) | {None} | {
                (kind, t) for kind in "BC" for t in s}
            major.append(q)
            keep.extend(q - {("C", t)} for t in s)
        require(len({frozenset(q) for q in major + keep}) ==
                len(major + keep), family)
        for removed in rows:
            menu = keep + [q for x, q in enumerate(major) if x not in removed]
            # At an actual call u(bottom) can be any admitted value,
            # using a constant map. Test the target on every such value.
            handlers = [[h for h in range(2)
                         if all((None if h else translate(z)) in q for z in q)]
                        for q in menu]
            hx = {x for x in indices
                  if all(("L", x, h) in q for q, hs in zip(menu, handlers)
                         for h in hs)}
            # Check the field k separately by taking the image of the set.
            field = [set(map(translate, q)) <= q for q in menu]
            qx = {x for x in indices
                  if not any(ok and q <= allowed[x] for q, ok in zip(menu, field))}
            context = family, removed, hx, qx
            require(hx == qx == removed, context)
            # a(q)=U_0(q) rejects exactly the q_x. V_0 rejects a only at infinity.
            a_passes = not qx
            require((not a_passes) == bool(hx), context)
            policies += 1
    return policies


def demands(n):
    # Enumerate nested proper subsets of a finite target. Allow repeated stages.
    cases = 0
    target = frozenset(range(n))
    for birth in product(range(n + 1), repeat=n):
        stages = [frozenset(j for j in target if birth[j] <= i) for i in range(n)]
        if target in stages:
            continue
        missing = [min(target - s) for s in stages]

        def observe(s):
            return {i for i in range(n) if set(missing[:i + 1]) <= s}

        require(observe(target) == target, birth)
        for i, s in enumerate(stages):
            require(observe(s) <= set(range(i)), (birth, i))
        cases += 1
    return cases


if __name__ == "__main__":
    print("policy tables", check(3))
    print("chains", demands(5))
