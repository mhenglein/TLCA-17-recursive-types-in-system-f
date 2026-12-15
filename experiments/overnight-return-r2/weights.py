"""Check the proposed directed-height word on the fixed-carrier controls."""
from functools import cache

import image
import levels
import power
from activations import G, I, S, W, all_t, arr, ensure, sf
from later import z
from method import nodes
from obstruction import inner
from parents import result


def word(ty):
    """One node per group of binder occurrences on an entire result spine."""
    inside, directed = [], []

    def visit(t, env, parents):
        local, children = set(), []
        while t[0] != "T":
            if t[0] == "all":
                ensure(t[1] not in env and t[1] not in local, "rename shadowed variable")
                local.add(t[1])
            else:
                refs = sf.free(t[1])
                ensure(refs <= (local | env.keys()), "domain refers to future binder")
                children.append((t[1], refs))
            t = t[2]
        ensure(t[1] in env or t[1] in local, "open terminal")
        groups = [{key} for key in sorted(local)]
        for _, refs in children:
            touching = [g for g in groups if not g.isdisjoint(refs)]
            if touching:
                groups = [g for g in groups if g.isdisjoint(refs)] + [set.union(*touching)]

        indices = {}
        for group in groups:
            index = len(inside)
            for i in parents:
                inside[i].add(index)
            inside.append(set())
            directed.append(set())
            for k in group:
                indices[k] = index
        for child, refs in children:
            own = {indices[k] for k in local & refs}
            ensure(len(own) <= 1, "two owners of one child")
            if own:
                (index,) = own
                for k in refs - local:
                    directed[env[k]].add(index)
            visit(child, env | indices, parents | own)

    def fresh(t, subst):
        if t[0] == "all":
            name = next(sf.ids)
            return ("all", name, fresh(t[2], {**subst, t[1]: name}))
        if t[0] == "arr":
            return ("arr", fresh(t[1], subst), fresh(t[2], subst))
        return ("T", subst[t[1]])

    visit(fresh(ty, {}), {}, set())
    ensure(all(a <= b for a, b in zip(directed, inside)), "directed containment")

    @cache
    def height(i):
        return 1 + max((height(j) for j in directed[i]), default=0)

    @cache
    def ending(i):
        # Extend toward ancestors. Choosing the best descendant first is
        # unsound when a short prefix can gain a larger final letter.
        return (height(i),) + max((ending(j) for j in range(i) if i in inside[j]), default=())

    winner = max((ending(i) for i in range(len(inside))), default=())
    if len(inside) <= 12:
        def extend(i, tail):
            chain = (height(i),) + tail
            yield chain
            for j in inside[i]:
                yield from extend(j, chain)
        exhaustive = max((v for i in range(len(inside)) for v in extend(i, ())), default=())
        ensure(winner == exhaustive, "all chains")
    return winner


def run():
    checks = 0

    def compare(ty, expected):
        nonlocal checks
        value = word(ty)
        ensure(value == expected, "control")
        ensure(word(z(ty)) == value + (1,), "W increases")
        ensure(word(G(ty)) == value + (1, 1), "G increases")
        ensure(word(all_t(lambda b: arr(b, ty))) == value, "reader unchanged")
        checks += 4
        return value

    vacuous = all_t(lambda _: I)
    same_spine = all_t(lambda x: all_t(lambda y: arr(arr(x, y), x)))
    nested = all_t(lambda x: arr(all_t(lambda y: arr(y, x)), x))
    shadow = ("all", I[1], I)
    for ty, expected in ((I, (1,)), (vacuous, (1,)), (same_spine, (1,)),
                         (nested, (1, 1)), (shadow, (1,)), (sf.O, (1,)), (S, (2,)),
                         (W, (3,)), (levels.target, (2,)), (power.U, (2,)),
                         (power.star(power.U), (5,)), (image.d, (6,)),
                         (image.w, (6, 4, 1, 1))):
        print(nodes(ty), compare(ty, expected))
    for n in (1, 2, 3, 5, 6):
        slot = image.slot(n)
        child = result(inner(slot))
        packets = compare(levels.layer(n), (1,) * (2*n+1))
        ensure(packets < word(levels.target), "fixed target")
        print("n", n, "slot", compare(slot, (2,) * n + (1,)),
              "child", compare(child, (4, 1, 1)), "packet", word(G(child)))
        ensure(word(G(child)) < word(image.w), "actual split")
        checks += 2
    print(checks, "comparisons")


if __name__ == "__main__":
    run()
