"""Small finite check of canonical marking in notes/global-quantifiers.md.

All subsets of a three-point set are vertices. Every family V is tried.
The local degree threshold varies. Tables have eight slots. The implication
from an infinite degree bound to the same component bound is not simulated.
"""
from itertools import combinations


def comparable(p, q):
    return (p & q) in (p, q)


def subsets(s):
    for n in range(len(s) + 1):
        for t in combinations(s, n):
            yield frozenset(t)


def by_intersection(vertices):
    # Every subset has a table since all tables here have eight slots.
    closed = [s for s in subsets(vertices)
              if all(not comparable(p, q) for p in s for q in vertices - s)]
    return {p: frozenset.intersection(*(s for s in closed if p in s))
            for p in vertices}


def by_paths(vertices):
    remaining = set(vertices)
    answer = {}
    while remaining:
        todo = [remaining.pop()]
        seen = set(todo)
        while todo:
            p = todo.pop()
            neighbors = {q for q in remaining if comparable(q, p)}
            todo.extend(neighbors)
            seen.update(neighbors)
            remaining -= neighbors
        for p in seen:
            answer[p] = frozenset(seen)
    return answer


def check():
    cases = marks = 0
    different_bounds = None
    for v in subsets(range(8)):
        for bound in range(1, 9):
            e = frozenset(p for p in v if sum(comparable(p, q) for q in v) <= bound)
            components = by_intersection(e)
            assert components == by_paths(e)
            if different_bounds is None and any(len(c) > bound for c in components.values()):
                different_bounds = (sorted(v), bound, max(map(len, components.values())))
            # One common enumeration for every vertex with that component.
            colors = {p: sorted(components[p]).index(p) for p in e}
            for p in e:
                marked = {q for q in e if colors[q] == colors[p]}
                assert {q for q in marked if q & p == q} == {p}
                # If J itself is marked, the proposed fixed-point bit is impossible.
                for accepting in subsets(marked):
                    assert (p in accepting) != any(
                        q & p == q and q not in accepting for q in marked)
            cases += 1
            marks += len(e)
    assert different_bounds is not None
    print(f"PASS: {cases} family/threshold cases and {marks} marks")
    print("Finite degree does not bound component size by the same number.")
    print("Example (family, local bound, component size):", different_bounds)


if __name__ == "__main__":
    check()
