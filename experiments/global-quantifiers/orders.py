"""Falsify mistakes in the order formula and its finite type skeleton.

Only the finite membership matrix and binding structure are run here.
No finite set is being used as a model of unrestricted System F.
"""
from itertools import permutations


def neg(p):
    return ("not", p)


def both(p, q):
    return ("and", p, q)


def implies(p, q):
    return neg(both(p, neg(q)))


def equiv(p, q):
    return both(implies(p, q), implies(q, p))


def forall(v, domain, p):
    return ("all", v, domain, p)


def exists(v, domain, p):
    return neg(forall(v, domain, neg(p)))


def seen(v, field, q):
    # W is observed only on the positive projection of the graph family.
    return exists(q, "menu", forall("y", "points", equiv(
        ("pin", v, field, "y"), ("pin", q, "projected", "y"))))


def formula():
    matched = forall("y", "points", equiv(
        ("pin", "P", "right", "y"), ("pin", "R", "positive", "y")))
    before = forall("P", "pairs", implies(matched, seen("P", "left", "V")))
    missing = neg(seen("R", "positive", "Q"))
    return exists("R", "codes", both(
        ("pin", "R", "signed", "x"), both(missing, before)))


def run(p, env, domains):
    kind, *args = p
    if kind == "not":
        return not run(args[0], env, domains)
    if kind == "and":
        return all(run(q, env, domains) for q in args)
    if kind == "all":
        v, domain, q = args
        return all(run(q, {**env, v: a}, domains) for a in domains[domain])
    assert kind == "pin"
    v, field, y = args
    a = env[v]
    if field in ("left", "right"):
        a = a[int(field == "right")]
    bit = (a >> env[y]) & 1
    return bit == (env["i"] if field == "signed" else 1)


# Type nodes are variable names, ('arr', domain, result) and ('gen', name, body).
def arr(s, t):
    return ("arr", s, t)


def gen(a, t):
    return ("gen", a, t)


def body(p):
    kind, *args = p
    if kind == "pin":
        return arr(arr(args[0], "A"), "A")
    if kind == "not":
        return arr(body(args[0]), "A")
    if kind == "and":
        return arr(arr(body(args[0]), arr(body(args[1]), "A")), "A")
    assert kind == "all"
    name, domain, q = args
    return arr("D", body(q)) if domain == "points" else gen(name, body(q))


def inspect(t, root=True):
    if isinstance(t, str):
        return {t}, 1, 0
    kind, a, b = t
    free, size, binds = inspect(b, False)
    if kind == "gen":
        assert a in free, ("unused binder", a)
        free = free - {a}
        binds += 1
    else:
        left, n, m = inspect(a, False)
        free = free | left
        size += n
        binds += m
    assert bool(free) != root, ("scope", root, free)
    return free, size + 1, binds


def read(p, points, order, menu):
    domains = dict(points=points, codes=order, menu=menu,
                   pairs=[(y, x) for j, x in enumerate(order) for y in order[:j]])
    return {(i, x) for x in points for i in (0, 1)
            if run(p, dict(x=x, i=i), domains)}


def expected(points, order, menu):
    for a in order:
        if a not in menu:
            return {((a >> x) & 1, x) for x in points}
    return set()


def check():
    p = formula()
    _, size, binds = inspect(gen("A", gen("D", body(p))))
    print(f"closed, no detached closed proper subtree: {size} nodes, {binds} binders")
    points, codes = range(2), range(4)
    cases = stages = 0
    for n in range(5):
        for order in permutations(codes, n):
            for mask in range(16):
                menu = [a for a in codes if mask & (1 << a)]
                actual = read(p, points, order, menu)
                assert actual == expected(points, order, menu)
                assert actual == read(p, points, order, menu * 2)
                cases += 1
            menu, past = [], []
            for a in order:
                bits = read(p, points, order, menu)
                assert len(bits) == len(points)
                assert all(bits - old and old - bits for old in past)
                mask = sum(1 << x for i, x in bits if i)
                assert mask == a
                past.append(bits)
                menu.append(mask)
                stages += 1
            assert not read(p, points, order, menu)
    print(f"PASS: {cases} order/menu cases plus duplicates, {stages} named stages")
    print("Scope: finite formula and type syntax only. No System F model search.")


if __name__ == "__main__":
    check()
