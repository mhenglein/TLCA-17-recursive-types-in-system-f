"""A repeated result binder with two different callback domains, at unequal carriers."""
from functools import cache

import activations as a
import levels
import power as p
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, pack, sf, two)
from later import Future
from paths import Gate, same, spine, ty


@cache
def result(x):
    return all_t(lambda b: arr(arr(x, b), b))


def promote(x, y, j):
    return lam(result(x), lambda w: gen(lambda b: lam(arr(y, b), lambda f:
        at(w, b, compose(x, f, j)))))


@cache
def witness(x):
    return p.witness(result(x))


def nil(x):
    return p.nil(result(x))


@cache
def star(t):
    if t[0] == "T":
        return t
    if t[0] == "arr":
        return arr(star(t[1]), star(t[2]))
    x = ("T", t[1])
    return ("all", t[1], arr(witness(x), star(t[2])))


def translate(t, env=None):
    if env is None:
        env = {}
    op = t[0]
    if op == "v":
        return t
    if op == "app":
        return call(translate(t[1], env), translate(t[2], env))
    if op == "lam":
        return ("lam", t[1], star(t[2]), translate(t[3], env))
    if op == "gen":
        x = ("T", t[1])
        return ("gen", t[1], lam(witness(x), lambda m:
            translate(t[2], {**env, x: m})))
    ensure(op == "at", "term")
    x = star(t[2])
    m = env[x] if x[0] == "T" else nil(x)
    return at(translate(t[1], env), x, m)


def marked(ty0, value, sites, replace=None, probe=None):
    # Only the selected answer binders of result(X) get a mark.
    if not sites or ty0[0] == "T":
        return value
    if ty0[0] == "arr":
        i, o = ty0[1:]
        return lam(i, lambda x: marked(o, call(value, marked(i, x, sites, replace, probe)),
                                       sites, replace, probe))
    k, child = ty0[1:]
    if k in sites:
        src = child[1][1]
        ensure(same(ty0, result(src)), "a result slot")
        if probe is not None:
            return gen(lambda b: lam(arr(src, b), lambda f:
                at(value, b, lam(src, lambda z:
                    call(f, marked(src, at(probe, src, z), sites, replace, probe))))))
        label = src if replace is None else replace
        guard = arr(p.L, label, label)
        point = const(p.L, identity(label))
        return gen(lambda b: lam(arr(src, b), lambda f: call(
            at(value, arr(guard, b), lam(src, lambda z:
                const(guard, call(f, marked(src, z, sites, replace, probe))))), point)))
    return gen(lambda t: marked(sf.sub(child, k, t), at(value, t), sites, replace, probe))


def underlying():
    # G(G(I)) into levels.target. The outer pack and the free child both
    # supply their hidden argument to the same binder of action(P).
    raw = G(I)
    target = levels.target
    _, e, d = levels.pair(2)
    c = gen(lambda x: lam(arr(x, raw), lambda j: call(e, pack(raw, x, j))))
    p.closed(c, all_t(lambda x: arr(arr(x, raw), target)))
    p.closed(d, arr(target, G(raw)))
    return raw, target, c, d


def programs(raw, target, c, d):
    u, t = star(raw), star(target)
    v, w = result(u), result(t)
    e = translate(c)
    dec = translate(d)
    p.closed(e, star(all_t(lambda x: arr(arr(x, raw), target))))
    p.closed(dec, star(arr(target, G(raw))))
    # The recursor on the smaller carrier is deliberately free.
    rho = free(all_t(lambda y: arr(p.step(v, y), v, y)))

    def make(q):
        term = gen(lambda y: lam(p.step(v, y), lambda g: const(y,
            at(g, v, identity(v), at(rho, y, g), q))))
        return gen(lambda b: lam(arr(t, b), lambda k:
            call(k, at(e, u, term, identity(u)))))

    def read(y, g, z):
        seed = at(g, sf.O, lam(sf.O, lambda o: at(o, v)),
                  lam(sf.O, lambda o: at(o, y)), pack(sf.O, sf.O, identity(sf.O)))
        h = gen(lambda x: two(witness(x), arr(x, u), lambda m, j:
            at(m, y, p.lift_step(result(x), y, g, promote(x, u, j)), seed)))
        return at(z, y, lam(t, lambda b: at(call(dec, b), y, nil(y), h)))

    constructor = lam(G(v), make)
    recursor = gen(lambda y: two(p.step(v, y), w, lambda g, z: read(y, g, z)))
    ensure(same(ty(constructor), arr(G(v), w)), "constructor type")
    p.closed(recursor, all_t(lambda y: arr(p.step(v, y), w, y)))
    return u, t, v, w, constructor, recursor, rho


def observer(v, r, node):
    step = gen(lambda x: two(arr(x, v), arr(x, G(v)), lambda j, _:
        lam(G(x), lambda q: mapped(x, v, j, q))))
    return at(r, G(v), step, node)


def run():
    raw, target, c, d = underlying()
    u, t, v, w, build, r, rho = programs(raw, target, c, d)
    src = raw[2][1][1]
    dst = levels.action(("T", target[1]))[1]
    local = result(("T", src))[1]
    site = result(("T", dst))[1]
    outer = v[1]
    y, x = atom(), atom()
    payload, g = free(G(v)), free(p.step(v, y))
    j, s = free(arr(x, v)), free(H(v, y))
    encoded = call(build, pack(v, x, j))
    for tag in (False, True):
        mark = {site} if tag else set()
        slots = {outer, local} if tag else set()
        eff = lam(v, lambda h: marked(v, h, slots))
        seen = at(r, y, g, marked(w, call(build, payload), mark))
        step = p.lift_step(v, y, g, eff)
        expected = at(g, v, eff, at(rho, y, step), payload)
        check("step %s" % tag, y, seen, expected)
        reply = at(observer(v, r, marked(w, encoded, mark)), y, s)
        check("map %s" % tag, y, reply, at(s, x, compose(x, eff, j)))
        if tag:
            for name, wrong in (("outer", {outer}), ("local", {local})):
                h = lam(v, lambda q: marked(v, q, wrong))
                check("omission " + name, y, reply, at(s, x, compose(x, h, j)), False)
            h = lam(v, lambda q: marked(v, q, slots, replace=I))
            check("wrong callback types", y, reply, at(s, x, compose(x, h, j)), False)
            check("same recursive parameter", y, seen,
                  at(g, v, eff, at(rho, y, g), payload), False)

    probe = free(all_t(lambda z: arr(z, z)))
    reply = at(observer(v, r, marked(w, encoded, {site}, probe=probe)), y, s)
    eff = lam(v, lambda h: marked(v, h, {outer, local}, probe=probe))
    check("parent input probe", y, reply, at(s, x, compose(x, eff, j)))
    for name, wrong in (("outer", {outer}), ("local", {local})):
        h = lam(v, lambda q: marked(v, q, wrong, probe=probe))
        check("lost parent " + name, y, reply, at(s, x, compose(x, h, j)), False)
    # Weak heads before the first actual demand of the arbitrary probe.
    who, args = spine(sf.head(reply))
    ensure(who == s, "handler")
    z, b = free(x), atom()
    k = free(arr(u, b))
    who, args = spine(sf.head(at(call(args[1][1], z), b, k)))
    ensure(who == j, "free map")
    who, args = spine(sf.head(call(args[-1][1], free(u))))
    ensure(who == k, "callback before probe")
    term = args[0][1]
    shape = u
    while shape[0] != "T":
        if shape[0] == "all":
            fresh = atom()
            term = at(term, fresh)
            shape = sf.sub(shape[2], shape[1], fresh)
        else:
            term = call(term, free(shape[1]))
            shape = shape[2]
    who, args = spine(sf.head(term))
    ensure(who == probe and same(args[0][1], u), "probe at prior choice")
    print("PASS observer, map and callback heads before probe[U]")

    return v, w, u, dst, site, r, encoded, j, x, y, s


class Returns(Future):
    def __init__(self):
        super().__init__("marked parents")
        self.saved = []

    def inspect(self, x, chain):
        super().inspect(x, chain)
        data = [self.incoming[t] for t in (x, *chain)]
        used = set().union(*data)
        self.saved.append((x, list(self.branch), [self.matches[i] for i in used]))


def routes(v, w, u, dst, site, r, encoded, j, x, y, s):
    tr = Returns()
    tr.fresh.update((x, y))
    head, args = tr.head(at(observer(v, r, tr.seal(Gate(w, {}, 1), encoded)), y, s))
    ensure(head == s and [op for op, _ in args] == ["at", "app"], "observer")
    ensure(tr.plain(tr.raw(args[0][1])) == x, "free X")
    tr.compare(tr.raw(args[1][1]), j)

    calls = [(q, chain) for q, chain in tr.histories
             if any(tr.tags[i][1] == site for i in chain)]
    ensure(len(calls) == 2 and all(len(ch) == 1 for _, ch in calls), "two sole transfers")
    (outer, (first,)), (inner, (second,)) = calls
    ensure(first != second and outer != inner, "different activations and operands")
    ((z, (given,)),) = [(q, ch) for q, ch in tr.histories
                        if any(tr.tags[i][1] == dst for i in ch)]
    for label, parameter, response, activation in (
            ("outer", u, outer, first), ("inner", z, inner, second)):
        parent = tr.locations[activation].env[dst][2]
        ensure(same(tr.plain(parent), parameter), "parent operand")
        ensure((parent == given) == (label == "inner"), "only inner parent freshly given")
        paths = [path for typ, path in tr.carries if same(typ, arr(parameter, response))]
        ensure(len(paths) == 1 and len(paths[0]) == 1, "direct transfer of callback")
        gate = paths[0][0]
        ensure(gate.ty == arr(("T", dst), ("T", site)), "written field")
        ensure(gate.env[site][2] == activation and gate.env[dst][2] == parent, "actual call")
    earlier = tr.locations[first].env[dst][2]
    matches = []
    for operand, branch, used in tr.saved:
        if operand == outer:
            continue
        at_u, old_choices, _ = branch[1]
        ensure(same(tr.plain(ty(at_u.var)), u) and earlier in old_choices, "previous U")
        pos, = at_u.route
        gate = at_u.gates[pos]
        ensure(gate.ty == ("T", dst) and gate.env[site][2] == first,
               "terminal below the first answer")
        taking = [entry for entry in used if entry[0] == earlier and
                  entry[2].lineage[1] == pos]
        ensure(len(taking) == 1 and taking[0][2].env[site][2] == first, "used exact terminal")
        matches.extend(taking)
    ensure(len(matches) == 18 and all(m is matches[0] for m in matches), "one common pair")
    print("PASS one matched return for all", len(matches), "later fresh operands")
    print("PASS two sole transfers and two single-gate callbacks,",
          tr.counts["retractions"], "retractions,", tr.counts["paths"], "paths")


def power_control():
    # Force the first hidden transfer to pass through a second, genuine map.
    # Base G(I), middle G²(I), target levels.target. Each comparison is open.
    raw = G(I)
    mid = G(raw)
    target = levels.target
    _, e, d = levels.pair(3)
    top = p.translate(gen(lambda x: lam(arr(x, mid), lambda j:
        call(e, pack(mid, x, j)))))
    get = p.translate(d)
    lower = p.translate(gen(lambda x: lam(arr(x, raw), lambda j: pack(raw, x, j))))
    u = p.star(raw)
    t = p.star(target)
    p.closed(top, p.star(all_t(lambda x: arr(arr(x, mid), target))))
    p.closed(lower, p.star(all_t(lambda x: arr(arr(x, raw), mid))))
    p.closed(get, p.star(arr(target, G(mid))))
    x, y = atom(), atom()
    j, s = free(arr(x, u)), free(H(u, y))
    inner = at(lower, x, p.nothing(x), p.nil(x), j)
    code = at(top, I, p.some(I, a.unit), p.nil(I), const(I, inner))
    h = p.handler(u, lambda b, opt, m, v: at(s, b, v))
    default = at(s, sf.O, lam(sf.O, lambda o: at(o, u)))
    out = p.handler(p.star(mid), lambda b, opt, m, v:
        at(opt, y, lam(b, lambda z: at(call(v, z), y, p.nothing(y), p.nil(y), h)), default))
    old = levels.action(("T", target[1]))[1]
    local = raw[2][1][1]
    for k in (0, 1, 2):
        actual = at(call(get, p.mark(t, code, {old: k})), y, p.nothing(y), p.nil(y), out)
        start = arr(*([p.domain] * k), x)
        result_map = lam(start, lambda z:
            p.mark(u, call(j, call(z, *([p.point] * k))), {local: k}))
        check("second hidden choice %d" % k, y, actual, at(s, start, result_map))
        if k:
            wrong = lam(start, lambda z: call(j, call(z, *([p.point] * k))))
            check("no inner mark %d" % k, y, actual, at(s, start, wrong), False)
            wrong = lam(x, lambda z: p.mark(u, call(j, z), {local: k}))
            check("no hidden mark %d" % k, y, actual, at(s, x, wrong), False)


def separation(early):
    u = all_t(lambda x: arr(arr(x, I), x, I))
    target = all_t(lambda q: arr(arr(u, q), arr(q, u), u))
    def use(w, f, g):
        if not early:
            return call(g, call(f, w))
        def field(x, k, a0):
            frozen = gen(lambda y: const(arr(y, I), const(y, at(w, x, k, a0))))
            return at(call(g, call(f, frozen)), x, k, a0)
        return gen(lambda x: two(arr(x, I), x, lambda k, a0: field(x, k, a0)))
    e = lam(u, lambda w: gen(lambda q: two(arr(u, q), arr(q, u),
        lambda f, g: use(w, f, g))))
    d = lam(target, lambda t: at(t, u, identity(u), identity(u)))
    p.closed(e, arr(u, target))
    p.closed(d, arr(target, u))
    z = free(u)
    check("early " + str(early), u, call(d, call(e, z)), z)
    tr = Returns()
    tr.compare(call(d, tr.seal(Gate(target, {}, 1), call(e, z))), z)
    ensure(len(tr.matches) == 1, "one early pair")
    shape = [len(used) for _, _, used in tr.saved]
    ensure(shape == ([0, 1, 0] if early else [1, 1, 1]), "exact surviving operands")
    ensure(tr.counts["off path"] == int(early), "discarded type application")
    print("PASS early", early, "used matches", shape)


if __name__ == "__main__":
    routes(*run())
    power_control()
    separation(False)
    separation(True)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
