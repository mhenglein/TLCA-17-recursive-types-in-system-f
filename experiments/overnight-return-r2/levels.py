"""A fixed target with one earlier type choice for many later returns."""
from functools import cache

import activations as a
import later as l
from activations import (all_t, arr, at, call, check, ensure, free,
                         gen, G, H, I, lam, pack, sf, two, unit)
from paths import same


@cache
def layer(n):
    return I if n == 0 else G(layer(n-1))


@cache
def action(p):
    return all_t(lambda b: arr(arr(b, l.z(p)), p))


target = all_t(lambda p: arr(arr(I, p), action(p), l.z(p)))


def abstract(types, body, args=()):
    if not types:
        return body(*args)
    return lam(types[0], lambda x: abstract(types[1:], body, args+(x,)))


def folded():
    # A fixed observer with fields for the base value, rebuilt value and node.
    t = target
    slots = (I, t, G(t))
    state = all_t(lambda y: arr(arr(*slots, y), y))

    def triple(*terms):
        return gen(lambda y: lam(arr(*slots, y), lambda k: call(k, *terms)))

    def get(i, v):
        return at(v, slots[i], abstract(slots, lambda *args: args[i]))

    def wrap(entry):
        return gen(lambda r: two(arr(I, r), action(r), lambda b, k:
            gen(lambda y: lam(arr(r, y), lambda f: entry(r, b, k, y, f)))))

    def c0(z):
        return wrap(lambda r, b, k, y, f: call(f, call(b, z)))

    def cons(q):
        return wrap(lambda r, b, k, y, f: at(q, y, gen(lambda x: lam(arr(x, t), lambda j:
            call(f, at(k, x, lam(x, lambda z: at(call(j, z), r, b, k))))))))

    def join(w, read):
        return wrap(lambda r, b, k, y, f: at(w, y,
            lam(read[0], lambda z: at(at(read[1](z), r, b, k), y, f))))

    def algebra(src, lookup, finish):
        return gen(lambda x: lam(arr(x, l.z(src)), lambda j:
            finish(pack(t, x, lam(x, lambda z: join(call(j, z), (src, lookup)))))))

    leaf = lam(I, c0)
    node = algebra(t, lambda x: x, cons)
    def whole(x):
        return join(at(x, t, leaf, node), (t, lambda z: z))

    rebuild = lam(t, whole)

    first = lam(I, lambda i: triple(i, c0(i), pack(t, sf.O, lam(sf.O, lambda o: at(o, t)))))
    more = algebra(state, lambda v: get(1, v), lambda q: triple(unit, cons(q), q))
    def view(x):
        return at(x, state, first, more)

    restore = lam(t, lambda x: join(view(x), (state, lambda z: get(1, z))))
    observe = lam(t, lambda x: gen(lambda y: lam(H(t, y), lambda k:
        at(view(whole(x)), y, lam(state, lambda z: at(get(2, z), y, k))))))
    read0 = lam(t, lambda x: gen(lambda y: lam(y, lambda z:
        at(view(whole(x)), y, lam(state, lambda v: at(get(0, v), y, z))))))
    return leaf, lam(G(t), cons), rebuild, restore, read0, observe


def vector(n):
    slots = tuple(layer(i) for i in range(n+1))
    state = all_t(lambda y: arr(arr(*slots, y), y))

    def make(*terms):
        return gen(lambda y: lam(arr(*slots, y), lambda k: call(k, *terms)))

    def get(i, v):
        return at(v, layer(i), abstract(slots, lambda *args: args[i]))

    def read(i, w):
        if i == 0:
            return gen(lambda y: lam(y, lambda z: at(w, y, lam(state, lambda v: at(get(0, v), y, z)))))
        return gen(lambda y: lam(H(layer(i-1), y), lambda k:
            at(w, y, lam(state, lambda v: at(get(i, v), y, k)))))

    def base(x):
        return make(x, *(pack(layer(i), sf.O, lam(sf.O, lambda o: at(o, layer(i))))
                         for i in range(n)))

    def step(b, f):
        return make(unit, *(pack(layer(i), b, lam(b, lambda x: read(i, call(f, x))))
                            for i in range(n)))
    return state, lam(I, base), gen(lambda b: lam(arr(b, l.z(state)), lambda f: step(b, f))), read


def pair(n):
    def store(i, z, p, base, step):
        def pick(y, k):
            if i == 0:
                return call(k, call(base, z))
            return at(z, y, gen(lambda b: lam(arr(b, layer(i-1)), lambda f:
                call(k, at(step, b, lam(b, lambda x:
                    store(i-1, call(f, x), p, base, step)))))))
        return gen(lambda y: lam(arr(p, y), lambda k: pick(y, k)))

    state, base, step, read = vector(n)
    e = lam(layer(n), lambda z: gen(lambda p:
        two(arr(I, p), action(p), lambda u, v: store(n, z, p, u, v))))
    d = lam(target, lambda t: read(n, at(t, state, base, step)))
    return state, e, d


class Counts(l.Future):
    def __init__(self, name):
        super().__init__(name)
        self.rows = []

    def inspect(self, x, chain):
        start = len(self.moves)
        super().inspect(x, chain)
        used = set().union(*(self.incoming[entry] for entry in (x, *chain)))
        data = [self.matches[m] for m in used]
        sites = {t for t, _, _ in data}
        depth = len(self.branch)
        height = max(self.locations[i].depth for i in chain)
        loss = len(self.moves) - start
        ensure(height + loss >= depth, "one unit per missed level")
        credit = 0
        for name, g, h in data:
            r = self.locations[name].depth
            if min(g.depth, h.depth) > r:
                credit += g.depth+h.depth-2*r-2
        ensure(height + credit >= depth, "pair capacity")
        self.rows.append((depth, height, loss, len(data), sites))


def test(n, programs=None):
    if programs is None:
        state, e, d = pair(n)
    else:
        state, e, d = target, *programs
    l.p.closed(e, arr(layer(n), target))
    l.p.closed(d, arr(target, layer(n)))
    z = free(layer(n))
    check("finite level %d" % n, layer(n), call(d, call(e, z)), z)
    tr = Counts(str(n))
    tr.compare(call(d, tr.seal(l.Gate(target, {}, 1), call(e, z))), z)
    last = tr.rows[-1]
    depth, height, loss, matched, sites = last
    print(n, "last", depth, height, loss, matched, len(sites), "all", sum(r[3] for r in tr.rows))
    ensure(depth == 2*n and height == 2, "actual source and target positions")
    ensure(len(sites) == 1 and all(same(tr.plain(tr.tags[s][0]), state) for s in sites),
           "one initial choice")
    ensure(set().union(*(r[4] for r in tr.rows)) == sites, "one activation across all passes")
    ensure(next(iter(tr.tags)) in sites, "at the first public slot")
    ensure(all(tr.plain(op) in tr.fresh for tag, (op, _) in tr.tags.items()
               if tag not in sites), "all other choices erase to exterior atoms")
    ensure((loss, matched, sum(r[3] for r in tr.rows)) ==
           (max(0, 2*n-1), n+1, n*n+n+1), "observed counts")
    return tr


def fixed(limit):
    t = target
    e, c, j0, j1, d, obs = folded()
    for op, a0, b0 in ((e, I, t), (c, G(t), t), (j0, t, t),
                       (j1, t, t), (d, t, I), (obs, t, G(t))):
        l.p.closed(op, arr(a0, b0))
    q, i, w = free(G(t)), free(I), free(t)
    correction = a.compose(t, j1, j0)
    for name, op in (("whole", j0), ("triple", j1)):
        check(name + " base", t, call(op, call(e, i)), call(e, i))
        check(name + " constructor", t, call(op, call(c, q)),
              call(c, a.mapped(t, t, op, q)))
        check(name + " arbitrary variable", t, call(op, w), w, False)
    check("fixed step", G(t), call(obs, call(c, q)), a.mapped(t, t, correction, q))
    check("fixed step open identity", G(t), call(obs, call(c, q)), q, False)
    x, y = a.atom(), a.atom()
    j, s = free(arr(x, t)), free(H(t, y))
    raw = at(call(obs, call(c, pack(t, x, j))), y, s)
    check("same free index", y, raw, at(s, x, a.compose(x, correction, j)))
    check("open failure", y, raw, at(s, x, j), False)
    for n in range(limit+1):
        test(n, (e, d))
        if n == limit:
            break
        e = lam(G(layer(n)), lambda q: call(c, a.mapped(layer(n), t, e, q)))
        d = lam(t, lambda w: a.mapped(t, layer(n), d, call(obs, w)))


if __name__ == "__main__":
    for n in (0, 1, 2, 3, 4):
        test(n)
    fixed(3)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
