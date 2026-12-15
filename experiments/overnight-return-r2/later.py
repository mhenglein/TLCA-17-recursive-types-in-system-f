"""Follow later type transfers back through earlier open term arguments."""
from dataclasses import replace
from functools import cache

import activations as a
import joint as j
import power as p
from activations import (all_t, arr, at, atom, call, ensure, free, gen, identity,
                         lam, nf, sf, two)
from paths import Gate, Links, Trace, put, same, ty, word


def quantified(t):
    return t[0] == "all" or (t[0] == "arr" and (quantified(t[1]) or quantified(t[2])))


def survivors(indices, letters):
    result = []
    for i in indices:
        if result and letters[result[-1]] == letters[i]:
            result.pop()
        else:
            result.append(i)
    return result


class Future(Trace):
    def __init__(self, name):
        super().__init__(name)
        self.branch = []
        self.escapes = []
        self.moves = []
        self.touched = []
        self.annotations = {}
        self.incoming = {}

    @cache
    def raw(self, t):
        # A tagged variable operand is a fresh key in this trace only.
        # Erase the keys before every type check and before child passes.
        if t[0] == "T":
            return self.annotations.get(t, (t, None))[0]
        if t[0] == "v":
            return t
        if t[0] in ("lam", "gen", "all"):
            return (t[0], t[1], *(self.raw(x) for x in t[2:]))
        return (t[0], self.raw(t[1]), self.raw(t[2]))

    def slot(self, key, arg):
        self.incoming[key] = self.annotations.get(arg, (arg, frozenset()))[1]
        return self.raw(arg)

    def marker(self, skeleton, value, marks):
        if skeleton[0] == "T" and skeleton not in self.tags:
            return value
        t = ty(self.raw(value))
        op = free(arr(t, t))
        self.markers[op] = (skeleton, frozenset(marks))
        return call(op, value)

    def matched(self, src, old_marks):
        # Both ends of the pair sit at the same type. Keep only the original
        # skeleton. Later substitutions at a bound variable are unmarked.
        return self.marker(ty(self.raw(src)), src, old_marks | {len(self.matches)-1})

    def through(self, h, args, pending):
        plan, marks = self.markers[h]
        ensure(args and args[0][0] == "app", "whole identity")
        src = args[0][1]
        args = args[1:]
        while plan[0] != "T":
            op, x = args.pop(0)
            if plan[0] == "all":
                ensure(op == "at", "actual private type opening")
                value = self.raw(x)
                if self.plain(value) in self.fresh:
                    self.touched.append((self.plain(value), marks))
                    if len(marks) > 1:
                        self.counts["nested"] += 1
                    # Keep marks on this operand, not on every use of this type.
                    before = self.annotations.get(x, (x, frozenset()))[1]
                    x = atom()
                    self.annotations[x] = (value, before | marks)
                src = at(src, x)
            else:
                ensure(op == "app", "private input")
                src = call(src, self.marker(plan[1], x, marks))
            plan = plan[2]
        if plan in self.tags and pending:
            ensure(plan == pending[-1][0] and not args, "inherited mark")
            pending[-1][3].update(marks)
        return put(src, args)

    def enter(self, child):
        entries = iter(child.sites)

        def rec(t):
            if t[0] == "app" and t[1] in self.gates:
                g = self.gates[t[1]]
                i = next(entries)
                ensure(len(g.lineage) == len(self.branch), "all earlier occurrences")
                copy = replace(g, lineage=g.lineage+(i,))
                return self.seal(copy, rec(t[2]))
            if t[0] == "v":
                return t
            if t[0] == "app":
                return call(rec(t[1]), rec(t[2]))
            if t[0] == "at":
                return at(rec(t[1]), t[2])
            return (*t[:-1], rec(t[-1]))

        value = rec(child.t)
        ensure(same(ty(value), ty(child.t)), "separate occurrences")
        return value

    def inspect(self, x, chain):
        supplied = set().union(*(marks for bare, marks in self.touched if bare == x))
        used = set().union(*(self.incoming[entry] for entry in (x, *chain)))
        ensure(used <= supplied, "bare origins use actual openings")
        self.counts["off path"] += len(supplied - used)
        self.counts["later variables"] += 1
        chosen = list(range(len(chain)))
        layers = []
        depth = len(self.branch)
        for r in range(depth-1, -1, -1):
            cut, old, start = self.branch[r]
            sets = Links()
            witnesses = []
            for index, (name, left, right) in enumerate(self.matches[start:], start):
                if name not in old:
                    continue
                a0, b0 = left.lineage[r], right.lineage[r]
                if a0 == b0:
                    continue
                raw = self.plain(self.tags[name][0])
                if quantified(raw) and index not in used:
                    self.counts["inert"] += 1
                if index in used:
                    ensure(quantified(raw), "a used private universal")
                    sets.join(a0, b0, name)
                    witnesses.append((name, a0, b0, raw))

            # Build adjacent reduced words for all regions.
            labels = {i: sets.color(i) for i in cut.sites}
            words = {0: []}
            for i in cut.sites:
                words[i] = word(words[cut.regions[i]] + [labels[i]])
            image = [self.locations[tag].lineage[r] for tag in chain]
            projected = [labels[i] for i in image]
            view = (-1)**(depth-1-r)
            expected = [labels[i] for i in cut.route][::view]
            ensure(word(projected) == word(expected), "future transfer word")
            if word(image) != cut.route[::view]:
                ensure(witnesses, "missing quantified match")
                self.escapes.append((cut, image, witnesses))

            # Check each actual transfer at its two prescribed endpoints.
            here = []
            for i in image[::view]:
                sides = (words[cut.regions[i]], words[i])
                ensure(here in sides, "departure color")
                here = word(here + [labels[i]])
                ensure(here in sides, "arrival color")
            ensure(here == words[cut.route[-1]], "final color")

            chosen = survivors(chosen, projected)
            live = survivors(cut.route[::view], labels)
            ensure([projected[i] for i in chosen] == [labels[i] for i in live],
                   "consistent nested reductions")
            layers.append((r, cut, image, labels, witnesses))
            self.counts["projections"] += 1

        for i in chosen:
            g = self.locations[chain[i]]
            extra = 0
            for r, cut, image, labels, witnesses in layers:
                v = image[i]
                origin = [site for site in cut.route if labels[site] == labels[v]]
                ensure(origin, "touches term route")
                ensure(all(cut.gates[site].born == r for site in origin), "fresh origin")
                if cut.gates[v].born == r:
                    extra += 1
                    continue
                ensure(cut.gates[v].born < r, "old occurrence")
                ensure(any(labels[x] == labels[v] and
                           ((cut.gates[x].born == r) != (cut.gates[y].born == r))
                           for _, x, y, _ in witnesses), "actual old/new pair")
                self.moves.append((r, g.depth, witnesses))
            ensure(g.depth >= extra, "depth bound")

    def visit(self, branch, children):
        for x, chain in branch[-1][2]:
            self.inspect(x, chain)
        for child in children:
            t = self.enter(child)
            start = len(self.matches)
            active = len(self.touched)
            self.branch.append((child, set(self.tags), start))
            self.compare(t, child.var, len(branch), branch)
            self.branch.pop()
            self.matches = self.matches[:start]
            self.touched = self.touched[:active]


def probe(name, u, w, e, d):
    tr = Future(name)
    x = free(u)
    ensure(same(ty(e), arr(u, w)) and same(ty(d), arr(w, u)), "pair types")
    ensure(nf(call(d, call(e, x))) == x, "open identity")
    tr.compare(call(d, tr.seal(Gate(w, {}, 1), call(e, x))), x)
    print(name, tr.counts["later variables"], "variables,",
          tr.counts["projections"], "projections,", len(tr.escapes),
          "fail without links,", len(tr.moves), "old uses,", tr.counts["inert"], "unused,", tr.counts["off path"], "off path")
    return tr


def z(t):
    return all_t(lambda r: arr(arr(t, r), r))


def control():
    # P is chosen at the whole S before the first demand of the fresh A.
    def mk(p):
        return all_t(lambda y: arr(y, p))

    def field(p):
        return all_t(lambda t: arr(arr(p, t), t))

    s = all_t(lambda t: arr(mk(t), t))
    target = all_t(lambda p: arr(mk(p), z(field(p))))
    pack = gen(lambda y: lam(y, lambda x: gen(lambda t: lam(mk(t), lambda k: at(k, y, x)))))

    def code(a0, p0, u, r, h):
        return at(a0, r, lam(s, lambda v: call(h, gen(lambda t: lam(arr(p0, t),
            lambda m: at(v, t, gen(lambda y: lam(y, lambda x: call(m, at(u, y, x))))))))))

    e = lam(z(s), lambda a0: gen(lambda p0: lam(mk(p0), lambda u: gen(lambda r:
        lam(arr(field(p0), r), lambda h: code(a0, p0, u, r, h))))))

    def decode(t, r, f):
        return at(at(t, s, pack), r, lam(field(s), lambda w: call(f, gen(lambda a0:
            lam(mk(a0), lambda k: at(w, a0, lam(s, lambda n: at(n, a0, k))))))))

    d = lam(target, lambda t: gen(lambda r: lam(arr(s, r), lambda f: decode(t, r, f))))
    p.closed(e, arr(z(s), target))
    p.closed(d, arr(target, z(s)))
    tr = probe("whole source", z(s), target, e, d)
    ensure(any(r == 2 and dep == 1 and any(same(raw, s) for _, _, _, raw in ws)
               for r, dep, ws in tr.moves), "whole source required")
    return tr


def nested(dummy=False):
    # The value at P crosses a second identity chosen at an older opaque
    # type. At Q the dummy variant consumes Y then discards that operand.
    qtype = all_t(lambda _: a.I) if dummy else a.I
    qvalue = gen(lambda _: a.unit) if dummy else a.unit
    def mk(t):
        return all_t(lambda b: arr(b, t))

    def field(q, t):
        return all_t(lambda r: arr(arr(q, t, r), r))

    s = all_t(lambda r: arr(mk(r), r))
    target = all_t(lambda q: all_t(lambda t: arr(mk(t), q, a.I, z(field(q, t)))))
    pack = gen(lambda y: lam(y, lambda x: gen(lambda t: lam(mk(t), lambda k: at(k, y, x)))))

    def step(p0, q, t, u, w, jumper, r, h):
        def serve(v, b, m):
            return at(v, b, gen(lambda y: lam(y, lambda x:
                call(m, w, at(jumper, t, at(u, y, x))))))
        return at(p0, r, lam(s, lambda v: call(h, gen(lambda b:
            lam(arr(q, t, b), lambda m: serve(v, b, m))))))

    e = lam(z(s), lambda p0: gen(lambda q: gen(lambda t:
        two(mk(t), q, lambda u, w: lam(a.I, lambda jumper: gen(lambda r:
            lam(arr(field(q, t), r), lambda h: step(p0, q, t, u, w, jumper, r, h))))))))

    def decode(t, r, f):
        def value(v, b, k):
            def use(i, n):
                if dummy:
                    return at(n, b, gen(lambda y: lam(y, lambda x:
                        at(at(i, y), b, at(k, y, x)))))
                return at(at(i, a.I, a.unit), b, at(n, b, k))
            return at(v, b, two(qtype, s, use))
        return at(at(at(t, qtype), s, pack, qvalue, a.unit), r,
                  lam(field(qtype, s), lambda v: call(f, gen(lambda b:
                      lam(mk(b), lambda k: value(v, b, k))))))

    d = lam(target, lambda t: gen(lambda r: lam(arr(s, r), lambda f: decode(t, r, f))))
    p.closed(e, arr(z(s), target))
    p.closed(d, arr(target, z(s)))
    trace = probe("ignored application" if dummy else "nested and unused", z(s), target, e, d)
    ensure(trace.counts["nested"] and trace.counts["inert"], "active and unused cases")
    ensure(trace.counts["off path"] == int(dummy), "ignore the extra type application")


def main():
    control()
    nested()
    nested(True)
    probe("identity", a.S, a.S, identity(a.S), identity(a.S))
    for mode in ("bare", "compound"):
        probe(mode, a.S, a.W, a.encode, lam(a.W, lambda t: a.from_w(t, mode)))
    probe("reader", p.U, p.U, p.e0, p.d0)
    probe("translated", p.star(p.U), p.star(p.U), p.translate(p.e0), p.translate(p.d0))
    v = j.shell(a.I)
    e = lam(v, lambda w: j.put(v, w))
    d = lam(j.shell(v), lambda t: at(t, v, two(j.method(v), v,
        lambda q, z0: call(j.act(a.I, j.use(z0, q)), z0))))
    probe("joint", v, j.shell(v), e, d)
    print(sf.steps, "cached contractions")


if __name__ == "__main__":
    main()
