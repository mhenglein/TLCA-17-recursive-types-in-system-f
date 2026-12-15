"""Replay open cuts with two ways of retyping old public choices, (66) and (67).

Run a mode per process. Resource limits give UNKNOWN. The ordinary evaluation
does not use labels. A second calculation starts from the actual residual.
"""
from collections import Counter
from dataclasses import dataclass
import sys

import activations as a
import later
import levels
import power
from activations import (I, all_t, arr, at, atom, call, ensure, free, gen, identity,
                         lam, nf, sf, two, unit)
from paths import Gate, Links, Trace, put, same, spine, ty, word
from weights import word as weight


def across(q, c):
    return q[:-1] if q and q[-1] == c else q + (c,)


@dataclass
class Door:
    src: tuple
    dst: tuple
    origin: int
    source_word: tuple
    target_word: tuple


class Replay:
    """Use fresh identifier copies. Keep labels on binders in type comparisons."""
    def __init__(self, tr, cut, counts):
        self.tr, self.cut, self.counts = tr, cut, counts
        self.assign, self.received, self.letters = {}, {}, Links()
        self.q, self.bound, self.gates = {}, {}, {}
        self.old, self.copies, self.expanded = {}, {}, {}
        self.occurrences, self.old_uses = Counter(), Counter()
        self.after, self.before = [], []
        self.same_site = 0
        self.labels = {0: ()}
        for i, g in cut.gates.items():
            for k in sf.free(g.ty):
                tag = g.env[k][2]
                self.letters.join(tag, i, None)
                self.old_uses[tag] += 1
        for i in cut.sites:
            self.labels[i] = across(self.labels[cut.regions[i]], self.letters.color(i))
        self.answer = self.labels[cut.route[-1]]
        self.iterator = iter(cut.sites)
        self.root, ordinary = self.copy(cut.t, 0, {})
        ensure(next(self.iterator, None) is None, "all gate occurrences accounted for")
        self.old_tags = set(self.assign)
        self.repeats = {v: (t, q) for (t, q), v in self.old.items() if t in tr.tags}
        self.active = set()
        self.counts["shared slots"] += sum(n > 1 for n in self.old_uses.values())
        self.counts["atom copies"] += len(self.old) - len({k for k, _ in self.old})
        self.counts["cuts"] += 1
        # Erase (67) by expanding each assigned atom, to obtain (66).
        # Check the resulting no-gate term at fresh free term variables.
        result_type = self.infer(self.root)
        ensure(same(result_type, ty(self.root)), "forget labels")
        ensure(same(self.erase(result_type), ty(ordinary)), "first test typing")
        z = nf(ordinary)
        self.f = self.expanded[z]
        r, f = self.copies[self.f]
        ensure(r == cut.route[-1] and f == cut.var and same(ty(z), ty(ordinary)),
               "same contributing copy")
        for arg, key in tr.leaves(ty(cut.t)):
            chain = []
            for base in (key[0], self.endpoint(ty(f), arg)):
                while base in tr.tags:
                    chain.append(base)
                    base = tr.tags[base][0]
            if key[0] == arg:
                chain.reverse()
            ensure(tuple(word([self.letters.color(i) for i in chain])) == self.answer,
                   "first test ordered path")
            self.counts["earlier names"] += 1

    def endpoint(self, t, arg):
        ends = {name for x, (name, pos) in self.tr.leaves(t) if x == arg and not pos}
        ensure(len(ends) == 1, "uniform endpoint")
        return next(iter(ends))

    def fresh_type(self, q, bound=False):
        x = ("T", next(sf.ids)) if bound else atom()
        self.q[x[1]] = q
        return x

    def typ(self, t, q, local=None):
        local = {} if local is None else local
        if t[0] == "all":
            v = self.fresh_type(q, True)
            return ("all", v[1], self.typ(t[2], q, {**local, t[1]: v}))
        if t[0] == "arr":
            return arr(self.typ(t[1], q, local), self.typ(t[2], q, local))
        if t[1] in local:
            return local[t[1]]
        if (t, q) not in self.old:
            v = self.fresh_type(q)
            self.old[t, q] = v
            if t in self.tr.tags:
                u = self.tr.tags[t][0]
                receiving = () if self.tr.collapse and u[0] == "all" else q
                self.assign[v] = self.typ(u, across(receiving, self.letters.color(t)))
        return self.old[t, q]

    def erase(self, t):
        if t in self.assign:
            return self.erase(self.assign[t])
        if t[0] == "all":
            return ("all", t[1], self.erase(t[2]))
        if t[0] == "arr":
            return arr(self.erase(t[1]), self.erase(t[2]))
        return t

    def annotated(self, t):
        # Embed labels at universal binders for ordinary alpha comparison.
        if t[0] == "all":
            marker = self.bound.setdefault(self.q[t[1]], ("T", -t[1]-1))
            return ("all", t[1], arr(marker, self.annotated(t[2])))
        if t[0] == "arr":
            return arr(self.annotated(t[1]), self.annotated(t[2]))
        return t

    def equal(self, a0, b0):
        return same(self.annotated(a0), self.annotated(b0))

    def instantiate(self, t, operand):
        ensure(t[0] == "all", "universal type")
        if operand[0] == "T":
            ensure(self.q[operand[1]] == self.q[t[1]], "wrong bare label")
        return sf.sub(t[2], t[1], operand)

    def infer(self, t, local=None):
        local = {} if local is None else local
        op = t[0]
        if op == "v":
            return local[t[1]] if t[1] in local else a.terms[t[1]]
        if op == "gen":
            return ("all", t[1], self.infer(t[2], local))
        if op == "lam":
            return arr(t[2], self.infer(t[3], {**local, t[1]: t[2]}))
        result = self.infer(t[1], local)
        if op == "at":
            return self.instantiate(result, t[2])
        ensure(result[0] == "arr" and self.equal(result[1], self.infer(t[2], local)),
               "annotated domain")
        return result[2]

    def wrap(self, value, door):
        ensure(self.equal(self.infer(value), door.src), "annotated gate input")
        key = free(arr(door.src, door.dst))
        self.gates[key] = door
        return call(key, value)

    def copy(self, t, i, local):
        """Produce the labeled term and the expanded ordinary term together."""
        q = self.labels[i]
        op = t[0]
        if op == "app" and t[1] in self.tr.gates:
            j = next(self.iterator)
            ensure(i == self.cut.regions[j] and sf.free(t[2]).isdisjoint(local), "scope")
            v, erased = self.copy(t[2], j, {})
            door = Door(self.typ(ty(t[2]), self.labels[j]), self.typ(ty(t), q), j,
                        self.labels[j], q)
            ensure(same(self.erase(door.src), self.erase(door.dst)), "gate erasure")
            return self.wrap(v, door), erased
        if op == "v":
            if t[1] in local:
                return local[t[1]], local[t[1]]
            w = self.typ(ty(t), q)
            y, z = free(w), free(self.erase(w))
            self.copies[y] = (i, t)
            self.expanded[z] = y
            return y, z
        if op in ("gen", "lam"):
            x = self.fresh_type(q, True) if op == "gen" else ("v", next(sf.ids))
            v, e = self.copy(t[-1], i, {**local, t[1]: x})
            if op == "gen":
                return (op, x[1], v), (op, x[1], e)
            u = self.typ(t[2], q, local)
            return (op, x[1], u, v), (op, x[1], self.erase(u), e)
        v, e = self.copy(t[1], i, local)
        if op == "at":
            u = self.typ(t[2], q, local)
            return at(v, u), at(e, self.erase(u))
        arg, ordinary = self.copy(t[2], i, local)
        return call(v, arg), call(e, ordinary)

    def head(self, t):
        stack = []
        for _ in range(1000):
            head, args = spine(sf.head(t))
            if head not in self.gates:
                ensure(all(not tail for _, tail, _ in stack), "unexpected private continuation")
                return head, args
            g = self.gates[head]
            self.occurrences[g.origin] += 1
            op, src = args.pop(0)
            ensure(op == "app" and self.equal(self.infer(src), g.src), "input at demand")
            a0, b0 = g.src, g.dst
            # Stop at a variable on either side. One must be the exact opaque name.
            while a0[0] != "T" and b0[0] != "T":
                op, x = args.pop(0)
                ensure(a0[0] == b0[0], "same written prefix")
                if op == "at":
                    ensure(self.q[a0[1]] == g.source_word and self.q[b0[1]] == g.target_word,
                           "public binder labels")
                    tag = self.fresh_type(g.source_word)
                    self.received[tag] = g.origin
                    self.assign[tag] = x
                    a0, b0 = self.instantiate(a0, tag), self.instantiate(b0, x)
                    src = at(src, tag)
                else:
                    child = Door(b0[1], a0[1], g.origin, g.target_word, g.source_word)
                    src = call(src, self.wrap(x, child))
                    a0, b0 = a0[2], b0[2]
            ensure(self.equal(self.infer(src), a0), "source terminal")
            if a0 in self.assign and self.equal(self.assign[a0], b0):
                stack.append((a0, args, g.origin))
                t = src
            else:
                ensure(b0 in self.assign and self.equal(self.assign[b0], a0) and not args,
                       "matching assignment with all internal labels")
                if stack:
                    name, args, start = stack.pop()
                    ensure(name == b0, "matching the same labeled opaque atom")
                    self.counts["cancellations"] += 1
                    if name in self.old_tags and start != g.origin:
                        self.active.add(self.repeats[name])
                        self.counts["old returns"] += 1
                        self.counts["private tails"] += int(bool(args))
                t = put(src, args)
        raise TimeoutError("replay head limit")

    def compare(self, t, f, depth=0):
        ensure(depth < 14, "replay depth")
        s, expected = self.infer(t), []
        while s[0] != "T":
            if s[0] == "all":
                x = self.fresh_type(self.q[s[1]])
                expected.append(("at", x))
                t = at(t, x)
                s = self.instantiate(s, x)
            else:
                x = free(s[1])
                expected.append(("app", x))
                t = call(t, x)
                s = s[2]
        start = len(self.received)
        h, actual = self.head(t)
        ensure(h == f and len(expected) == len(actual), "lifted required head")
        choices = tuple(self.received.values())[start:]
        s, children, lists = self.infer(h), [], []
        for (op, y), (mode, x) in zip(actual, expected, strict=True):
            ensure(op == mode, "same eliminations")
            if op == "app":
                ensure(s[0] == "arr" and self.equal(self.infer(y), s[1]), "surviving argument")
                s = s[2]
                children.append((y, x))
                continue
            s = self.instantiate(s, y)
            chain = []
            while y in self.assign:
                chain.append(self.received[y])
                y = self.assign[y]
            ensure(y == x and len(chain) % 2 == 1, "future bare path")
            chain.reverse()
            lists.append(tuple(chain))
            oriented = chain[::-1] if depth % 2 else chain
            ensure(tuple(word([self.letters.color(j) for j in oriented])) == self.answer,
                   "second test ordered path")
            self.counts["later names"] += 1
            self.counts["three or more"] += int(len(chain) >= 3)
            self.counts["reused path"] += int(len(set(chain)) < len(chain))
            self.counts["initial supply"] += sum(self.cut.gates[j].depth == 0 for j in chain)
        self.after.append((choices, tuple(lists)))
        for arg, x in children:
            self.compare(arg, x, depth+1)

    def check(self):
        self.compare(self.root, self.f)
        ensure(self.before == self.after, "same transfer sites before and after labels")
        self.counts["passes"] += len(self.before)
        self.counts["two active copies"] += len(self.active) - len({k for k, _ in self.active})
        first = self is self.tr.probes[0]
        if self.tr.name == "two copies" and first:
            ensure(len({q for k, q in self.active}) == 2 and
                   len({k for k, q in self.active}) == 1, "same old choice, different words")
            ensure(self.after[1][1] == ((1, 2, 3, 4, 5, 6, 7, 5, 4),), "nine transfers")
            ensure(self.cut.route == [1] and
                   self.letters.color(1) != self.letters.color(2) ==
                   self.letters.color(3) == self.letters.color(6) == self.letters.color(7)
                   and len({self.letters.color(i) for i in (1, 2, 4, 5)}) == 4,
                   "four frontier letters")
        if self.tr.name == "nested copies" and first:
            keys = Counter(k for k, _ in self.active)
            ensure(sorted(keys.values()) == [2, 2], "two active labels at each choice")
            k, i = sorted(keys, key=lambda a0: list(self.tr.tags).index(a0))
            ensure(same(self.tr.tags[i][0], later.z(k)) and
                   self.letters.color(i) != self.letters.color(k), "hidden older choice")
            ensure(self.after[1][1] == ((1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11, 12, 15, 14,
                                        13, 9, 8),), "seventeen transfers")
        if self.tr.name == "repeat" and first:
            ensure(self.same_site == 2 and self.after[1][1] == ((1, 2, 2, 2, 2),),
                   "same written universal twice on one path")
        self.counts["same origin"] += sum(k > 1 for k in self.occurrences.values())


class Raw(Trace):
    def __init__(self, name, counts):
        super().__init__(name)
        self.branch = []
        self.probes = []
        self.total = counts

    def visit(self, branch, children):
        new, _, chains, _ = branch[-1]
        for r, probe in enumerate(self.branch):
            def site(tag):
                return self.locations[tag].lineage[r]
            for _, chain in chains:
                repeated = Counter((site(tag), self.tags[tag][1]) for tag in chain)
                probe.same_site += sum(n > 1 for n in repeated.values())
            probe.before.append((tuple(site(tag) for tag in self.tags if tag in new),
                                 tuple(tuple(site(tag) for tag in chain) for _, chain in chains)))
        for child in children:
            t = later.Future.enter(self, child)
            trial = Replay(self, child, self.total)
            self.branch.append(trial)
            self.probes.append(trial)
            self.compare(t, child.var, len(branch), branch)
            self.branch.pop()


def run(name, u, v, e, d, collapse=False):
    counts = Counter()
    ensure(same(ty(e), arr(u, v)) and same(ty(d), arr(v, u)), "program types")
    x = free(u)
    ensure(nf(call(d, call(e, x))) == x, "independent ordinary open equation")
    ensure(weight(u) <= weight(v), "word inequality")
    tr = Raw(name, counts)
    tr.collapse = collapse
    tr.compare(call(d, tr.seal(Gate(v, {}, 1), call(e, x))), x)
    for trial in tr.probes:
        trial.check()
    print(name, dict(counts))
    return counts


# Three open controls from b5e7f4d:notes/global-column-cuts.md L225–283.
def field(t):
    return all_t(lambda x: arr(x, t))


def copied():
    u = all_t(lambda x: arr(field(x), x))

    def method(x):
        return all_t(lambda t: arr(arr(t, t, x), t, x))

    v = all_t(lambda x: arr(method(x), field(x), x))

    def send(p, x, m, k):
        box = later.z(field(x))
        def apply(f, g):
            arg = gen(lambda y: lam(y, lambda w: at(g, x, lam(field(x),
                lambda h: at(h, y, w)))))
            return at(f, x, a.const(field(x), at(p, x, arg)))
        return at(m, box, two(box, box, apply),
                  gen(lambda r: lam(arr(field(x), r), lambda h: call(h, k))))

    e = lam(u, lambda p: gen(lambda x: two(method(x), field(x),
            lambda m, k: send(p, x, m, k))))
    duplicate = lambda x: gen(lambda t: two(arr(t, t, x), t, lambda h, z: call(h, z, z)))
    d = lam(v, lambda h: gen(lambda x: lam(field(x), lambda k: at(h, x, duplicate(x), k))))
    return run("copied", u, v, e, d)


def initial():
    z = later.z(sf.O)
    u = later.z(z)

    def method(x):
        return all_t(lambda c: arr(arr(c, x), arr(x, c), u, c))

    def use(x, body):
        return gen(lambda c: two(arr(c, x), arr(x, c),
            lambda s, t: lam(u, lambda q: body(c, t, q))))

    v = all_t(lambda x: arr(method(x), I, x))
    e = lam(u, lambda p: gen(lambda x: two(method(x), I, lambda k, i:
            at(k, x, identity(x), identity(x), p))))

    def change(h, q):
        dummy = at(h, I, use(I, lambda c, t, p: call(t, unit)), unit)

        def child(s):
            return gen(lambda y: lam(arr(sf.O, y), lambda k: at(h, y,
                use(y, lambda c, t, p: at(s, c, lam(sf.O,
                    lambda o: call(t, call(k, o))))), dummy)))

        return gen(lambda x: lam(arr(z, x), lambda k:
                   at(q, x, lam(z, lambda s: call(k, child(s))))))

    d = lam(v, lambda h: at(h, u, use(u, lambda c, t, q: call(t, change(h, q))), unit))
    return run("initial", u, v, e, d)


def tails():
    u = all_t(lambda x: arr(field(x), x))
    method = all_t(lambda t: arr(I, t, t))

    def second(x):
        return all_t(lambda t: arr(field(x), t, x))

    v = all_t(lambda x: arr(method, field(x), second(x), x))

    def send(p, x, m, k, g):
        arg = gen(lambda y: lam(y, lambda w: at(g, y, at(m, field(x), unit, k), w)))
        box = gen(lambda r: a.const(r, at(p, x, arg)))
        return at(at(m, field(x), unit, box), x, at(a.bottom, x))

    e = lam(u, lambda p: gen(lambda x: two(method, field(x), lambda m, k:
        lam(second(x), lambda g: send(p, x, m, k, g)))))
    delta = gen(lambda t: two(I, t, lambda k, z: at(at(k, I, k), t, at(k, t, z))))
    d = lam(v, lambda h: gen(lambda x: lam(field(x), lambda k: at(h, x, delta, k,
        gen(lambda r: two(field(x), r, lambda w, y: at(w, r, y)))))))
    return run("tails", u, v, e, d)


def two_copies(collapse=False, closed=False, nested=False):
    # Both a,b pairs use the same old P. The second pair is inside two
    # different closed argument gates at the first required head.
    u = later.z(I)
    ii = arr(I, I)
    def method(x):
        return arr(ii, arr(ii, x), x)
    def relay(x):
        return all_t(lambda b: arr(arr(I, b), arr(b, I), arr(arr(I, b), arr(b, I), x), x))

    def inputs(x):
        tail = arr(method(x), arr(I, x), x)
        return arr(relay(x), tail) if nested else tail

    v = all_t(lambda p: arr(arr(I, p), arr(p, I), all_t(inputs)))

    def send(q, f, g, x, m, k):
        direct = lam(I, lambda w: call(g, call(f, w)))
        body = lam(ii, lambda h: at(q, x, lam(I, lambda z:
            call(k, call(g, call(f, call(h, z)))))))
        return call(m, direct, body)

    def wrap(q, p, f, g, x):
        def body(r):
            def enter(m, k):
                if not nested:
                    return send(q, f, g, x, m, k)
                b = later.z(p)
                put0 = lam(I, lambda w: gen(lambda y: lam(arr(p, y), lambda h:
                    call(h, call(f, w)))))
                take0 = lam(b, lambda h: call(g, at(h, p, identity(p))))
                return at(r, b, put0, take0, two(arr(I, b), arr(b, I),
                    lambda u0, v0: send(q, u0, v0, x, m, k)))
            return two(method(x), arr(I, x), enter)
        return lam(relay(x), body) if nested else body(None)

    e = lam(u, lambda q: gen(lambda p: two(arr(I, p), arr(p, I), lambda f, g:
        gen(lambda x: wrap(q, p, f, g, x)))))

    def read(h, x, k):
        domain, argument = (I, unit) if closed else (arr(x, x), identity(x))
        p = all_t(lambda y: arr(domain, y, y))
        f = lam(I, lambda w: gen(lambda y: a.const(domain, at(w, y))))
        g = lam(p, lambda w: gen(lambda y: at(w, y, argument)))
        m = two(ii, arr(ii, x), lambda r, l: call(l, r))
        term = at(at(h, p, f, g), x)
        if nested:
            term = call(term, gen(lambda b: two(arr(I, b), arr(b, I),
                lambda push, pull: lam(arr(arr(I, b), arr(b, I), x),
                    lambda r: call(r, push, pull)))))
        return call(term, m, k)

    d = lam(v, lambda h: gen(lambda x: lam(arr(I, x), lambda k: read(h, x, k))))
    return run("nested copies" if nested else "two copies", u, v, e, d, collapse)


def repeat():
    u = later.z(I)
    m = all_t(lambda z: arr(I, z, z))
    v = arr(m, u)
    use = gen(lambda z: lam(I, lambda h: at(h, z)))

    def twice(k, h, z):
        # Keep h as a single occurrence until the residual is demanded.
        body = lam(m, lambda n: gen(lambda y: at(n, y, gen(lambda w: at(n, w, z)))))
        return call(k, call(body, h))

    e = lam(u, lambda p: lam(m, lambda h: gen(lambda x: lam(arr(I, x),
        lambda k: at(p, x, lam(I, lambda z: twice(k, h, z)))))))
    d = lam(v, lambda h: call(h, use))
    return run("repeat", u, v, e, d)


def fixed():
    total = Counter()
    e, c, _, _, d, obs = levels.folded()
    for n in range(4):
        total += run("fixed " + str(n), levels.layer(n), levels.target, e, d)
        if n == 3:
            break
        e = lam(a.G(levels.layer(n)), lambda q: call(c,
            a.mapped(levels.layer(n), levels.target, e, q)))
        d = lam(levels.target, lambda t:
                a.mapped(levels.target, levels.layer(n), d, call(obs, t)))
    ensure(total["old returns"] >= 24, "repeated older returns")
    return total


def star(t):
    if t[0] == "T":
        return t
    if t[0] == "arr":
        return arr(star(t[1]), star(t[2]))
    return ("all", t[1], arr(later.z(("T", t[1])), star(t[2])))


def translate(t, env=None):
    env = {} if env is None else env
    op = t[0]
    if op == "v":
        return t
    if op == "app":
        return call(translate(t[1], env), translate(t[2], env))
    if op == "lam":
        return ("lam", t[1], star(t[2]), translate(t[3], env))
    if op == "gen":
        x = ("T", t[1])
        return ("gen", t[1], lam(later.z(x), lambda v:
                translate(t[2], {**env, x: v})))
    x = star(t[2])
    arg = env[x] if x[0] == "T" else at(a.bottom, later.z(x))
    return at(translate(t[1], env), x, arg)


def companion():
    # Test the short reduction at different carriers, with no assumed equation.
    t = power.U
    u, v = star(t), star(a.G(t))
    source = later.z(u)
    c = gen(lambda x: lam(arr(x, t), lambda j: a.pack(t, x, j)))
    d = identity(a.G(t))
    enc = lam(source, lambda w: at(translate(c), u, w, identity(u)))
    def action(x, w, j):
        return gen(lambda y: lam(arr(u, y), lambda k:
            at(w, y, lam(x, lambda z: call(k, call(j, z))))))
    h = gen(lambda x: two(later.z(x), arr(x, u), lambda w, j: action(x, w, j)))
    dec = lam(v, lambda q: at(call(translate(d), q), source, at(a.bottom, later.z(source)), h))
    x, y = atom(), atom()
    w, b, j = free(later.z(x)), free(later.z(y)), free(arr(x, u))
    s = free(all_t(lambda z: arr(later.z(z), arr(z, u), y)))
    a.check("translated open control", y, at(call(translate(d), at(translate(c), x, w, j)),
                                             y, b, s), at(s, x, w, j))
    # Translating c[T] id after specializing the type gives a default.
    pre = translate(at(c, t, identity(t)))
    z = free(source)
    a.check("early specialization", source, call(dec, pre), at(a.bottom, source))
    a.check("cannot recover", source, call(dec, pre), z, False)
    return run("companion", source, v, enc, dec)


def controls():
    import joint as j

    total = run("identity", a.S, a.S, identity(a.S), identity(a.S)) + companion()
    for mode in ("bare", "compound"):
        total += run(mode, a.S, a.W, a.encode, lam(a.W, lambda v: a.from_w(v, mode)))
    total += run("reader", power.U, power.U, power.e0, power.d0)
    total += run("translated", power.star(power.U), power.star(power.U),
                 power.translate(power.e0), power.translate(power.d0))
    v = j.shell(I)
    e = lam(v, lambda t: j.put(v, t))
    d = lam(j.shell(v), lambda t: at(t, v, two(j.method(v), v,
        lambda q, z: call(j.act(I, j.use(z, q)), z))))
    total += run("joint", v, j.shell(v), e, d)
    return total


def challenge():
    shared, spare, private = copied(), initial(), tails()
    ensure(shared["private tails"] and spare["initial supply"] == 4 and
           private["three or more"] == 1, "adversarial controls reached")
    total = shared + spare + private + repeat() + two_copies(nested=True)
    for closed, expected in [(False, "gate erasure"),
                             (True, "matching assignment with all internal labels")]:
        positive = two_copies(closed=closed)
        ensure(positive["two active copies"] == 2, "active copies at both cuts")
        total += positive
        # Negative control. Omit the receiving word in (67) for polymorphic
        # old assignments. Ordinary erasure misses the bug for closed P.
        try:
            two_copies(True, closed)
        except ValueError as exc:
            ensure(str(exc) == expected, "unexpected failure")
            print("rejected", expected)
        else:
            raise AssertionError("accepted broken labeled assignment")
    return total


if __name__ == "__main__":
    totals = {"fixed": fixed, "controls": controls, "challenge": challenge}[sys.argv[1]]()
    print("total", dict(totals))
    print(sf.steps, "cached contractions")
