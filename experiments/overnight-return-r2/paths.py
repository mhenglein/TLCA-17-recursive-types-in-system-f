"""Trace surviving arguments of concrete open splits. Run with python3.12 -B."""
from collections import defaultdict, deque
from dataclasses import dataclass

import activations as a
import power as p
from activations import (sf, ensure, call, at, arr, lam, gen, all_t, two, identity,
                         infer, alpha, nf, atom, free)


def ty(t):
    return infer(t, a.types, a.terms)


def same(s, t):
    return alpha(s) == alpha(t)


def spine(t):
    args = []
    while t[0] in ("app", "at"):
        args.append((t[0], t[2]))
        t = t[1]
    return t, args[::-1]


def put(t, args):
    for op, x in args:
        t = (op, t, x)
    return t


def word(xs):
    out = []
    for x in xs:
        if out and out[-1] == x:
            out.pop()
        else:
            out.append(x)
    return out


class Links:
    def __init__(self):
        self.adj = defaultdict(list)
        self.names = {}

    def join(self, x, y, edge):
        self.adj[x].append((y, edge))
        self.adj[y].append((x, edge))

    def color(self, x):
        if x not in self.names:
            self.names[x] = value = atom()
            todo = [x]
            while todo:
                for y, _ in self.adj[todo.pop()]:
                    if y not in self.names:
                        self.names[y] = value
                        todo.append(y)
        return self.names[x]

    def path(self, x, y):
        todo = deque([(x, [])])
        seen = {x}
        while todo:
            q, path = todo.popleft()
            if q == y:
                return path
            for t, edge in self.adj[q]:
                if t not in seen:
                    seen.add(t)
                    todo.append((t, path + [edge]))
        raise ValueError("no path")


@dataclass
class Gate:
    ty: tuple
    env: dict
    side: int
    lineage: tuple = ()
    depth: int = 0
    born: int = -1

    def view(self, side):
        result = self.ty
        for k, (who, plain, tag) in self.env.items():
            result = sf.sub(result, k, plain if who == side else tag)
        return result


class Trace:
    """Every opened public universal creates a fresh opaque type atom."""
    def __init__(self, name):
        self.name = name
        self.gates = {}
        self.tags = {}
        self.locations = {}
        self.matches = []
        self.markers = {}
        self.fresh = set()
        self.counts = defaultdict(int)
        self.routes = []
        self.carries = []
        self.histories = []
        self.tests = []
        self.reduced = {}

    def raw(self, t):
        return t

    def slot(self, key, arg):
        return arg

    def seal(self, g, t):
        src = g.view(1 - g.side)
        ensure(same(ty(self.raw(t)), src), "gate input")
        k = free(arr(src, g.view(g.side)))
        self.gates[k] = g
        return call(k, t)

    def matched(self, src, old_marks):
        return src

    def head(self, t):
        pending = []
        for _ in range(1000):
            h, args = spine(sf.head(t))
            self.counts["heads"] += 1
            if h in self.markers:
                t = self.through(h, args, pending)
                continue
            if h not in self.gates:
                ensure(not any(xs for _, xs, _, _ in pending), "pending private application")
                return h, args
            g = self.gates[h]
            ensure(args and args[0][0] == "app", "whole gate")
            src = args[0][1]
            args = args[1:]
            w, env, side = g.ty, g.env, g.side
            while w[0] != "T":
                op, x = args.pop(0)
                if w[0] == "all":
                    ensure(op == "at", "type input")
                    tag = atom()
                    x = self.slot(tag, x)
                    self.tags[tag] = (x, w[1])
                    self.locations[tag] = g
                    env = {**env, w[1]: (side, x, tag)}
                    src = at(src, tag)
                else:
                    ensure(op == "app", "term input")
                    subgate = Gate(w[1], env, 1-side, g.lineage, g.depth+1, len(g.lineage))
                    src = call(src, self.seal(subgate, x))
                w = w[2]
            who, plain, tag = env[w[1]]
            if who == side:
                ensure(same(ty(self.raw(src)), tag), "opaque result")
                pending.append((tag, args, g, set()))
            else:
                ensure(not args and same(ty(self.raw(src)), plain), "opaque argument")
                if pending:
                    old, args, before, old_marks = pending.pop()
                    ensure(old == tag, "match activation, including copies")
                    self.matches.append((tag, before, g))
                    src = self.matched(src, old_marks)
                    self.counts["cancellations"] += 1
            t = put(src, args) if who != side else src
            # A private suffix is resumed only on an actual matched pair.
        raise TimeoutError("head limit")

    def types(self, t, visit, token=None, path=()):
        """visit(base, token) for each exterior leaf. Private binders stay bound."""
        if t in self.tags:
            return self.types(self.tags[t][0], visit, t if token is None else token, path)
        if t[0] == "T":
            return visit(t, (token or t, path)) if t in self.fresh else t
        if t[0] == "all":
            return ("all", t[1], self.types(t[2], visit, token, path+(2,) if token else ()))
        return arr(*(self.types(t[i], visit, token, path+(i,) if token else ()) for i in (1, 2)))

    def leaves(self, t):
        result = []
        self.types(t, lambda a, q: result.append((a, q)) or a)
        return result

    def plain(self, t):
        return self.types(t, lambda a, q: a)

    def edge(self, x, y):
        for t, u in ((x, y), (y, x)):
            key, pos = t
            if key not in self.tags:
                continue
            root = self.tags[key][0]
            choices = self.leaves(root)
            ix = [q for _, q in self.leaves(key)].index((key, pos))
            if choices[ix][1] == u:
                return key
        raise ValueError("not a parent and child")

    def ordered(self, branch):
        for start in range(len(branch)):
            suffix = branch[start:]
            active = set().union(*(part[0] for part in suffix))
            names = {x: list(chain)[::direction] for _, direction, chains, _ in suffix
                     for x, chain in chains}
            sets = Links()
            for _, _, _, tests in suffix:
                for _, gates in tests:
                    for inp in gates:
                        slots = [item[2] for i, item in inp.env.items()
                                 if i in sf.free(inp.ty) and item[2] in active]
                        for slot in slots[1:]:
                            sets.join(slots[0], slot, None)
            colors = {a: word([sets.color(i) for i in chain]) for a, chain in names.items()}
            for _, _, _, tests in suffix:
                for params, _ in tests:
                    used = params & names.keys()
                    if len(used) < 2:
                        continue
                    values = {tuple(colors[v]) for v in used}
                    ensure(len(values) == 1 and len(next(iter(values))) % 2, "ordered words")
                    self.counts["joint tests"] += 1
                    for v in used:
                        self.reduced[v] = (len(colors[v]), [sets.color(i) for i in names[v]])

    def compare(self, t, var, depth=0, branch=()):
        ensure(depth < 14, "depth limit")
        original = ty(t)
        ensure(same(self.plain(original), self.plain(ty(var))), "pass")
        s, expected = original, []
        while s[0] != "T":
            if s[0] == "all":
                x = atom()
                self.fresh.add(x)
                t = at(t, x)
                expected.append(("at", x))
                s = sf.sub(s[2], s[1], x)
            else:
                x = free(s[1])
                t = call(t, x)
                expected.append(("app", x))
                s = s[2]
        previous = set(self.tags)
        history_length = len(self.histories)
        test_length = len(self.tests)
        head, got = self.head(t)
        ensure(head == var and len(got) == len(expected), "external head")
        self.counts["passes"] += 1
        children = []
        for (op, arg), (mode, x) in zip(got, expected):
            ensure(op == mode, "slot kind")
            if op == "at":
                arg = self.slot(x, arg)
                ensure(x == self.plain(arg), "exact type argument")
                chain = []
                while arg in self.tags:
                    chain.append(arg)
                    arg = self.tags[arg][0]
                ensure(arg == x and len(chain) % 2, "odd chain on a fresh atom")
                self.histories.append((x, tuple(reversed(chain))))
            else:
                child = Residual(self, self.raw(arg), x)
                child.check()
                children.append(child)
        suffix = (set(self.tags) - previous, (-1)**depth,
                  self.histories[history_length:], self.tests[test_length:])
        branch = branch + (suffix,)
        self.ordered(branch)
        self.visit(branch, children)

    def visit(self, branch, children):
        for child in children:
            self.compare(child.t, child.var, len(branch), branch)


class Residual:
    """Color *occurrences* of cuts in this one residual argument."""
    def __init__(self, trace, t, var):
        self.trace = trace
        self.t = t
        self.var = var
        self.regions = {0: None}
        self.graph = Links()
        self.gates = {}
        self.sites = []
        self.find(t, 0)
        self.copies = {}
        self.cuts = {}

    def find(self, t, r):
        if t[0] == "app" and t[1] in self.trace.gates:
            g = self.trace.gates[t[1]]
            child = len(self.regions)
            self.regions[child] = r
            self.gates[child] = g
            self.sites.append(child)
            top, bot = g.view(g.side), g.view(1-g.side)
            outer, inner = self.trace.leaves(top), self.trace.leaves(bot)
            ensure(same(self.trace.plain(top), self.trace.plain(bot)), "matching domain")
            for (a0, q), (b0, p0) in zip(outer, inner, strict=True):
                ensure(a0 == b0, "same exterior leaf")
                name = self.trace.edge(q, p0)
                self.graph.join((r, q), (child, p0), (child, name))
            self.find(t[2], child)
        elif t[0] == "app":
            self.find(t[1], r)
            self.find(t[2], r)
        elif t[0] in ("lam", "gen"):
            self.find(t[-1], r)
        elif t[0] == "at":
            self.find(t[1], r)

    def color(self, t, r):
        return self.trace.types(t, lambda a, q: self.graph.color((r, q)))

    def copy(self, t, r, bound=frozenset()):
        k = t[0]
        if k == "app" and t[1] in self.trace.markers:
            return self.copy(t[2], r, bound)
        if k == "app" and t[1] in self.trace.gates:
            child = next(self.iterator)
            ensure(self.regions[child] == r and not (bound & sf.free(t[2])), "closed gate")
            value = self.copy(t[2], child)
            w = self.color(ty(t), r)
            ensure(same(w, ty(value)), "independent retyping through gate")
            mark = identity(w)
            self.cuts[child] = (mark, value, w)
            return call(mark, value)
        if k == "v":
            if t[1] in bound:
                return t
            ensure(t not in self.trace.gates, "partial gate")
            y = free(self.color(ty(t), r))
            self.copies[y] = (r, t)
            return y
        if k in ("lam", "gen"):
            return (k, t[1], *(self.color(c, r) for c in t[2:-1]),
                    self.copy(t[-1], r, bound | {t[1]}))
        f = self.copy(t[1], r, bound)
        return at(f, self.color(t[2], r)) if k == "at" else call(f, self.copy(t[2], r, bound))

    def test_cut(self, w, source, region):
        mark, value, gate_ty = self.cuts[region]

        def replace(t, z):
            if t[0] == "app" and t[1] == mark:
                return z
            if t[0] == "app":
                return call(replace(t[1], z), replace(t[2], z))
            if t[0] == "at":
                return at(replace(t[1], z), t[2])
            if t[0] in ("lam", "gen"):
                return (*t[:-1], replace(t[-1], z))
            return t

        target_ty = ty(source)
        include = lam(target_ty, lambda x: sf.sub(value, source[1], x))
        project = lam(gate_ty, lambda z: replace(w, z))
        ensure(not (sf.free(project) & {source[1]}), "cut separates source")
        ensure(same(ty(include), arr(target_ty, gate_ty)), "include")
        ensure(same(ty(project), arr(gate_ty, target_ty)), "project")
        y = free(target_ty)
        both = call(project, call(include, y))
        ensure(same(ty(both), target_ty) and nf(both) == y, "cut retraction")
        self.trace.counts["retractions"] += 1

    def check(self):
        self.iterator = iter(self.sites)
        t = self.copy(self.t, 0)
        ensure(same(ty(t), self.color(ty(self.t), 0)), "root retyping")
        source = nf(t)
        r, f = self.copies[source]
        ensure(f == self.var and same(ty(source), ty(t)), "correct source")
        self.trace.counts["arguments"] += 1
        route, cur = [], r
        while cur:
            route.append(cur)
            self.test_cut(t, source, cur)
            cur = self.regions[cur]
        route.reverse()
        ensure(len(route) % 2, "different sides")
        self.route = route
        self.trace.routes.append(tuple(route))
        self.trace.carries.append((self.trace.plain(ty(f)), [self.gates[x] for x in route]))
        self.trace.tests.append(({v for v, _ in self.trace.leaves(ty(f))},
                                 tuple(self.gates.values())))
        a0, b0 = self.trace.leaves(ty(self.t)), self.trace.leaves(ty(f))
        for (a1, x), (b1, y) in zip(a0, b0, strict=True):
            ensure(a1 == b1, "external names")
            walk = self.graph.path((0, x), (r, y))
            ensure(word([gate for gate, _ in walk]) == route, "term path")
            cur = []
            for q in (x, y):
                t0, _ = q
                while t0 in self.trace.tags:
                    cur.append(t0)
                    t0 = self.trace.tags[t0][0]
            ensure(x == (a1, ()) or y == (a1, ()), "one bare endpoint")
            if x == (a1, ()):
                cur.reverse()
            ensure(word([tag for _, tag in walk]) == cur, "transfer path")
            self.trace.counts["paths"] += 1
            self.trace.counts["excess"] += len(walk) - len(route)


def three():
    # Varying arguments travel three times, in opposite orders on child passes.
    # The reference split is in c3395cc:notes/global-pass-parents.md.
    def domain(t):
        return all_t(lambda y: arr(arr(y, t), y, t))
    s = all_t(lambda t: arr(domain(t), t))
    r = all_t(lambda t: arr(s, domain(t), t))
    w = all_t(lambda t: arr(r, domain(t), t))
    e = lam(s, lambda z: gen(lambda t: two(r, domain(t),
        lambda f, k: at(f, t, z, k))))
    h = gen(lambda t: two(s, domain(t), lambda z, l: at(z, t, l)))
    d = lam(w, lambda t: gen(lambda x: lam(domain(x), lambda k: at(t, x, h, k))))
    tr = run("three", s, w, e, d)
    ensure(all(len(route) == 3 for route in tr.routes), "triple term transfer")
    ensure(all(len(word0) == 3 for _, word0 in tr.histories), "triple type transfer")


def run(name, u, w, e, d):
    trace = Trace(name)
    x = free(u)
    ensure(same(ty(e), arr(u, w)) and same(ty(d), arr(w, u)), "typed split")
    ensure(nf(call(d, call(e, x))) == x, "ordinary open split")
    trace.compare(call(d, trace.seal(Gate(w, {}, 1), call(e, x))), x)
    print(name, dict(trace.counts))
    return trace


if __name__ == "__main__":
    for mode in ("bare", "compound"):
        tr = run(mode, a.S, a.W, a.encode, lam(a.W, lambda w: a.from_w(w, mode)))
        ensure(tr.counts["excess"] > 0, "essential off-path argument")
    run("reader", p.U, p.U, p.e0, p.d0)
    run("translated reader", p.star(p.U), p.star(p.U), p.translate(p.e0), p.translate(p.d0))
    run("identity", a.S, a.S, identity(a.S), identity(a.S))
    three()
    print(sf.steps, "cached contractions")
