"""Audit (67) at midpoints and (68) on actual births. One mode per process.

Use the open terms of frontier_words, not its head evaluator. Split gates
one application at a time. A checkpoint retains even the terminal operations.
Limits give UNKNOWN. No inference of a general theorem from the counts.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace
from functools import cache
import sys
from unittest.mock import patch

import activations as a
import frontier_words as fw
import later
import levels
from activations import (I, all_t, arr, at, atom, call, ensure, free, gen, identity,
                         lam, nf, sf)
from paths import Gate, Links, Residual, Trace, put, same, spine, ty
from weights import word


def named(t, env=None):
    """Give every written binder its own name, including duplicated subtrees."""
    env = {} if env is None else env
    if t[0] == "all":
        x = next(sf.ids)
        return ("all", x, named(t[2], {**env, t[1]: x}))
    if t[0] == "arr":
        return arr(named(t[1], env), named(t[2], env))
    return ("T", env.get(t[1], t[1]))


class Groups:
    def __init__(self, ty0):
        self.owner = {}
        self.binders = {}
        self.place = {}
        self.belongs = {}
        self.inside = defaultdict(set)
        self.arrow = defaultdict(set)
        self.nodes = {}
        self.visit(ty0, (), set(), set())

    def visit(self, t, path, env, parents):
        self.nodes[path] = t
        children, names = [], []
        while t[0] != "T":
            if t[0] == "all":
                names.append(t[1])
            else:
                children.append((t[1], sf.free(t[1])))
            t = t[2]
        self.binders[path] = tuple(names)
        parts = [{x} for x in names]
        for _, domain in children:
            touched = [p for p in parts if p & domain]
            if touched:
                parts = [p for p in parts if not p & domain] + [set.union(*touched)]
        for p in parts:
            group = min(p)
            for x in p:
                self.owner[x] = group
            self.place[group] = path
            for parent in parents:
                self.inside[parent].add(group)
        local = set(names)
        for j, (child, domain) in enumerate(children):
            own = {self.owner[x] for x in domain & local}
            for x in domain & env:
                self.arrow[self.owner[x]].update(own)
            for g in own:
                self.belongs[path+(j,)] = g
            self.visit(child, path+(j,), env | local, parents | own)

    def below(self, group, path):
        at_group = self.place[group]
        return (len(path) > len(at_group) and path[:len(at_group)] == at_group
                and self.belongs.get(path[:len(at_group)+1]) == group)

    def score(self):
        @cache
        def ending(g):
            prev = [ending(h) for h in self.place if g in self.inside.get(h, ())]
            return (self.height(g),) + max(prev, default=())
        return max((ending(g) for g in self.place), default=())

    @cache
    def reaches(self, g, h):
        return g == h or any(self.reaches(j, h) for j in self.arrow[g])

    @cache
    def height(self, g):
        return 1 + max((self.height(h) for h in self.arrow[g]), default=0)


@dataclass
class Supply(Gate):
    path: tuple = ()
    started: bool = False


def slots(g):
    names = sf.free(g.ty)
    ensure((names - g.env.keys()) <= a.types, "unallocated public slot")
    return tuple(g.env[k][2] for k in sorted(names) if k in g.env)


@dataclass
class Opening:
    gate: Supply
    index: int
    births: list = field(default_factory=list)
    choices: list = field(default_factory=list)


@dataclass
class Pass:
    path: tuple
    opens: list = field(default_factory=list)
    before: tuple = ()
    parameters: dict = field(default_factory=dict)
    chains: dict = field(default_factory=dict)
    frontiers: list = field(default_factory=list)
    states: list = field(default_factory=list)
    events: list = field(default_factory=list)
    answer: tuple = ()
    terms: tuple = ()


def contract(h, args):
    op, x = args.pop(0)
    ensure((h[0], op) in (("lam", "app"), ("gen", "at")), "ordinary beta")
    return put(sf.sub(h[-1], h[1], x), args)


def under(h, args, step, v, goal):
    """Focus under a waiting conversion, keeping the entire application stack."""
    change, answer = step(v, goal)
    if change is None:
        ensure(not args, "private suffix left on a neutral")
        return None, answer
    return put(call(h, change), args), answer


class Audit(Trace):
    def __init__(self, name, u, v, midpoints):
        super().__init__(name)
        self.source = Groups(u)
        self.target = Groups(v)
        self.rigid = sf.free(u) | sf.free(v)
        self.branch = []
        self.path = ()
        self.done = {}
        self.midpoints = midpoints
        self.collapse = False
        self.when = {}
        self.stats = Counter()

    def step(self, t, goal):
        h, args = spine(t)
        if h[0] != "v":
            return contract(h, args), h[0]
        if h not in self.gates:
            return None, (h, args)
        g = self.gates[h]
        op, v = args.pop(0)
        ensure(op == "app", "whole gate")
        literal = g.ty
        if literal[0] == "T":
            if literal[1] not in g.env:
                ensure(literal[1] in self.rigid and not args and goal is None,
                       "rigid free parameter only at bare result")
                self.stats["rigid"] += 1
                return under(h, args, self.step, v, None)
            who, original, tag = g.env[literal[1]]
            if who != g.side:
                ensure(not args and goal is None and self.plain(original)[0] == "T",
                       "opaque introduction at final bare answer only")
                return under(h, args, self.step, v, None)
            src, rest = spine(v)
            if src in self.gates:
                f = self.gates[src]
                if f.ty[0] == "T":
                    sender, _, key = f.env[f.ty[1]]
                    if sender != f.side:
                        ensure(tag == key and len(rest) == 1, "matched old key")
                        return put(rest[0][1], args), "cancel"
            return under(h, args, self.step, v, tag)
        if not g.started:
            ensure(same(literal, self.target.nodes[g.path]), "written site")
            self.visit_now.opens.append(Opening(g, len(self.visit_now.opens)))
        active = self.visit_now.opens[-1]
        ensure(active.gate.path == g.path, "one contiguous opening")
        op, value = args.pop(0)
        env = g.env
        if literal[0] == "all":
            ensure(op == "at", "public universal")
            tag = atom()
            self.tags[tag] = (value, literal[1])
            self.when[tag] = (len(self.branch), (self.path, active.index))
            self.locations[tag] = active.gate
            active.choices.append(tag)
            env = {**env, literal[1]: (g.side, value, tag)}
            src = at(v, tag)
        else:
            ensure(op == "app", "public arrow")
            child = Supply(literal[1], env, 1-g.side, g.lineage,
                           g.depth+1, len(self.branch), g.path+(len(active.births),))
            active.births.append(child)
            src = call(v, self.seal(child, value))
        suffix = replace(g, ty=literal[2], env=env, started=True)
        return put(self.seal(suffix, src), args), ("all", tag) if op == "at" else "arr"

    def head(self, t):
        path = self.path
        self.visit_now = Pass(path)
        checkpoints, events = [], []
        for _ in range(1000):
            step, info = self.step(t, None)
            if step is None:
                break
            if self.midpoints:
                checkpoints.append(t)
            events.append(info)
            t = step
        else:
            raise TimeoutError("ordinary head bound")
        self.stats["transitions"] += len(events)
        if self.midpoints:
            self.visit_now.states = checkpoints + [t]
            self.visit_now.events = events
            self.visit_now.answer = info
        return info

    def compare(self, t, var, sides=None):
        # Check *literal*, unexpanded endpoints through the previous chain
        # pairs. Each pass swaps sides for every parameter on descent.
        if len(self.path) >= 20:
            raise TimeoutError("exterior depth")
        sides = {} if sides is None else sides
        written = self.source.nodes[self.path]
        for side, actual in enumerate((ty(t), ty(var))):
            expected = written
            for x in sf.free(written) - self.rigid:
                expected = sf.sub(expected, x, sides[x][side])
            ensure(same(actual, expected), "unexpanded exterior endpoint")
        self.stats["endpoints"] += 2
        before, supply = t, ty(t)
        expected = []
        while supply[0] != "T":
            if supply[0] == "all":
                x = atom()
                self.fresh.add(x)
                expected.append(("at", x))
                t = at(t, x)
                supply = sf.sub(supply[2], supply[1], x)
            else:
                w = free(supply[1])
                expected.append(("app", w))
                t = call(t, w)
                supply = supply[2]
        head, args = self.head(t)
        ensure(var == head, "required neutral")
        cur, children = self.visit_now, []
        if self.midpoints:
            cur.before = before
            cur.parameters = {k: sides[k] for k in sf.free(written) - self.rigid}
        born = {i for opening in cur.opens for i in opening.choices}
        names = iter(self.source.binders[cur.path])
        below = {x: (b0, a0) for x, (a0, b0) in sides.items()}
        for (op, arg), (kind, sent) in zip(args, expected, strict=True):
            ensure(op == kind, "exact remaining spine")
            if op == "at":
                key = next(names)
                chain, last = [], arg
                while last in self.tags:
                    ensure(last in born, "old transfer of a new exterior variable")
                    chain.append(last)
                    last = self.tags[last][0]
                ensure(last == sent and len(chain) % 2, "odd list on bare names")
                cur.chains[key] = (sent, tuple(reversed(chain)))
                below[key] = (arg, sent)
            else:
                child = Residual(self, arg, sent)
                ensure(not any(g.started for g in child.gates.values()), "active gate in input")
                children.append(child)
        cur.frontiers = [c.gates for c in children]
        cur.terms = tuple(c.var for c in children)
        self.done[cur.path] = cur
        for j, child in enumerate(children):
            self.path = cur.path+(j,)
            child_body = later.Future.enter(self, child)
            self.branch.append(cur)
            self.compare(child_body, child.var, below)
            self.branch.pop()
        self.path = cur.path


class Lift(fw.Replay):
    """Restart (67) at *any* actual step, retaining the full nested stack."""
    def __init__(self, tr, t, lose_terminal=False):
        self.tr, self.cut, self.counts = tr, Residual(tr, t, None), tr.stats
        self.assign, self.q, self.bound, self.gates = {}, {}, {}, {}
        self.old, self.copies, self.expanded = {}, {}, {}
        self.letters = Links()
        self.labels = {0: ()}
        for i, g in self.cut.gates.items():
            for k in slots(g):
                self.letters.join(i, k, None)
        for i, g in self.cut.gates.items():
            before = self.labels[self.cut.regions[i]]
            if lose_terminal and g.ty[0] == "T" and g.started:
                self.labels[i] = before
            else:
                self.labels[i] = fw.across(before, self.letters.color(i))
        self.iterator = iter(self.cut.sites)
        self.root, self.erased = self.copy(t, 0, {})
        self.anchor = None
        self.forget = {v: k for (k, _), v in self.old.items()}
        self.regions = {x: self.labels[r] for x, (r, _) in self.copies.items()}
        self.received = {}
        self.routes = {}
        self.old_keys = set(self.assign)
        if any(g.ty[0] == "T" and g.started for g in self.cut.gates.values()):
            self.counts["terminal cuts"] += 1
        if any(g.ty[0] != "T" and g.started for g in self.cut.gates.values()):
            self.counts["part spine"] += 1

    def erase(self, t):
        # Only for the auxiliary expanded, ordinary term. Retain different
        # labels for a rigid parameter in the actual decorated calculation.
        if self.tr.rigid and t[0] == "T":
            for (key, _), atom0 in self.old.items():
                if t == atom0 and key[1] in self.tr.rigid:
                    return key
        return super().erase(t)

    def step(self, t, goal):
        h, args = spine(t)
        if h[0] != "v":
            return contract(h, args), h[0]
        if h not in self.gates:
            return None, (h, args)
        op, v = args.pop(0)
        ensure(op == "app", "unapplied conversion")
        g = self.gates[h]
        a0, b0 = g.src, g.dst
        if a0[0] == "T" or b0[0] == "T":
            if a0 not in self.assign and b0 not in self.assign:
                ensure(not args and goal is None and self.forget[a0] == self.forget[b0]
                       and self.forget[a0][1] in self.tr.rigid, "rigid edge")
                self.counts["rigid replay"] += 1
                return under(h, args, self.step, v, None)
            if b0 in self.assign and self.equal(self.assign[b0], a0):
                ensure(not args and goal is None, "unmatched introduction")
                return under(h, args, self.step, v, None)
            ensure(a0 in self.assign and self.equal(self.assign[a0], b0),
                   "single-valued labeled assignment")
            src, rest = spine(v)
            if src in self.gates:
                u = self.gates[src]
                if u.dst in self.assign and self.equal(self.assign[u.dst], u.src):
                    ensure(u.dst == a0 and len(rest) == 1 and self.equal(u.src, b0),
                           "full equality at cancellation")
                    self.counts["old cancel" if a0 in self.old_keys else "new cancel"] += 1
                    self.counts["private"] += int(bool(args))
                    return put(rest[0][1], args), "cancel"
            return under(h, args, self.step, v, a0)
        op, x = args.pop(0)
        left, right = g.source_word, g.target_word
        if op == "at":
            tag = self.fresh_type(left)
            self.assign[tag] = x
            self.received[tag] = g.origin
            src = at(v, tag)
            a1, b1 = self.instantiate(a0, tag), self.instantiate(b0, x)
            ensure(self.q[a0[1]] == left and self.q[b0[1]] == right, "binder labels")
            event = ("all", tag)
        else:
            ensure(a0[0] == b0[0] == "arr", "matching arrow")
            child = fw.Door(b0[1], a0[1], g.origin, right, left)
            src = call(v, self.wrap(x, child))
            a1, b1, event = a0[2], b0[2], "arr"
        suffix = fw.Door(a1, b1, g.origin, left, right)
        return put(self.wrap(src, suffix), args), event

    def erase_view(self, t, colored, ctx=()):
        # Keep the whole term, stack and the two gate types. Only compare
        # names up to renaming. In particular do not discard u or v here.
        k = t[0]
        if k in ("T", "v"):
            if t[1] in ctx:
                return (k, ctx.index(t[1]))
            if k == "T":
                old = self.forget[t] if colored else t
                return ("free", old)
            gates = self.gates if colored else self.tr.gates
            if t in gates:
                g = gates[t]
                left, right = (g.src, g.dst) if colored else (g.view(1-g.side), g.view(g.side))
                return ("gate", self.erase_view(left, colored), self.erase_view(right, colored))
            return ("free", self.copies[t][1] if colored else t)
        if k in ("gen", "lam", "all"):
            return (k, *(self.erase_view(a0, colored, ctx) for a0 in t[2:-1]),
                    self.erase_view(t[-1], colored, (t[1],)+ctx))
        return (k, self.erase_view(t[1], colored, ctx), self.erase_view(t[2], colored, ctx))

    def written(self, s, q, local=frozenset()):
        # Check the stronger uniformity of *visible* syntax, stopping at
        # opaque names. A hidden assignment need not carry this same label.
        if s[0] == "all":
            ensure(self.q[s[1]] == q, "wrong label inside a domain")
            self.written(s[2], q, local | {s[1]})
        elif s[0] == "arr":
            self.written(s[1], q, local)
            self.written(s[2], q, local)
        else:
            ensure(s[0] == "T" and self.q[s[1]] == q, "visible type crossed a gate")
            ensure(s[1] in local or s[1] in a.types, "loose local type")

    def position(self, t, q, local=frozenset()):
        op = t[0]
        if op == "app" and t[1] in self.gates:
            g = self.gates[t[1]]
            c = self.letters.color(g.origin)
            ensure(g.target_word == q and g.source_word == fw.across(q, c),
                   "wrong pair of gate labels")
            ensure(sf.free(t[2]).isdisjoint(local), "escaping binder at gate")
            self.written(g.dst, q)
            self.written(g.src, g.source_word)
            self.position(t[2], g.source_word)
        elif op == "v":
            if t[1] not in local:
                ensure(self.regions[t] == q, "free term crossed a gate")
                self.written(self.infer(t), q)
        elif op in ("gen", "lam"):
            if op == "gen":
                ensure(self.q[t[1]] == q, "wrong type abstraction")
            else:
                self.written(t[2], q, local)
            self.position(t[-1], q, local | {t[1]})
        else:
            self.position(t[1], q, local)
            if op == "at":
                self.written(t[2], q, local)
            else:
                self.position(t[2], q, local)

    def probe_from_cut(self, record):
        # Start before probing this particular argument. Ordinary expansion
        # selects the exact occurrence. Require the same copy at the first head.
        v = nf(self.erased)
        ensure(v in self.expanded and same(ty(self.erased), ty(v)), "short answer at (66)")
        required = self.expanded[v]
        ensure(self.copies[required][1] == record.answer[0], "contributing copy")
        q = self.regions[required]
        self.anchor = len(record.path), q
        self.counts["cuts"] += 1
        for a0, b0 in record.parameters.values():
            back = a0 in self.tr.tags
            last, base = (a0, b0) if back else (b0, a0)
            entries = []
            while last in self.tr.tags:
                entries.append(last)
                last = self.tr.tags[last][0]
            ensure(entries and last == base, "opposite old endpoints")
            route = ()
            for key in entries if back else reversed(entries):
                route = fw.across(route, self.letters.color(key))
            ensure(route == q, "earlier word at (66)")
            self.counts["earlier lists"] += 1
        self.fresh_pass(self.root, (), record, required)

    def fresh_pass(self, arg, q, record, required):
        self.counts["descents"] += 1
        s = self.infer(arg)
        self.written(s, q)
        args = iter(record.terms)
        actual = iter(record.chains.values())
        variables, terms = {}, []
        while s[0] != "T":
            if s[0] == "all":
                x, _ = next(actual)
                new = self.fresh_type(q)
                self.forget[new] = x
                variables[x] = new
                s = self.instantiate(s, new)
                arg = at(arg, new)
            else:
                var = free(s[1])
                self.regions[var] = q
                self.copies[var] = (None, next(args))
                terms.append(var)
                arg = call(arg, var)
                s = s[2]
        self.finish(record, 0, arg, q, (variables, terms), required)

    def check_end(self, record, head, args, fresh):
        other = self.regions[head]
        self.written(self.infer(head), other)
        terms = [None] * len(record.terms)
        if fresh is not None:
            variables, terms = fresh
            actual = iter(record.chains.values())
            for op, t in args:
                if op != "at":
                    continue
                var, expected = next(actual)
                path = []
                while t in self.assign:
                    ensure(t in self.received, "old key on a new exterior chain")
                    path.append(t)
                    t = self.assign[t]
                ensure(t == variables[var] and tuple(self.forget[x] for x in reversed(path))
                       == expected, "exact later list")
                q = self.q[t[1]]
                route = ()
                for tag in reversed(path):
                    c = self.letters.color(self.received[tag])
                    q = fw.across(q, c)
                    route = fw.across(route, c)
                    ensure(q == self.q[tag[1]], "each step follows the indicated gate")
                ensure(q == other, "required endpoint after fresh pass")
                if self.anchor is not None:
                    depth, word0 = self.anchor
                    oriented = route[::-1] if (len(record.path)-depth) % 2 else route
                    ensure(oriented == word0, "later word at (67)")
                self.routes[record.path, var] = route
                self.counts["later lists"] += 1
        children = [v for op, v in args if op == "app"]
        for i, (arg, needed) in enumerate(zip(children, terms, strict=True)):
            self.fresh_pass(arg, other, self.tr.done[record.path+(i,)], needed)

    def finish(self, record, start, t, q=(), fresh=None, required=None):
        target = self.infer(t)
        events, states, answer = record.events, record.states, record.answer
        for j in range(start, len(states)):
            raw = states[j]
            self.position(t, q)
            ensure(self.equal(self.infer(t), target), "typed intermediate stack")
            ensure(self.erase_view(t, True) == self.erase_view(raw, False), "whole erased state")
            self.counts["states"] += 1
            t, e = self.step(t, None)
            if t is None:
                ensure(j == len(events) and self.copies[e[0]][1] == answer[0]
                       and len(e[1]) == len(answer[1]), "required final head and arity")
                if required is not None:
                    ensure(e[0] == required, "exact input at next head, with its label")
                self.check_end(record, e[0], e[1], fresh)
                return
            expected = events[j]
            if isinstance(e, tuple):
                ensure(e[0] == expected[0] == "all", "same new opening")
                self.forget[e[1]] = expected[1]
                if self.anchor is not None:
                    depth, _ = self.anchor
                    raw_gate = self.tr.locations[expected[1]]
                    origin = raw_gate.lineage[depth-1] if depth else 1
                    ensure(self.received[e[1]] == origin, "wrong generating occurrence")
                    self.counts["origins"] += 1
            else:
                ensure(e == expected, "same steps")
        raise ValueError("late stop")


def run(name, u, v, e, d, mid=True):
    x = free(u)
    ensure(same(ty(e), arr(u, v)) and same(ty(d), arr(v, u)), "typed candidates")
    ensure(nf(call(d, call(e, x))) == x, "ordinary open identity")
    u, v = named(u), named(v)
    x = free(u)
    tr = Audit(name, u, v, mid)
    tr.compare(call(d, tr.seal(Supply(v, {}, 1), call(e, x))), x)
    scores = tr.source.score(), tr.target.score()
    ensure(scores[0] <= scores[1], "static type words")
    if not tr.rigid:
        ensure(scores == (word(u), word(v)), "independent word check")
    check_flow(tr)
    before = Counter()
    for record in tr.done.values():
        if mid:
            lift = Lift(tr, record.before)
            lift.counts = before
            lift.probe_from_cut(record)
        for j, residual in enumerate(record.states):
            tr.stats["midpoints"] += 1
            lift = Lift(tr, residual)
            lift.finish(record, j, lift.root)
    for key in ("cuts", "origins", "states", "earlier lists", "later lists"):
        if mid:
            tr.stats["pre " + key] = before[key]
    print(name, dict(tr.stats))
    return tr


def case(fn, **kw):
    # Obtain just the fixture terms. Restore the fixture runner on return.
    with patch.object(fw, "run", side_effect=lambda *args: args[:5]):
        return fn(**kw)


def uniform(values, reason):
    seen = set(values)
    ensure(len(seen) <= 1, reason)
    return next(iter(seen), None)


def push(values, f):
    total = Counter()
    for old, n in values.items():
        total[f(old)] += n
    return total


def signed(chain, f):
    total = Counter()
    for j, i in enumerate(chain):
        total[f(i)] += (-1)**j
    ensure(total.total() == 1, "odd list, total one")
    return total


class Components:
    """Roots online, then connectivity rebuilt independently from actual births."""
    def __init__(self, tr, path, k):
        self.tr = tr
        self.root, self.w, self.clusters = {}, {}, defaultdict(set)
        self.stats, self.target = tr.stats, tr.target
        self.vertex = {}
        self.edges = defaultdict(set)
        for level in range(k, len(path)+1):
            pt = tr.done[path[:level]]
            for event in pt.opens:
                self.add(event)
        self.check_components()
        for name, (_, chain) in tr.done[path].chains.items():
            group = tr.source.owner[name]
            value = signed(chain, self.root.__getitem__)
            ensure(value == self.w.setdefault(group, value), "all members agree")
        self.stats["segments"] += 1

    def add(self, event):
        previous = set(self.root)
        inherited = set(slots(event.gate)) & previous
        uniform((self.root[i] for i in inherited), "two roots at entrance")
        ours = defaultdict(list)
        for tag in event.choices:
            depth, number = self.tr.when[tag]
            g = self.target.owner[self.tr.tags[tag][1]]
            ensure(self.target.place[g] == event.gate.path, "static position")
            self.vertex[tag] = (depth, number, g)
            ours[g].append(tag)
            self.edges[tag] = set()

        local = set(event.choices)
        touches = defaultdict(set)
        groups = []
        for child in event.births:
            retained = set(slots(child)) & self.edges.keys()
            ensure(retained - local <= inherited, "hidden slot became a literal slot")
            here = {self.vertex[i][2] for i in retained & local}
            ensure(len(here) <= 1, "birth joined two local groups")
            for g in here:
                touches[g].update(retained - local)
            for i in retained:
                self.edges[i].update(retained)
            groups.append((child, retained))

        for g, tags in ours.items():
            base = self.vertex[tags[0]]
            for i in touches[g]:
                ensure(g in self.target.arrow[self.vertex[i][2]], "missing directed edge")
            old = uniform((self.root[i] for i in touches[g]), "old roots merged")
            for tag in tags:
                self.root[tag] = old or base
                self.clusters[old or base].add(tag)
        for child, retained in groups:
            root = uniform((self.root[i] for i in retained), "edge with two colors")
            if root is not None:
                ensure(self.target.below(root[2], child.path), "gate outside root child")

    def check_components(self):
        todo = set(self.edges)
        while todo:
            start = todo.pop()
            reached, queue = {start}, [start]
            while queue:
                nexts = self.edges[queue.pop()] & todo
                todo.difference_update(nexts)
                reached.update(nexts)
                queue.extend(nexts)
            root = self.root[start]
            ensure(reached == self.clusters[root], "birth graph differs from online roots")
            oldest = min(self.vertex[t][:2] for t in reached)
            ensure({self.vertex[t] for t in reached if self.vertex[t][:2] == oldest} == {root},
                   "ambiguous earliest group")
            for t in reached:
                ensure(self.target.reaches(root[2], self.vertex[t][2]), "directed reach")
            self.stats["components"] += 1


def reset(tr, whole, last, depth):
    # Attach a last-pass class to its entire component on a longer segment.
    to_old = {}
    for r, cluster in last.clusters.items():
        old = uniform((whole.root[i] for i in cluster), "suffix failed to refine")
        ensure(r[0] == depth, "last-pass root")
        to_old[r] = old
        if old[0] < depth:
            ensure(tr.target.reaches(old[2], r[2]) and
                   tr.target.height(old[2]) > tr.target.height(r[2]),
                   "reset lacks strict directed descent")
            tr.stats["strict pieces"] += 1
    for x, counts in last.w.items():
        ensure(push(counts, to_old.__getitem__) == whole.w[x], "lost signed part")
        tr.stats["resets"] += 1


def future(tr, matrices, x, y):
    prior = tr.source.place[x]
    later_path = tr.source.place[y]
    d = len(prior)
    old, new = matrices[prior, 0], matrices[later_path, 0]
    frontier = tr.done[prior].frontiers[later_path[d]]
    marking = {i: uniform((old.root[k] for k in slots(g)), "gate marks two roots")
               for i, g in frontier.items()}
    to_prior = {}
    for r, cluster in new.clusters.items():
        def origin(t):
            return tr.locations[t].lineage[d]

        after = [t for t in cluster if t not in old.root]
        if r[0] > d:
            uniform(map(origin, after), "fresh component arose under two supplies")
        if not after:
            continue
        assigned = uniform((marking[origin(t)] for t in after), "component only partly marked")
        if r[0] <= d:
            ensure(assigned == r, "new part lost the earlier root")
        elif assigned is not None:
            ensure(r[2] in tr.target.inside[assigned[2]], "new root outside earlier child")
        to_prior[r] = assigned
        tr.stats["whole buckets"] += 1
    # The chosen child uses some member of x, even if not its representative.
    # The new contribution can contain many canceling pairs.
    ensure(push(new.w[y], to_prior.__getitem__) == old.w[x],
           "future decomposition, including the unmarked bucket")
    tr.stats["future"] += 1
    if y in tr.source.arrow[x]:
        for k in range(d+1):
            ensure(matrices[prior, k].w[x] == matrices[later_path, k].w[y],
                   "directed common-child conservation")
            tr.stats["common"] += 1
    for r, n in old.w[x].items():
        if n <= 0:
            continue
        live = [a for a, m in new.w[y].items() if m > 0 and to_prior[a] == r]
        ensure(live, "no positive descendant")
        tr.stats["same root"] += int(r in live)
        tr.stats["moved root"] += sum(a0 != r for a0 in live)


def check_flow(tr):
    tables = {}
    for path in tr.done:
        depth = len(path)
        for k in reversed(range(depth+1)):
            tab = tables[path, k] = Components(tr, path, k)
            if k == 0:
                # Negative controls for adding dependency links by hand.
                sites = defaultdict(set)
                for i, root in tab.root.items():
                    prop, site = tr.tags[i]
                    sites[site].add(root)
                    for name in sf.free(prop):
                        older = ("T", name)
                        if older in tab.root and tab.root[older] != root:
                            tr.stats["separate hidden dependencies"] += 1
                tr.stats["sites with multiple roots"] += sum(
                    len(roots) > 1 for roots in sites.values())
            if depth > k:
                prior = tables[path[:-1], k]
                ensure(all(tab.root[t] == r for t, r in prior.root.items()), "old root changed")
                reset(tr, tab, tables[path, depth], depth)
            for x, counts in tab.w.items():
                for r, n in counts.items():
                    if n < 0:
                        tr.stats["negative"] += 1
                    if n > 0:
                        ensure(tr.target.height(r[2]) >= tr.source.height(x) + int(r[0] < depth),
                               "positive root height inequality")
                        tr.stats["height"] += 1
    for x, children in tr.source.inside.items():
        for y in children:
            future(tr, tables, x, y)


def fork():
    # The longest directed path from x goes left. The right branch has a
    # grouped outer and a vacuous inner binder. No single branch tests both.
    u = all_t(lambda x: arr(
        all_t(lambda y: arr(arr(x, y), all_t(lambda z: arr(arr(y, z), z)), y)),
        all_t(lambda b: arr(arr(x, b), all_t(lambda _: arr(I, b)), x))))

    def body(x):
        return sf.sub(u[2], u[1], x)

    r = all_t(lambda z: arr(u, body(z)))
    v = all_t(lambda z: arr(r, body(z)))
    e = lam(u, lambda p: gen(lambda z: lam(r, lambda k: at(k, z, p))))
    h = gen(lambda z: lam(u, lambda p: at(p, z)))
    d = lam(v, lambda t: gen(lambda z: at(t, z, h)))
    ensure(word(u) == word(v) == (3,), "tight alternative path")
    tr = run("fork", u, v, e, d)
    for stat in ("strict pieces", "future", "common", "negative", "same root", "moved root"):
        ensure(tr.stats[stat], "missing " + stat)


def terminal():
    # Deliberately drop a waiting terminal edge from the path to its body.
    tr = run("O", sf.O, sf.O, identity(sf.O), identity(sf.O))
    failed = []
    for j, t in enumerate(tr.done[()].states):
        try:
            Lift(tr, t, lose_terminal=True)
        except ValueError as exc:
            ensure(str(exc) == "gate erasure", "wrong negative control")
            failed.append(j)
    ensure(failed == [2, 3], "ignored waiting conversion")
    print("rejected dropping terminal", failed)

    # Recut after both sibling inputs have already been sent. They have
    # different old labels. A lift still exists, but no single later word.
    u = arr(sf.O, sf.O, sf.O)
    tr = run("siblings", u, u, identity(u), identity(u))
    p = tr.done[()]
    for j, expected in ((0, 1), (3, 2)):
        replay = Lift(tr, p.states[j])
        replay.finish(p, j, replay.root)
        words = list(replay.routes.values())
        ensure(len(words) == 2 and all(len(w) == 1 for w in words), "two singleton words")
        ensure(len(set(words)) == expected, "inappropriate word comparison across siblings")
        print("distinct sibling words", j, expected)


def nested():
    tr = run(*case(fw.two_copies, nested=True))
    for stat in ("old cancel", "new cancel", "private", "part spine", "later lists",
                 "separate hidden dependencies", "sites with multiple roots"):
        ensure(tr.stats[stat], "missing " + stat)


def size():
    # A 129-node source splits through a fixed 106-node public target.
    import image as m
    n = 6
    s = m.slot(n)
    ensure((m.nodes(s), m.nodes(m.d)) == (129, 106), "size reversal")
    e = lam(s, lambda p: gen(lambda y: a.two(y, m.t.algebra(y),
        lambda seed, h: m.enter(n, p, y, seed, h))))
    with patch.multiple(m, depth=n, small=s, u=m.o.inner(s)):
        d = m.fold(False)
    run("size", s, m.d, e, d, False)


def opaque():
    v = all_t(lambda b: arr(I, b))
    e = lam(sf.O, lambda p: gen(lambda b: lam(I, lambda h:
        at(h, b, at(h, b, at(p, b))))))
    d = lam(v, lambda t: gen(lambda x: at(t, x, a.unit)))
    tr = run("opaque", sf.O, v, e, d)
    i, j, k = tr.tags
    ensure(tr.tags[j] == tr.tags[k] and tr.tags[j][0] == i, "same hidden assignment")
    root, other = (tr.target.owner[tr.tags[t][1]] for t in (i, j))
    ensure(not tr.target.reaches(root, other), "accidental directed edge")
    ensure(tr.stats["components"] == 3 and tr.stats["sites with multiple roots"] == 1,
           "different activations did not stay separate")


def parameters():
    z = atom()
    plain = run("atom", z, z, identity(z), identity(z))
    ensure(plain.target.score() == (), "empty chain")

    def h(x):
        return all_t(lambda y: arr(arr(x, y), z))

    u = all_t(lambda x: arr(h(x), z))
    v = all_t(lambda b: arr(arr(z, b), arr(b, z), u))
    e = lam(u, lambda p: gen(lambda b: a.two(arr(z, b), arr(b, z), lambda f, g:
        gen(lambda x: lam(h(x), lambda k: call(g, call(f, at(p, x, k))))))))
    r = later.z(z)
    send = lam(z, lambda x: gen(lambda y: lam(arr(z, y), lambda k: call(k, x))))
    take = lam(r, lambda f: at(f, z, identity(z)))
    d = lam(v, lambda t: at(t, r, send, take))
    tr = run("parameter", u, v, e, d)
    ensure(tr.stats["rigid replay"] and tr.stats["common"] and tr.stats["private"],
           "rigid contact with later path")
    ensure(tr.source.score() == tr.target.score() == (2,), "open score")


def growth():
    # The fixed-target and size controls exercise the forest without
    # quadratic replay. Include the typed open equation in each case.
    for n in range(1, 4):
        _, e, d = levels.pair(n)
        run(f"fixed {n}", levels.layer(n), levels.target, e, d, False)
    run("compound", a.S, a.W, a.encode, lam(a.W, lambda v: a.from_w(v)), False)
    p = fw.power
    run("reader", p.U, p.U, p.e0, p.d0, False)
    u = p.star(p.U)
    run("translated", u, u, p.translate(p.e0), p.translate(p.d0), False)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("repeat", "initial", "tails", "copied"):
        run(*case(getattr(fw, mode)))
    else:
        {"fork": fork, "terminal": terminal, "growth": growth, "nested": nested,
         "opaque": opaque, "size": size, "parameters": parameters}[mode]()
    print("PASS", mode, sf.steps, "cached contractions")
