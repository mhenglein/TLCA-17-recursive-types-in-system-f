"""Separate all term accesses of the open examples in column_cuts. Python 3.11+."""
from dataclasses import dataclass
from functools import partial

import column_cuts as cases
from attachments import B, adapter, closed_run, insert, lams, translate
from column_cuts import Trace, Term, h, p, tree
from cps import Z
from dependence import distinct
from spines import O, all_t, alpha, arr, at, call, compare, ensure, f, gen, identity, lam, long


@dataclass
class Piece:
    term: tuple | None
    env: dict
    pos: tuple
    uses: int = 0


def plan(source, left, right):
    """Separate syntax by the *use* of a delayed argument, not its creation."""
    choices, needed = {}, set()

    def visit(piece, typ):
        stack = []
        while typ[0] != "T":
            if typ[0] == "all":
                stack.append((None, None))
            else:
                stack.append((Piece(None, {}, ()), typ[1]))
            typ = typ[2]
        t, env, addr = piece.term, piece.env, piece.pos
        pending = [u for u, _ in stack[::-1]]
        for _ in range(50000):
            needed.add(addr)
            if t[0] == "v":
                if t == p:
                    break
                ref = env[t[1]]
                ensure(addr not in choices, "conflicting static choices")
                choices[addr] = ref.uses
                ref.uses += 1
                if ref.term is None:
                    break
                t, env, addr = ref.term, ref.env, ref.pos+(choices[addr],)
            elif t[0] in ("lam", "gen"):
                value = pending.pop()
                if t[0] == "lam":
                    env = env | {t[1]: value}
                t, addr = t[-1], addr+("b",)
            else:
                pending.append(Piece(t[2], env, addr) if t[0] == "app" else None)
                t, addr = t[1], addr+("f",)
        else:
            raise TimeoutError("unrolling UNKNOWN")
        ensure(len(stack) == len(pending), "outside arity")
        for (_, child), ref in zip(stack, pending[::-1]):
            if child is not None:
                visit(Piece(ref.term, ref.env, ref.pos+(0,)), child)

    root = Piece(left, {}, ("E",))
    visit(Piece(right, {"h": root}, ("D",)), source)
    return choices, root.uses, needed


def expand(t, k):
    if t[0] == "T":
        return t
    if t[0] == "all":
        return ("all", t[1], expand(t[2], k))
    return arr(*([expand(t[1], k)] * k), expand(t[2], k))


def wrap(t, k, value, insert):
    if t[0] == "T":
        return value
    if t[0] == "all":
        name = ("T", next(f.ids))
        return ("gen", name[1], wrap(f.sub(t[2], t[1], name), k, at(value, name), insert))
    if insert:
        z = expand(t[1], k)

        def inputs(xs):
            if len(xs) == k:
                return wrap(t[2], k, call(value, wrap(t[1], k, xs[0], False)), True)
            return lam(z, lambda x: inputs(xs+[x]))

        return inputs([])
    return lam(t[1], lambda x: wrap(t[2], k, call(value,
        *([wrap(t[1], k, x, True)]*k)), False))


def build(name, u, v, sender, observer, sparse=False):
    # Both terms are expanded before composing at the public boundary.
    send = long(sender, v, {"p": u, "b": O})
    read = long(observer, u, {"h": v, "b": O})
    choices, roots, needed = plan(u, send, read)
    k = max(choices.values())+1
    ensure(1 <= roots <= k <= (3 if sparse else 2), "outside this small test")
    t = expand(v, k)

    def emit(term, env, pos, terms, types):
        if sparse and pos not in needed:
            # A short default suffices for a piece never entered.
            return at(("v", "b"), expand(f.infer(term, types, terms), k))
        op, x, *args = term
        if op == "v":
            if x in ("p", "b"):
                return wrap(u, k, p, True) if x == "p" else term
            return env[x][choices.get(pos, 0)]
        if op == "gen":
            return ("gen", x, emit(args[0], env, pos+("b",), terms, types | {x}))
        if op == "lam":
            def inputs(xs):
                if len(xs) == k:
                    return emit(args[1], env | {x: xs}, pos+("b",),
                                terms | {x: args[0]}, types)
                return lam(expand(args[0], k), lambda y: inputs(xs+[y]))
            return inputs([])
        head = emit(x, env, pos+("f",), terms, types)
        if op == "at":
            return at(head, expand(args[0], k))
        return call(head, *(emit(args[0], env, pos+(i,), terms, types) for i in range(k)))

    inputs = [("v", "h"+str(i)) for i in range(k)]
    expanded = emit(read, {"h": inputs}, ("D",), {"h": v, "b": O}, set())
    y = wrap(u, k, expanded, False)
    ctx = {z[1]: t for z in inputs} | {"b": O}
    ensure(alpha(f.infer(y, set(), ctx)) == alpha(u), "expanded D")
    both = y
    senders = []
    for i, z in enumerate(inputs):
        x = emit(send, {}, ("E", i), {"p": u, "b": O}, set())
        senders.append(x)
        ensure(alpha(f.infer(x, set(), {"b": O, "p": u})) == alpha(t), "expanded E")
        both = f.sub(both, z[1], x)
    compare(name, both, p, u, {"p": u, "b": O})

    class Separate(Trace):
        separated = True

        def expose(self, closure, typ, external, a):
            if not a:
                for i in range(1, k):
                    self.gates.append((None, distinct(t), {}))
                    self.gate_types.append(t)
                closure.env = {z[1]: Term(senders[i], {}, 0, i) for i, z in enumerate(inputs)}
            super().expose(closure, typ, external, a)

    before = Trace(u, v, send, read)
    after = Separate(u, t, senders[0], y)
    used = [gate for _, gate in after.visits]
    ensure(len(set(used) & set(range(k))) == roots, "number of active roots")
    ensure(len(set(used)) == len(used), "public reuse")
    ensure([a for a, _ in before.visits] == [a for a, _ in after.visits], "order")
    ensure(before.paths == after.paths, "type paths")
    checks = after.audit()
    ensure(before.audit() == checks, "comparison count")
    outcome = after.replace()
    ensure(not outcome.get("lost") and not outcome.get("shared"), "cut replay")
    print(name, "arity", k, "public entries", len(used), "comparisons", checks,
          "residuals", outcome)
    return before


def markers(u, v, send, read):
    """Follow all three transfers on two separate roots with disjoint map contexts."""
    u, v = distinct(u), distinct(v)
    inner = dict(tree(u))[(0, 0)][0][0]
    spine = dict(tree(v))
    primary = {spine[(0, 2, 0, 0)][0][0]: [3]}
    second = {spine[()][0][0]: [1], spine[(0,)][0][0]: [2]}
    cols = [("T", "B"+str(j)) for j in range(5)]
    bs = {c[1] for c in cols}
    maps = {j: ("v", "map"+str(j)) for j in range(1, 5)}

    def select(t, plan):
        return insert(t, lambda x: [cols[j] for j in plan.get(x, ())])

    def adapt(t, x, inbound, plan):
        return adapter(t, x, inbound, plan, cols, maps)

    def terms(side):
        return {m[1]: arr(cols[j-1], cols[j]) for j, m in maps.items() if j % 2 == side}

    incoming, outgoing = {inner: [0]}, {inner: [4]}
    src, dst = select(u, outgoing), select(u, incoming)
    public = [select(v, plan) for plan in (primary, second)]
    e = f.sub(translate(send, cols, {}), "p", adapt(u, p, True, outgoing))
    senders = [adapt(v, e, False, plan) for plan in (primary, second)]
    ctx = {"p": src, "b": O}
    for term, ty in zip(senders, public):
        ensure(alpha(f.infer(term, bs, ctx | terms(0))) == alpha(ty), "E markers")
    d = translate(read, cols, {})
    targets = ["h", "other"]
    for name, plan in zip(targets, (primary, second)):
        d = f.sub(d, name, adapt(v, ("v", name), True, plan))
    d = adapt(u, d, False, incoming)
    dctx = dict(zip(targets, public)) | terms(1) | {"b": O}
    ensure(alpha(f.infer(d, bs, dctx)) == alpha(dst), "D markers")
    both = f.sub(f.sub(d, "h", senders[0]), "other", senders[1])

    def relay(z, a, x, g):
        for j in range(1, 5):
            x = call(maps[j], x)
        return at(z, a, x, g)

    marked = all_t(lambda a: arr(cols[0], arr(O, a), a))
    expected = gen(lambda a: lam(arr(marked, a), lambda k:
        at(p, a, lam(all_t(lambda t: arr(cols[4], arr(O, t), t)),
            lambda z: call(k, gen(lambda t: lam(cols[0], lambda x:
                lam(arr(O, t), lambda g: relay(z, t, x, g)))))))))
    compare("all four maps", both, expected, dst, ctx | terms(0) | terms(1), bs)

    def merge(t):
        for c in cols:
            t = f.sub(t, c[1], B)
        for m in maps.values():
            t = f.sub(t, m[1], identity(B))
        return t

    compare("merged columns", merge(both), p, merge(dst), {"p": merge(src), "b": O}, {"B"})

    class Merged(Trace):
        def expose(self, closure, typ, external, a):
            if not a:
                self.types.add("B")
                self.gates.append((None, distinct(merge(public[1])), {}))
                self.gate_types.append(merge(public[1]))
                closure.env["other"] = Term(merge(senders[1]), {}, 0, 1)
            super().expose(closure, typ, external, a)

    log = Merged(merge(src), merge(public[0]), merge(senders[0]), merge(d))
    uses = [gate for _, gate in log.visits]
    ensure(len(uses) == len(set(uses)), "unshared marker trace")
    ensure(uses[0] == 0 and dict((gate, addr) for addr, gate in log.visits)[1] == (0, 0),
           "second root timing")
    outcome = log.replace()
    ensure(outcome.get("marked") and not outcome.get("shared") and
           not outcome.get("lost"), "marker cut replay")
    print("separate maps", "public entries", len(uses), "residuals", outcome)


def multi():
    u = Z(Z(O))
    alg = lambda a: all_t(lambda c: arr(arr(c, a), arr(a, c), u, c))
    unit, star = all_t(lambda r: arr(r, r)), gen(identity)
    v = all_t(lambda a: arr(alg(a), unit, a))
    send = gen(lambda a: lam(alg(a), lambda k: lam(unit, lambda _:
        at(k, a, identity(a), identity(a), p))))
    unused = at(h, unit, gen(lambda c: lam(arr(c, unit), lambda _: lam(arr(unit, c),
        lambda w: lam(u, lambda _: call(w, star))))), star)
    later = h

    def child(z):
        def again(b, g):
            return at(later, b, gen(lambda d: lam(arr(d, b), lambda _: lam(arr(b, d), lambda w:
                lam(u, lambda _: at(z, d, lam(O, lambda o: call(w, call(g, o)))))))), unused)
        return gen(lambda b: lam(arr(O, b), lambda g: again(b, g)))

    def changed(q):
        return gen(lambda a: lam(arr(Z(O), a), lambda g:
            at(q, a, lam(Z(O), lambda z: call(g, child(z))))))

    def reader():
        return at(h, u, gen(lambda c: lam(arr(c, u), lambda _: lam(arr(u, c), lambda w:
            lam(u, lambda q: call(w, changed(q)))))), star)

    log = build("independent roots", u, v, send, reader())
    ensure(cases.words(u) <= cases.words(v), "root words")
    paths = list(log.paths.values())
    ensure([len(row) for row in paths] == [1, 3, 1], "second binder path")
    visits = [log.moves[j][0] for j in paths[1]]

    def root(i):
        while True:
            parent = log.gates[log.visits[i][1]][0]
            if parent is None:
                return i
            i = parent

    ensure([root(i) for i in visits] == [visits[0], visits[0], 0], "isolated pair")
    later = ("v", "other")
    markers(u, v, long(send, v, {"p": u}), long(reader(), u, {"h": v, "other": v}))


def impredicative(split):
    """A reviewer's example with private applications waiting on both sides."""
    k = lambda a: all_t(lambda r: arr(r, a))
    unit, star = all_t(lambda r: arr(r, r)), gen(identity)
    copies = 3 if split else 1
    m = all_t(lambda t: arr(*([unit]*copies), t, t))
    n = lambda a: all_t(lambda t: arr(k(a), t, a))
    u = all_t(lambda x: arr(k(x), x))
    v = all_t(lambda a: arr(*([m]*(1+split)), k(a), n(a), a))
    b = ("v", "b")

    def body(a, ms, arg, g):
        def run(method, value):
            return at(method, k(a), *([star]*copies), value)
        ans = gen(lambda y: lam(y, lambda z: at(g, y, run(ms[-1], arg), z)))
        inside = gen(lambda r: lam(r, lambda _: at(p, a, ans)))
        return at(run(ms[0], inside), a, at(b, a))

    send = gen(lambda a: lams([m]*(1+split), lambda ms:
        lam(k(a), lambda arg: lam(n(a), lambda g: body(a, ms, arg, g)))))
    delta = gen(lambda t: lams([unit]*copies, lambda xs: lam(t, lambda z:
        at(at(xs[0], unit, xs[1 if split else 0]), t, at(xs[-1], t, z)))))
    read = gen(lambda x: lam(k(x), lambda arg:
        at(h, x, *([delta]*(1+split)), arg, gen(lambda r:
            lam(k(x), lambda w: lam(r, lambda y: at(w, r, y)))))))
    log = cases.check("private tails "+("split" if split else "shared"), u, v, send, read)
    ensure(bool(log.replace()["lost"]) != split, "private control")
    if split:
        used = [gate for _, gate in log.visits]
        ensure(len(used) == len(set(used)), "private sharing")
        log.separated = True
        ensure(log.audit() == (0, 1), "later binder")
        spine = dict(tree(distinct(v)))
        path = [spine[addr][0][0] for addr in [(3,), (3, 0), (2,)]]
        selected = dict(tree(distinct(u)))[(0,)][0][0]
        closed_run(u, v, lam(u, lambda x: f.sub(send, "p", x)),
                   lam(v, lambda y: f.sub(read, "h", y)), "private markers", selected, path)


if __name__ == "__main__":
    impredicative(False)
    impredicative(True)
    for n in (1, 2):
        cases.layers(n, build)
    cases.repeat(build)
    cases.nested(build)
    cases.delayed(False, build)
    multi()
    cases.layers(3, partial(build, sparse=True))
    for joint in (True, False):
        fun, _, v, make, _, dec = cases.readers(joint, terms_only=True)
        build("Joint" if joint else "Binary", fun(v), v, call(make, p), call(dec, h), sparse=True)
    print("checks", f.checks, "cached contractions", f.steps)
