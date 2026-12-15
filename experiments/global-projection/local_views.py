"""Test the two local views at actual pending operations, Python 3.11+."""
from collections import Counter, defaultdict

from attachments import B, adapter, insert, lams, translate
from column_cuts import Frame, Tag, Term, Trace, h, operand, p, tree
from cps import Z
from specialization import pure
from dependence import distinct
from spines import O, all_t, alpha, arr, at, call, compare, ensure, f, gen, identity, lam, long, readers


def local(t, env):
    return operand(t, {x: Tag(getattr(q, "local", q.value))
                       for x, q in env.items() if isinstance(q, Tag)}).value


def same(left, right, where):
    ensure(alpha(left) == alpha(right), (where, left, right))


class Views(Trace):
    def __init__(self, u, v, e, d):
        self.v = v
        self.stats = Counter()
        self.faces = {}
        self.matches = defaultdict(set)
        super().__init__(u, v, e, d)

    def typed(self, term, env):
        # Derive the lexical type afresh, before applying local assignments.
        ctx = self.ctx | {"h": self.v}
        types = self.types | {"B"}
        for x, cell in env.items():
            if isinstance(cell, Tag):
                types.add(x)
            elif x != "h":
                ctx[x] = cell.lex
        return f.infer(term, types, ctx)

    def paint(self, typ, scope, side):
        return operand(typ, {x: Tag(self.faces[i][side]) for x, i in scope.items()}).value

    def open(self, ref, stack, a):
        _, shape, outer = self.gates[ref.gate]
        side = ref.owner
        callee = local(self.typed(ref.code, ref.env), ref.env)
        same(callee, self.paint(shape, outer, side), "supplied closure")
        scope = outer.copy()
        move = len(self.moves)
        super().open(ref, stack, a)
        j = len(stack)
        while shape[0] != "T":
            j -= 1
            frame = stack[j]
            ensure(frame.public and frame.sender == 1-side, "direction")
            same(frame.before, self.paint(shape, scope, 1-side), "caller view")
            frame.receiver = self.paint(shape, scope, side)
            if shape[0] == "all":
                source = self.tags[move]
                view = getattr(source, "local", source.value)
                fresh = ("T", "recv"+str(move))
                frame.item.local = fresh
                self.faces[move] = {side: fresh, 1-side: view}
                scope[shape[1]] = move
                move += 1
            shape = shape[2]
        if shape[1] in scope:
            index = scope[shape[1]]
            if j < len(stack):
                last = stack[j]
                ty = last.before
                if ty[0] == "arr":
                    result = ty[2]
                else:
                    src = self.tags[move-1]
                    result = f.sub(ty[2], ty[1], getattr(src, "local", src.value))
                same(result, self.faces[index][1-side], "caller terminal")
                last.terminal = self.faces[index][side]
            if j:
                pending = stack[j-1]
                ensure(not pending.public, "private tail")
                pending.hops = getattr(pending, "hops", 0)+1
        else:
            ensure(shape == B and not j and a, "marker before cut")

    def head(self, closure, stack, a):
        self.types.add("B")
        ty = local(self.typed(closure.code, closure.env), closure.env)
        for frame in reversed(stack):
            frame.before = ty
            ty = f.sub(ty[2], ty[1], frame.item.value) if ty[0] == "all" else ty[2]
        while self.steps < 50000:
            self.steps += 1
            t, env, owner = closure.code, closure.env, closure.owner
            if closure.gate is not None:
                self.open(closure, stack, a)
            if t[0] == "v":
                if t[1] not in env:
                    return t, stack[::-1]
                closure = env[t[1]]
                if closure.gate is not None:
                    _, shape, outer = self.gates[closure.gate]
                    same(local(self.typed(t, env), env), self.paint(shape, outer, owner),
                         "caller declaration")
            elif t[0] in ("app", "at"):
                if t[0] == "at":
                    item = operand(t[2], env)
                    view = local(t[2], env)
                    same(getattr(item, "local", view), view, "forwarded name")
                    item.local = view
                else:
                    item = Term(t[2], env, owner)
                frame = Frame(item, owner)
                frame.before = local(self.typed(t[1], env), env)
                stack.append(frame)
                closure = Term(t[1], env, owner)
            else:
                frame = stack.pop()
                ensure((owner != frame.sender) == frame.public, "owner at match")
                ensure((t[0] == "gen") == isinstance(frame.item, Tag), "argument sort")
                current = self.typed(t, env)
                loc = local(current, env)
                if frame.public:
                    self.stats["public"] += 1
                    same(loc, frame.receiver, "receiver view")
                else:
                    self.stats["private"] += 1
                    same(loc, frame.before, "private match")
                    if getattr(frame, "hops", 0):
                        self.stats["pending"] += 1
                        names = [x for x in f.free(loc)
                                 if isinstance(x, str) and x.startswith("recv")]
                        if names:
                            self.stats["received"] += 1
                            actual = operand(current, env).value
                            self.matches[owner, alpha(actual)].add(alpha(loc))
                if t[0] == "lam":
                    frame.item.lex = t[2]
                closure = Term(t[-1], env | {t[1]: frame.item}, owner)
                if hasattr(frame, "terminal"):
                    ty = self.typed(closure.code, closure.env)
                    same(local(ty, closure.env), frame.terminal, "callee terminal")
                    self.stats["terminal"] += 1
        raise TimeoutError("view traversal UNKNOWN")


def methods(shared):
    k = lambda a: all_t(lambda r: arr(r, a))
    i, star = all_t(lambda r: arr(r, r)), gen(identity)
    m = all_t(lambda t: arr(i, i, i, t, t, t))
    n = lambda a: all_t(lambda t: arr(k(a), t, a))
    u = all_t(lambda x: arr(k(x), x))
    v = all_t(lambda a: arr(m, m, k(a), n(a), a))
    b = ("v", "b")

    def body(a, first, second, arg, g):
        def run(method, value, spare):
            return at(method, k(a), star, star, star, value, spare)
        dormant = run(first, arg, arg)
        after = run(first if shared else second, arg, dormant)
        ans = gen(lambda y: lam(y, lambda z: at(g, y, after, z)))
        inside = gen(lambda r: lam(r, lambda _: at(p, a, ans)))
        return at(run(first, inside, arg), a, at(b, a))

    send = gen(lambda a: lams([m, m, k(a), n(a)], lambda xs: body(a, *xs)))

    def unpack(t, x):
        left = at(x[0], i, x[1])
        box = pure(t, at(x[2], t, x[3]))
        return at(at(left, Z(t), box), t, identity(t))

    delta = gen(lambda t: lams([i, i, i, t, t], lambda xs: unpack(t, xs)))
    read = gen(lambda x: lam(k(x), lambda arg:
        at(h, x, delta, delta, arg, gen(lambda r:
            lam(k(x), lambda w: lam(r, lambda y: at(w, r, y)))))))
    return u, v, long(send, v, {"p": u, "b": O}), long(read, u, {"h": v})


def markers(u, v, e, d):
    u, v = distinct(u), distinct(v)
    y = dict(tree(u))[(0,)][0][0]
    spine = dict(tree(v))
    public = {spine[a][0][0]: [j] for j, a in enumerate([(3,), (3, 0), (2,)], 1)}
    cols = [("T", "B"+str(j)) for j in range(5)]
    maps = {j: ("v", "u"+str(j)) for j in range(1, 5)}

    def select(t, plan):
        return insert(t, lambda i: [cols[j] for j in plan.get(i, ())])

    def adapt(t, z, inbound, plan):
        return adapter(t, z, inbound, plan, cols, maps)

    def context(side):
        return {m[1]: arr(cols[j-1], cols[j]) for j, m in maps.items() if j % 2 == side}

    def merge(term):
        for x in cols:
            term = f.sub(term, x[1], B)
        for x in maps.values():
            term = f.sub(term, x[1], identity(B))
        return term

    src, dst = {y: [0]}, {y: [4]}
    s, t, w = select(u, src), select(u, dst), select(v, public)
    give = adapt(v, f.sub(translate(e, cols, {}), "p", adapt(u, p, True, src)), False, public)
    read = adapt(u, f.sub(translate(d, cols, {}), "h", adapt(v, h, True, public)), False, dst)
    types = {x[1] for x in cols}
    same(f.infer(give, types, {"p": s, "b": O} | context(1)), w, "odd maps")
    same(f.infer(read, types, {"h": w, "b": O} | context(0)), t, "even maps")
    same(merge(s), merge(t), "merged types")
    return merge(s), merge(w), merge(give), merge(read)


def run(shared, marked):
    terms = methods(shared)
    u, v, e, d = markers(*terms) if marked else terms
    name = ("shared" if shared else "separate")+(" marked" if marked else " plain")
    compare(name, f.sub(d, "h", e), p, u, {"p": u, "b": O}, {"B"} if marked else set())
    trace = Views(u, v, e, d)
    loss = trace.replace()
    entries = [slot for _, slot in trace.visits]
    ensure((len(entries) != len(set(entries))) == shared, "read separation")
    ensure(loss["lost"] == int(shared), "negative control")
    ensure(shared or loss["marked"] > 0, "dormant earlier reference")
    ensure([len(path) for path in trace.paths.values()] == [1, 3], "Y transfers")
    repeated = [len(s) for s in trace.matches.values() if len(s) > 1]
    ensure(repeated, "same actual code, different local operands")
    print(name, "matches", dict(trace.stats), "distinct local views", repeated, "masks", loss)


def option():
    # C025's G has a base case. No auxiliary bottom is needed for the split.
    family = lambda t: all_t(lambda a: arr(a, arr(t, a), a))
    s, c, r = ("T", "S"), ("v", "c"), ("v", "r")
    base = gen(lambda a: lam(a, lambda z: lam(arr(s, a), lambda _: z)))
    n = call(c, base)
    send = gen(lambda a: lam(a, lambda _: lam(arr(s, a), lambda k: at(p, a, k))))
    read = gen(lambda a: lam(arr(s, a), lambda k: at(h, a, call(k, n), k)))
    same(f.infer(send, {"S"}, {"p": Z(s)}), family(s), "option input")
    ctx = {"c": arr(family(s), s)}
    same(f.infer(read, {"S"}, ctx | {"h": family(s)}), Z(s), "option output")
    compare("Z into option", f.sub(read, "h", send), p, Z(s), ctx | {"p": Z(s)}, {"S"})
    step = gen(lambda x: lam(arr(x, s), lambda j: lam(arr(x, family(s)), lambda _:
        lam(family(x), lambda q: gen(lambda a: lam(a, lambda z: lam(arr(s, a), lambda k:
            at(q, a, z, lam(x, lambda y: call(k, call(j, y)))))))))))
    compare("option step", at(step, s, identity(s), r, p), p, family(s),
            {"p": family(s), "r": arr(s, family(s))}, {"S"})


def control(joint):
    op, _, v, make, _, dec = readers(joint, terms_only=True)
    u = op(v)
    e = long(call(make, p), v, {"p": u})
    d = long(call(dec, h), u, {"h": v})
    t = Views(u, v, e, d)
    ensure(t.stats["pending"] > 0 and t.replace()["lost"] == 5, "reader control")
    print("Joint" if joint else "Binary", "matches", dict(t.stats))


if __name__ == "__main__":
    option()
    control(True)
    control(False)
    for marked in (False, True):
        for shared in (False, True):
            run(shared, marked)
    print("checks", f.checks, "cached contractions", f.steps)
