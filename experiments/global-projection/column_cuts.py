"""Test the word and both incidence laws on actual open identities. Python 3.11+."""
from collections import Counter
from dataclasses import dataclass

from cps import Z, lift
from dependence import distinct, small
from specialization import pure
from spines import (Bool, H, O, P, alg, all_t, alpha, arr, at, call, compare,
                    ensure, f, gen, identity, lam, lift as h_lift, long, readers)


def prefix(a, b):
    return a == b[:len(a)]


def tree(t, path=()):
    keys, children = [], []
    while t[0] != "T":
        op, arg, t = t
        if op == "all":
            keys.append(arg)
        else:
            children.append(arg)
    yield path, (keys, children)
    for i, child in enumerate(children):
        yield from tree(child, path+(i,))


def words(t):
    """Direct enumeration of all chains, including vacuous groups."""
    groups = []
    for addr, (keys, children) in tree(distinct(t)):
        vs = [set(f.free(u)) for u in children]
        todo = set(keys)
        while todo:
            part = {todo.pop()}
            uses = set()
            while True:
                uses.update(*(s for s in vs if s & part))
                if not uses & todo:
                    break
                part.update(uses & todo)
                todo.difference_update(part)
            exits = [addr+(i,) for i, s in enumerate(vs) if s & part]
            groups.append((part, uses, addr, exits))
    height, chains = {}, {}
    for i in reversed(range(len(groups))):
        part, _, _, exits = groups[i]
        height[i] = 1 + max((h for j, h in height.items()
                             if groups[j][1] & part), default=0)
        more = [j for j in chains if any(prefix(a, groups[j][2]) for a in exits)]
        chains[i] = [(height[i],)] + [w+(height[i],) for j in more for w in chains[j]]
    return max((w for branch in chains.values() for w in branch), default=())


def types():
    stats = Counter()
    for n in range(2, 11):
        for t in small(n):
            w = words(t)
            ensure(words(Z(t)) == w+(1,), ("new minimum", t))
            ensure(words(H(t)) >= w+(1, 2), ("H lower bound", t))
            ensure(words(P(t)) == w, ("reader", t))
            stats[w] += 1
    print("closed types", sum(stats.values()), "words", sorted(stats.items()))


@dataclass
class Term:
    code: tuple
    env: dict
    owner: int
    gate: int | None = None


@dataclass
class Tag:
    value: tuple
    transfers: tuple = ()


@dataclass
class Frame:
    item: Term | Tag
    sender: int
    public: bool = False


def operand(t, env):
    if t[0] == "T":
        return env.get(t[1], Tag(t))
    if t[0] == "arr":
        return Tag(arr(operand(t[1], env).value, operand(t[2], env).value))
    _, x, u = t
    return Tag(("all", x, operand(u, env | {x: Tag(("T", x))}).value))


class Trace:
    """One public opening per use. Distinguish repeated uses by their visit."""
    def __init__(self, u, v, send, read):
        self.gates = [(None, distinct(v), {})]
        self.gate_types = [v]
        self.tags = {}
        self.residual = []
        self.types, self.ctx = set(), {"p": u, "b": O}
        self.visits = []    # external address, parent gate
        self.moves = []     # visit, supplying party
        self.paths = {}     # external variable -> transfer sequence
        self.source = dict(tree(distinct(u)))
        self.steps = 0
        self.cross = Counter()
        self.expose(Term(read, {"h": Term(send, {}, 0, 0)}, 1), u, ("v", "p"), ())

    def open(self, ref, stack, a):
        i = len(self.visits)
        self.visits.append((a, ref.gate))
        _, typ, env = self.gates[ref.gate]
        scope = env.copy()
        for j in range(len(stack)-1, -1, -1):
            if typ[0] == "T":
                break
            frame = stack[j]
            ensure(not frame.public and ref.owner != frame.sender, "public ownership")
            frame.public = True
            if typ[0] == "all":
                k = len(self.moves)
                scope[typ[1]] = k
                self.tags[k] = frame.item
                self.moves.append((i, frame.sender))
                item = frame.item
                frame.item = Tag(item.value, item.transfers+(k,))
            else:
                arg = frame.item
                ensure(arg.gate is None, "argument already marked")
                arg.gate = len(self.gates)
                self.gates.append((i, typ[1], scope.copy()))
                old = {x: self.tags[k] for x, k in scope.items()}
                self.gate_types.append(operand(typ[1], old).value)
            typ = typ[2]
        ensure(typ[0] == "T", "incomplete spine")

    def head(self, closure, stack, a):
        while self.steps < 50000:
            self.steps += 1
            t, env, owner = closure.code, closure.env, closure.owner
            if closure.gate is not None:
                self.open(closure, stack, a)
            if t[0] == "v":
                if t[1] not in env:
                    return t, stack[::-1]
                closure = env[t[1]]
            elif t[0] in ("at", "app"):
                item = operand(t[2], env) if t[0] == "at" else Term(t[2], env, owner)
                stack.append(Frame(item, owner))
                closure = Term(t[1], env, owner)
            else:
                frame = stack.pop()
                ensure((owner != frame.sender) == frame.public, ("private crossing", a))
                ensure((t[0] == "gen") == isinstance(frame.item, Tag), "sort")
                self.cross[frame.public] += 1
                closure = Term(t[-1], env | {t[1]: frame.item}, owner)
        raise TimeoutError("head traversal UNKNOWN")

    def expose(self, closure, typ, external, a):
        side = 1-len(a) % 2
        params = []
        while typ[0] != "T":
            if typ[0] == "all":
                x = ("T", next(f.ids))
                self.types.add(x[1])
                params.append((Tag(x), None))
                typ = f.sub(typ[2], typ[1], x)
            else:
                x = ("v", next(f.ids))
                self.ctx[x[1]] = typ[1]
                params.append((Term(x, {}, side), typ[1]))
                typ = typ[2]
        name, result = self.head(closure, [Frame(v, side) for v, _ in params[::-1]], a)
        ensure(name == external and len(result) == len(params), ("head", a, name))
        slots = iter(self.source[a][0])
        child = 0
        for (given, ty), frame in zip(params, result):
            ensure(frame.sender != side and not frame.public, "exterior owner")
            if ty is None:
                ensure(frame.item.value == given.value, "actual type")
                path = frame.item.transfers
                ensure(len(path) % 2 == 1 and all(
                    self.moves[j][1] == (side+i) % 2 and self.visits[self.moves[j][0]][0] == a
                    for i, j in enumerate(path)), ("alternation", a, path))
                self.paths[next(slots)] = path
            else:
                self.residual.append((a+(child,), frame.item, ty, given.code))
                self.expose(frame.item, ty, given.code, a+(child,))
                child += 1

    def replace(self):
        # Residual terms before unrolling. Deliberately test the wrong
        # replacement for shared bindings as well.
        result = Counter()
        for a, supplied, ty, expected in self.residual:
            past = {k for b, k in self.visits if prefix(b, a[:-1])}
            later = {k for b, k in self.visits if prefix(a, b)}
            ctx = self.ctx.copy()
            used = set()

            def unfold(ref):
                if isinstance(ref, Tag):
                    return ref.value
                if ref.gate in past:
                    x = ("v", next(f.ids))
                    ctx[x[1]] = self.gate_types[ref.gate]
                    used.add(ref.gate)
                    return x
                t = ref.code
                for x in f.free(t):
                    if x in ref.env:
                        t = f.sub(t, x, unfold(ref.env[x]))
                return t

            raw = unfold(supplied)
            ensure(alpha(f.infer(raw, self.types, ctx)) == alpha(ty), "typed residue")
            ok = f.nf(raw) == expected
            ensure(past & later or ok, ("lost argument", a))
            result["shared" if past & later else "marked" if used else "clean"] += 1
            result["lost"] += not ok
        return dict(result)

    separated = False

    def components(self, a, first=0, frontier=False):
        def here(i):
            if i is None:
                return False
            b = self.visits[i][0]
            return first <= len(b) and prefix(b, a)

        block = {x: x for x, (i, _) in enumerate(self.moves) if here(i)}

        def root(i):
            while block[i] != i:
                i = block[i]
            return i

        def join(items):
            if items:
                for x in items[1:]:
                    block[root(x)] = root(items[0])

        # Duplicate domains lazily. The unentered copies for unused indices
        # still contain the old names, so keep their old links in both tests.
        # With an explicit expansion, drop exactly the consumed gates.
        consumed = set()
        if frontier and self.separated:
            consumed = {k for i, (_, k) in enumerate(self.visits) if here(i)}
        for k, (i, typ, scope) in enumerate(self.gates):
            if here(i) and k not in consumed:
                join([scope[x] for x in f.free(typ) if scope[x] in block])
        if frontier:
            # Each later transfer has one frontier copy. All transfers beneath
            # that visit share the copy, including when it has no free slots.
            for k, (i, _) in enumerate(self.moves):
                b = self.visits[i][0]
                if not prefix(a, b) or here(i):
                    continue
                j = i
                while True:
                    h, typ, scope = self.gates[self.visits[j][1]]
                    if h is None or here(h):
                        break
                    j = h
                key = ("copy", j)
                block.setdefault(key, key)
                block[k] = k
                join([key, k] + [scope[x] for x in f.free(typ)])
        return {x: root(x) for x in block}

    def balance(self, x, groups):
        out = Counter()
        for j, k in enumerate(self.paths[x]):
            out[groups[k]] += (-1)**j
        return out

    def audit(self):
        first, second = 0, 0
        for a, (keys, children) in self.source.items():
            for i, child in enumerate(children):
                free = f.free(child)
                for start in range(len(a)+1):
                    blocks = self.components(a, start)
                    counts = [self.balance(x, blocks) for x in free
                              if self.paths[x][0] in blocks]
                    for row in counts[1:]:
                        ensure(row == counts[0], ("segment", a, start, row, counts))
                        first += 1
                for x in free & set(keys):
                    for b, (ys, _) in self.source.items():
                        if not ys or not prefix(a+(i,), b):
                            continue
                        blocks = self.components(a, frontier=True)
                        for y in ys:
                            left, right = self.balance(x, blocks), self.balance(y, blocks)
                            ensure(left == right, ("frontier", a, b, left, right))
                            second += 1
        return first, second


p, h = ("v", "p"), ("v", "h")


def check(name, u, v, sender, observer):
    send = long(sender, v, {"p": u, "b": O})
    read = long(observer, u, {"h": v, "b": O})
    compare(name, f.sub(read, "h", send), p, u, {"p": u, "b": O})
    ensure(words(u) <= words(v), (name, words(u), words(v)))
    trace = Trace(u, v, send, read)
    print(name, words(u), "<=", words(v), "visits", len(trace.visits),
          "private/public binders", trace.cross[False], trace.cross[True],
          "comparisons", trace.audit(), "residuals", trace.replace())
    return trace


def layers(n, check=check):
    types = [O]
    for _ in range(n+1):
        types.append(Z(types[-1]))
    u = types[n]
    v = all_t(lambda a: arr(arr(O, a), arr(Z(a), a), a))

    def loop(i, a, l, k, x):
        if not i:
            return call(l, x)
        m = lam(types[i-1], lambda y: loop(i-1, a, l, k, y))
        return call(k, lift(types[i-1], a, m, x))

    send = gen(lambda a: lam(arr(O, a), lambda l:
        lam(arr(Z(a), a), lambda k: loop(n, a, l, k, p))))
    base = identity(O)
    step = lam(types[1], lambda q: at(q, O, identity(O)))
    for j in range(n):
        base = lam(O, lambda x: pure(types[j], call(base, x)))
        step = lam(types[j+2], lambda q: lift(types[j+1], types[j], step, q))
    check("Z^"+str(n), u, v, send, at(h, u, base, step))


def repeat(check=check):
    handler = lambda a: all_t(lambda y: arr(y, a))
    source = all_t(lambda a: arr(handler(a), a))
    r = lambda a: all_t(lambda t: arr(t, handler(a), Bool, a))
    public = all_t(lambda a: arr(r(a), a))
    b = ("v", "b")
    send = gen(lambda a: lam(r(a), lambda run:
        at(p, a, gen(lambda y: lam(y, lambda x:
            at(run, y, x, gen(lambda c: lam(c, lambda w:
                at(run, c, w, at(b, handler(a)), f.false))), f.true))))))
    read = gen(lambda a: lam(handler(a), lambda k:
        at(h, a, gen(lambda t: lam(t, lambda x: lam(handler(a), lambda m:
            lam(Bool, lambda w: at(w, a, at(m, t, x), at(k, t, x)))))))))
    log = check("repeated direction", source, public, send, read)
    ensure(sorted(map(len, log.paths.values())) == [1, 3], "two positive, one negative")


def nested(check=check):
    k = lambda a: all_t(lambda y: arr(arr(y, a), y, a))
    s = all_t(lambda a: arr(k(a), a))
    r = all_t(lambda b: arr(s, k(b), b))
    t = all_t(lambda a: arr(r, k(a), a))
    enc = lam(s, lambda z: gen(lambda a: lam(r, lambda run:
        lam(k(a), lambda g: at(run, a, z, g)))))
    run = gen(lambda a: lam(s, lambda z: lam(k(a), lambda g: at(z, a, g))))
    dec = lam(t, lambda z: gen(lambda a: lam(k(a), lambda g: at(z, a, run, g))))
    log = check("nested directions", Z(s), Z(t), lift(s, t, enc, p), lift(t, s, dec, h))
    ensure(sorted(map(len, log.paths.values())) == [1, 3, 3], "nested signs")


def delayed(split, check=check):
    # An actual earlier reference is entered with a further type application
    # waiting. Its second use is beyond the cut exposing the outside variable.
    k = lambda a: all_t(lambda y: arr(y, a))
    m = lambda a: all_t(lambda t: arr(arr(t, t, a), *([t] * (1+split)), a))
    source = all_t(lambda a: arr(k(a), a))
    public = all_t(lambda a: arr(m(a), k(a), a))

    def send(a, run, arg):
        w = Z(k(a))
        def relay(left, right):
            body = gen(lambda y: lam(y, lambda x: at(right, a,
                lam(k(a), lambda r: at(r, y, x)))))
            return at(left, a, lam(k(a), lambda _: at(p, a, body)))
        box = pure(k(a), arg)
        return at(run, w, lam(w, lambda l: lam(w, lambda r: relay(l, r))),
                  *([box]*(1+split)))

    def reader(a, x):
        def inner(t, combine, y):
            return lam(t, lambda z: call(combine, y, z)) if split else call(combine, y, y)
        g = gen(lambda t: lam(arr(t, t, a), lambda c: lam(t, lambda y: inner(t, c, y))))
        return at(h, a, g, x)

    left = gen(lambda a: lam(m(a), lambda run: lam(k(a), lambda x: send(a, run, x))))
    right = gen(lambda a: lam(k(a), lambda x: reader(a, x)))
    log = check("two entries" if split else "shared entry", source, public, left, right)
    ensure(bool(log.replace()["lost"]) != split, "unrolling is necessary")


def bodies():
    """Check the source steps and Z(S) <= H(S) at a genuinely free carrier."""
    s, r = ("T", "S"), ("v", "r")
    for body, action, label in [(Z, lift, "Z"), (H, h_lift, "H")]:
        step = gen(lambda x: lam(arr(x, s), lambda j:
            lam(arr(x, body(s)), lambda _: lam(body(x), lambda q: action(x, s, j, q)))))
        result = at(step, s, identity(s), r, p)
        compare(label+" full step", result, p, body(s),
                {"r": arr(s, body(s)), "p": body(s)}, {"S"})

    b = ("v", "b")
    unit, star = all_t(lambda x: arr(x, x)), gen(identity)
    send = gen(lambda a: lam(alg(s, a), lambda k:
        at(p, a, lam(s, lambda t: at(k, unit, lam(unit, lambda _: t),
            lam(unit, lambda _: at(b, a)), gen(lambda y: lam(y, lambda _: star)))))))
    read = gen(lambda a: lam(arr(s, a), lambda f0:
        at(h, a, gen(lambda x: lam(arr(x, s), lambda j: lam(arr(x, a), lambda _:
            lam(P(x), lambda q: call(f0, call(j, at(q, unit, star))))))))))
    ensure(alpha(f.infer(send, {"S"}, {"p": Z(s), "b": O})) == alpha(H(s)), "Z into H")
    ensure(alpha(f.infer(read, {"S"}, {"h": H(s)})) == alpha(Z(s)), "back to Z")
    compare("Z into H", f.sub(read, "h", send), p, Z(s), {"p": Z(s), "b": O}, {"S"})


def controls():
    for joint in (True, False):
        fun, alg, v, make, it, dec = readers(joint, terms_only=True)
        u = fun(v)
        label = "Joint" if joint else "Binary"
        check(label, u, v, call(make, p), call(dec, h))
        y, k = ("T", "Y"), ("v", "k")
        run = at(it, y, k)
        compare(label+" iteration", call(run, call(make, p)), at(k, v, run, p),
                y, {"p": u, "k": alg(y)}, {"Y"})


if __name__ == "__main__":
    for n in (0, 1, 2, 4, 8):
        layers(n)
    repeat()
    nested()
    delayed(False)
    delayed(True)
    controls()
    bodies()
    types()
    print("checks", f.checks, "cached contractions", f.steps)
