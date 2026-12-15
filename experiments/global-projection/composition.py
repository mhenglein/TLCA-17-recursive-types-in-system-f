"""An ordinary delayed traversal with origins on public term references."""
from dataclasses import dataclass
from recurrence import N, W, iterates
from specialization import I, unit
from spines import (all_t, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)
from cps import Z

p, h, z = (("v", name) for name in ("p", "h", "z"))


@dataclass(frozen=True)
class Closure:
    code: tuple
    env: dict
    public: tuple | None = None


class Visits:
    """Read public prefixes before substituting, retain the old type slot."""
    def __init__(self):
        self.assignments = []
        self.moves = []
        self.clock = 0
        self.steps = 0

    def open(self, u, stack):
        address, t, old = u.public
        scope = old.copy()
        j = 0
        for pos in range(len(stack)-1, -1, -1):
            if t[0] == "T":
                break
            a = stack[pos]
            if t[0] == "all":
                ensure(not isinstance(a, Closure), "type operand")
                scope[t[1]] = len(self.assignments)
                self.assignments.append((address, self.clock, a))
            else:
                ensure(isinstance(a, Closure) and not a.public, "term operand")
                stack[pos] = Closure(a.code, a.env, (address+(j,), t[1], scope.copy()))
                j += 1
            t = t[2]
        ensure(t[0] == "T", "incomplete public prefix")
        origin = scope[t[1]]
        above = self.assignments[origin][0]
        ensure(address[:len(above)] == above, "slot ancestry")
        self.moves.append((self.clock, origin, len(address)-len(above), address))

    def wh(self, u, stack):
        def inst(t, env):
            if t[0] == "T":
                return env.get(t[1], t)
            if t[0] == "arr":
                return arr(inst(t[1], env), inst(t[2], env))
            return ("all", t[1], inst(t[2], env | {t[1]: ("T", t[1])}))

        while self.steps < 50000:
            self.steps += 1
            t, env = u.code, u.env
            if u.public:
                self.open(u, stack)
            match t[0]:
                case "app":
                    stack.append(Closure(t[2], env))
                    u = Closure(t[1], env)
                case "at":
                    stack.append(inst(t[2], env))
                    u = Closure(t[1], env)
                case "lam" | "gen":
                    a = stack.pop()
                    ensure((t[0] == "lam") == isinstance(a, Closure), "sort")
                    u = Closure(t[-1], env | {t[1]: a})
                case "v":
                    if t[1] not in env:
                        return t, list(reversed(stack))
                    u = env[t[1]]
        raise TimeoutError("head traversal UNKNOWN")

    def expose(self, u, typ, external, stop=None):
        if stop is not None and self.clock == stop:
            return
        stack = []
        while typ[0] != "T":
            if typ[0] == "all":
                a = ("T", next(f.ids))
                stack.append((a, None))
                typ = f.sub(typ[2], typ[1], a)
            else:
                x = ("v", next(f.ids))
                stack.append((Closure(x, {}), typ[1]))
                typ = typ[2]
        hd, args = self.wh(u, [v for v, _ in reversed(stack)])
        ensure(hd == external and len(args) == len(stack), ("head", hd, external))
        self.clock += 1
        for arg, (item, ty) in zip(args, stack):
            if ty is None:
                ensure(arg == item, "bare operand")
            else:
                self.expose(arg, ty, item.code, stop)

    def start(self, body, interface, sender):
        return Closure(body, {"h": Closure(sender, {}, ((), interface, {}))})


def repeated():
    number = all_t(lambda a: arr(arr(a, a), a, a))
    run = all_t(lambda b: arr(number, arr(b, b), b, b))
    target = all_t(lambda a: arr(run, arr(a, a), a, a))
    wrap = lam(number, lambda v: gen(lambda a:
        lam(run, lambda r: lam(arr(a, a), lambda g: lam(a, lambda x:
            at(r, a, gen(lambda c: lam(arr(c, c), lambda l: lam(c, lambda y:
                at(v, c, lam(c, lambda i: call(l, i)), y)))),
               lam(a, lambda y: call(g, y)), x))))))
    invoke = gen(lambda b: lam(number, lambda v:
        lam(arr(b, b), lambda g: lam(b, lambda x:
            at(v, b, lam(b, lambda y: call(g, y)), x)))))
    body = gen(lambda a: lam(arr(a, a), lambda g: lam(a, lambda x:
        at(h, a, invoke, lam(a, lambda y: call(g, y)), x))))
    sender = call(wrap, p)
    compare("three transfers", f.sub(body, "h", sender), p, number, {"p": number})
    vis = Visits()
    vis.expose(vis.start(body, target, sender), number, p)
    ensure(len(vis.assignments) == 3, vis.assignments)
    for clock, par in enumerate((0, 1, 0, 1)):
        edges = [(i, dist % 2) for c, i, dist, _ in vis.moves if clock == c]
        order = (0, 1, 2) if par == 0 else (2, 1, 0)
        ensure(edges == [(i, par) for i in order], (clock, edges))
    print("surface distances", [d for _, _, d, _ in vis.moves])

    compound = arr(I, I)
    for n in (1, 2, 5, 12):
        def step(g, x):
            for _ in range(n):
                x = call(g, x)
            return x
        numeral = gen(lambda t: lam(arr(t, t), lambda g: lam(t, lambda x: step(g, x))))
        tx = call(wrap, numeral)
        req = call(at(body, compound, identity(compound), const(I, z)), unit)
        compare("pending suffix " + str(n), f.sub(req, "h", tx), z, I, {"z": I})
        vis = Visits()
        hd, stack = vis.wh(vis.start(req, target, tx), [])
        ensure(hd == z and not stack, "suffix")
        ensure(len(vis.assignments) == 3 and
               all(w == compound for _, _, w in vis.assignments), "fixed operands")
        for i in range(3):
            ds = [d for _, j, d, _ in vis.moves if i == j]
            ensure(ds == [0]+[1, 2]*n+[1], (i, ds))
        print("same three executions, visits", n, len(vis.moves))


def coalgebra():
    for n in (2, 4, 8, 12):
        ts = [N]
        for _ in range(n):
            ts.append(Z(ts[-1]))
        tx, run = iterates(n, ts)
        vis = Visits()
        vis.expose(vis.start(run(h), N, tx), ts[-1], p, stop=2*n)
        mixed = []
        for i, (_, _, w) in enumerate(vis.assignments):
            ds = [(c, d) for c, j, d, _ in vis.moves if i == j and d > 0]
            if len({d % 2 for _, d in ds}) == 2:
                mixed.append((i, ds))
                ensure(w == W, "original state")
        ensure(len(mixed) == 1, mixed)
        ensure([c for c, d in mixed[0][1] if not d % 2] == list(range(0, 2*n, 2)),
               mixed)
        print("coalgebra", n, "mixed execution", mixed, "steps", vis.steps)


if __name__ == "__main__":
    repeated()
    coalgebra()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
