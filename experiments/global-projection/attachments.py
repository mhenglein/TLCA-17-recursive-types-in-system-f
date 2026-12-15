"""Open tests of selective extra arguments in notes/global-attachments.md."""
from anchored import anchored
from composition import Visits
from cps import changed, layers
from dependence import distinct
from spines import (Bool, O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)

A, B = ("T", "A"), ("T", "B")
b, z, h = (("v", name) for name in ("b", "z", "h"))
default = lambda t: at(b, t)


def move():
    def family(a, extra):
        return all_t(lambda x: arr(arr(x, a), x, a) if extra else arr(x, a))

    for extra in (False, True):
        u = family(A, extra)
        t = all_t(lambda r: arr(family(r, extra), r))
        formed = lam(t, lambda v: at(v, A, z))

        def back(v):
            def invoke(x, y):
                return call(v, gen(lambda r: lam(family(r, extra), lambda k:
                    at(k, x, default(arr(x, r)), y) if extra else at(k, x, y))))
            return gen(lambda x: const(arr(x, A), lam(x, lambda y: invoke(x, y)))
                       if extra else lam(x, lambda y: invoke(x, y)))
        env = {"b": O, "z": u, "h": arr(t, A)}
        if extra:
            changed("dummy attachment", back(formed), z, u, env, {"A"})
        else:
            compare("terminal separated", back(formed), z, u, env, {"A"})
            changed("reverse order", f.sub(formed, "z", back(h)), h, arr(t, A), env, {"A"})
        ensure(anchored(lambda a: family(a, extra)) == int(extra), "before")
        ensure(anchored(lambda a: arr(t, a)) == 0, "after")


def insert(t, slots):
    if t[0] == "T":
        return t
    op, x, u = t
    if op == "all":
        return ("all", x, arr(*slots(x), insert(u, slots)))
    return arr(insert(x, slots), insert(u, slots))


def lams(ts, body, vs=()):
    if not ts:
        return body(vs)
    return lam(ts[0], lambda x: lams(ts[1:], body, vs+(x,)))


def translate(t, cols, env):
    def ty(a):
        return insert(a, lambda _: cols)

    def recur(x):
        return translate(x, cols, env)
    match t:
        case ("v", "b"):
            return default(ty(O))
        case ("v", _):
            return t
        case ("app", g, w):
            return call(recur(g), recur(w))
        case ("lam", x, a, w):
            return ("lam", x, ty(a), recur(w))
        case ("gen", x, w):
            return ("gen", x, lams(cols, lambda vs: translate(w, cols, env | {x: vs})))
        case ("at", g, a):
            vs = env[a[1]] if a[0] == "T" else tuple(default(c) for c in cols)
            return at(recur(g), ty(a), *vs)
    raise ValueError("term")


def adapter(t, value, inbound, slots, cols, bridges):
    # inbound means going from the selected interface to the uniform one.
    def only(x):
        return [cols[j] for j in slots.get(x, ())]

    def child(u, v, direction):
        return adapter(u, v, direction, slots, cols, bridges)

    if t[0] == "T":
        return value
    op, x, u = t
    if op == "arr":
        dom = insert(x, (lambda _: cols) if inbound else only)
        return lam(dom, lambda w: child(u, call(value, child(x, w, not inbound)), inbound))

    def at_binder(vs):
        js = slots.get(x, ())
        if inbound:
            given = [call(bridges[j], vs[j-1]) for j in js]
        else:
            known = dict(zip(js, vs))
            given = [known.get(j, default(ty)) for j, ty in enumerate(cols)]
        return child(u, at(value, ("T", x), *given), inbound)
    return ("gen", x, lams(cols if inbound else only(x), at_binder))


def closed_run(u, v, enc, dec, name, selected, path):
    # selected and path refer to binders of distinct(u), distinct(v).
    u, v = distinct(u), distinct(v)
    p = len(path)
    ensure(p % 2 == 1, "odd")
    cols = [("T", "B"+str(j)) for j in range(p+2)]
    maps = {j: ("v", "map"+str(j)) for j in range(1, p+2)}
    plans = {}
    for j, key in enumerate(path, 1):
        plans.setdefault(key, []).append(j)
    public = insert(v, lambda x: [cols[j] for j in plans.get(x, ())])
    # Y is inside a single domain, so its introduction is on the encoder.
    left, right = {selected: [0]}, {selected: [p+1]}
    source = insert(u, lambda x: [cols[0]] if x == selected else [])
    target = insert(u, lambda x: [cols[-1]] if x == selected else [])
    types = {c[1] for c in cols}
    common = {"b": O, "z": source, "h": public}
    env = common | {m[1]: arr(cols[j-1], cols[j]) for j, m in maps.items()}
    up = lambda a, x, plan: adapter(a, x, True, plan, cols, maps)
    down = lambda a, x, plan: adapter(a, x, False, plan, cols, maps)
    sender = down(v, call(translate(enc, cols, {}), up(u, z, left)), plans)
    reader = down(u, call(translate(dec, cols, {}), up(v, h, plans)), right)
    for side, term, ty in [(1, sender, public), (0, reader, target)]:
        local = common | {m[1]: env[m[1]] for j, m in maps.items() if j % 2 == side}
        ensure(alpha(f.infer(term, types, local)) == alpha(ty), name+" one side")
    both = f.sub(reader, "h", sender)

    def expected(a, k):
        def body(y, w, value):
            for j in range(1, p+2):
                w = call(maps[j], w)
            return at(k, y, w, value)
        return at(z, a, gen(lambda y: lam(cols[0], lambda w:
            lam(y, lambda t: body(y, w, t)))))
    want = gen(lambda a: lam(all_t(lambda y: arr(cols[-1], y, a)),
                              lambda k: expected(a, k)))
    compare(name+" before merging", both, want, target, env, types)
    for c in cols:
        both, target = f.sub(both, c[1], B), f.sub(target, c[1], B)
    for j in range(1, p+1):
        both = f.sub(both, maps[j][1], identity(B))
    env = {"b": O, "z": target}
    compare(name+" open identity", f.sub(both, maps[p+1][1], identity(B)), z, target,
            env, {"B"})
    changed(name+" drop last", f.sub(both, maps[p+1][1], const(B, default(B))),
            z, target, env, {"B"})


def copies(source, r, handler, outer):
    # Separate the two calls to run at the outer domain only.
    public = all_t(lambda a: arr(r(a), r(a), a))
    def encode(a, v, first, second):
        def at_y(y, x):
            again = gen(lambda c: lam(c, lambda w:
                at(second, c, w, default(handler(a)), f.false)))
            return at(first, y, x, again, f.true)
        return at(v, a, gen(lambda y: lam(y, lambda x: at_y(y, x))))
    enc = lam(source, lambda v: gen(lambda a: lam(r(a), lambda first:
        lam(r(a), lambda second: encode(a, v, first, second)))))
    def decode(a, v, k):
        def slot():
            return gen(lambda t: lam(t, lambda x: lam(handler(a), lambda m:
                lam(Bool, lambda w: at(w, a, at(m, t, x), at(k, t, x))))))
        return at(v, a, slot(), slot())
    dec = lam(public, lambda v: gen(lambda a: lam(handler(a), lambda k: decode(a, v, k))))
    sender, reader = call(enc, z), call(dec, h)
    compare("two visits", f.sub(reader, "h", sender), z, source, {"b": O, "z": source})
    trace = Visits()
    trace.expose(trace.start(reader, public, sender), source, z)
    addresses = [address for address, _, ty in trace.assignments
                 if ty == trace.assignments[1][2]]
    ensure(addresses == [(0,), (0, 1), (1,)], addresses)
    print("separate visits", addresses)
    x = distinct(public)[2]
    s, t, w = x[1][1], x[1][2][2][1][1], x[2][1][1]
    ensure(len({s, t, w}) == 3, "separate slots")
    closed_run(source, public, enc, dec, "separated", outer, [s, t, w])


def repeat():
    handler = lambda a: all_t(lambda y: arr(y, a))
    source = all_t(lambda a: arr(handler(a), a))
    r = lambda a: all_t(lambda t: arr(t, handler(a), Bool, a))
    public = all_t(lambda a: arr(r(a), a))
    enc = lam(source, lambda v: gen(lambda a: lam(r(a), lambda run:
        at(v, a, gen(lambda y: lam(y, lambda x:
            at(run, y, x, gen(lambda c: lam(c, lambda w:
                at(run, c, w, default(handler(a)), f.false))), f.true)))))))
    dec = lam(public, lambda v: gen(lambda a: lam(handler(a), lambda k:
        at(v, a, gen(lambda t: lam(t, lambda x: lam(handler(a), lambda m:
            lam(Bool, lambda w: at(w, a, at(m, t, x), at(k, t, x))))))))))
    sender, reader = call(enc, z), call(dec, h)
    compare("old repeated route", f.sub(reader, "h", sender), z,
            source, {"b": O, "z": source})
    log = Visits()
    log.expose(log.start(reader, public, sender), source, z)
    outer = distinct(source)[2][1][1]
    x = distinct(public)[2][1]
    s, t = x[1], x[2][2][1][1]
    addresses = [address for address, _, ty in log.assignments
                 if ty == log.assignments[1][2]]
    ensure(addresses == [(0,), (0, 1), (0,)], addresses)
    print("Y transfers", addresses)
    closed_run(source, public, enc, dec, "repeat", outer, [s, t, s])
    closed_run(source, source, identity(source), identity(source),
               "single", outer, [outer])
    copies(source, r, handler, outer)


def full_readers(joint):
    body, alg, carrier, make, iterate, decode = readers(joint, terms_only=True)
    name = ("Joint" if joint else "Binary")+" with witnesses"
    y, k, arg = ("T", "Y"), ("v", "k"), ("v", "witness")
    old = {"z": body(carrier), "k": alg(y)}
    star = lambda a: insert(a, lambda _: [B])
    new = {x: star(t) for x, t in old.items()} | {"b": O, "witness": B}
    tr = lambda t: translate(t, [B], {"Y": [arg]})
    made = call(make, z)
    compare(name+" recovery", tr(call(decode, made)), z, star(old["z"]), new, {"Y", "B"})
    run = at(iterate, y, k)
    compare(name+" iteration", tr(call(run, made)), tr(at(k, carrier, run, z)),
            y, new, {"Y", "B"})


if __name__ == "__main__":
    move()
    repeat()
    full_readers(True)
    full_readers(False)
    layers()
    print("checks", f.checks, "cached contractions", f.steps)
