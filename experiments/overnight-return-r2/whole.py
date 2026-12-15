"""Test both uses of a return, including a replacement at the full payload type."""
from functools import cache

import activations as a
import levels
import parents as b
import power as p
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, pack, sf, two)
from parents import result, promote
from paths import Gate, same, spine, ty


@cache
def opt(t):
    return p.option(result(t))


@cache
def star(t):
    if t[0] == "T":
        return t
    if t[0] == "arr":
        return arr(star(t[1]), star(t[2]))
    x = ("T", t[1])
    return ("all", t[1], arr(opt(x), p.witness(x), star(t[2])))


def translate(t, env=None):
    if env is None:
        env = {}
    op = t[0]
    if op == "v":
        return t
    if op == "app":
        return call(translate(t[1], env), translate(t[2], env))
    if op == "lam":
        return ("lam", t[1], star(t[2]), translate(t[3], env))
    if op == "gen":
        x = ("T", t[1])
        return ("gen", t[1], two(opt(x), p.witness(x), lambda n, m:
            translate(t[2], {**env, x: (n, m)})))
    ensure(op == "at", "term")
    x = star(t[2])
    args = env[x] if x[0] == "T" else (p.nothing(result(x)), p.nil(x))
    return at(translate(t[1], env), x, *args)


def inject(t):
    return lam(t, lambda x: gen(lambda r: lam(arr(t, r), lambda k: call(k, x))))


def extract(t):
    return lam(result(t), lambda v: at(v, t, identity(t)))


def handler(t, run):
    return gen(lambda z: two(opt(z), p.witness(z), lambda n, m:
        lam(arr(z, t), lambda j: run(z, n, m, j))))


def decode(d, y, z, h):
    return at(call(d, z), y, p.nothing(result(y)), p.nil(y), h)


def pair():
    # Two genuine layers. As in power_control, the base and target differ.
    first = G(I)
    middle = G(first)
    last = levels.target
    _, e, d = levels.pair(3)
    upper = gen(lambda x: lam(arr(x, middle), lambda j: call(e, pack(middle, x, j))))
    lower = gen(lambda x: lam(arr(x, first), lambda j: pack(first, x, j)))
    ops = tuple(translate(op) for op in (lower, identity(middle), upper, d))
    for op, src, dst in ((ops[0], first, middle), (ops[2], middle, last)):
        p.closed(op, star(all_t(lambda x: arr(arr(x, src), dst))))
    p.closed(ops[1], star(arr(middle, middle)))
    p.closed(ops[3], star(arr(last, G(middle))))
    return ops, first[2][1][1], levels.action(("T", last[1]))[1]


def make():
    (lower, dl, upper, du), src, dst = pair()
    u, mid, last = star(G(I)), star(G(G(I))), star(levels.target)
    v, w = result(u), result(last)
    i, l = inject(u), extract(u)
    v0 = call(i, translate(pack(I, sf.O, lam(sf.O, lambda o: at(o, I)))))
    build, r, rho, encode, read = programs(u, mid, last, lower, dl, upper, du, v0, False)
    p.closed(encode, arr(v, mid))
    p.closed(read, arr(mid, v))
    p.closed(r, all_t(lambda y: arr(p.step(v, y), w, y)))
    z = free(v)
    check("whole child", v, call(read, call(encode, z)), z)
    check("no pair eta", v, call(i, call(l, z)), z, False)
    return u, v, w, src, dst, build, r, rho, v0


def programs(u, mid, last, lower, dl, upper, du, v0, shared):
    v, w = result(u), result(last)
    i, l = inject(u), extract(u)
    encode = lam(v, lambda z: at(lower, v,
        p.some(result(v), call(promote(u, v, i), z)), p.nil(v), l))
    read = lam(mid, lambda t: decode(dl, v, t, handler(u, lambda x, n, m, j:
        at(n, v, promote(x, u, j), v0))))

    def observe(y, g, term):
        seed = at(g, sf.O, lam(sf.O, lambda o: at(o, v)),
                  lam(sf.O, lambda o: at(o, y)), pack(sf.O, sf.O, identity(sf.O)))
        h = handler(mid, lambda x, n, m, j: at(m, y,
            p.lift_step(x, y, g, compose(x, read, j)), seed))
        return at(term, y, lam(last, lambda t: decode(du, y, t, h)))

    r = gen(lambda y: two(p.step(v, y), w, lambda g, t: observe(y, g, t)))
    rho = r if shared else free(all_t(lambda y: arr(p.step(v, y), v, y)))

    def build(z0, into, back, q):
        m = gen(lambda y: lam(p.step(z0, y), lambda h: const(y,
            at(h, v, into, at(rho, y, p.lift_step(v, y, h, into)), q))))
        node = at(upper, z0, p.nothing(result(z0)), m, compose(z0, encode, back))
        return call(inject(last), node)

    return build, r, rho, encode, read


def conditional():
    # A single abstract carrier. Use the stated open hypothesis once on
    # the recursor head, once on the resulting first map, nowhere inside nf.
    u, x, y, z = atom(), atom(), atom(), atom()
    v = result(u)

    def clients(t):
        return all_t(lambda k: arr(opt(k), p.witness(k), arr(k, u), t))

    e = free(clients(u))
    d = free(arr(u, all_t(lambda t: arr(opt(t), p.witness(t), clients(t), t))))
    v0 = call(inject(u), at(e, sf.O, p.nothing(result(sf.O)), p.nil(sf.O),
                              lam(sf.O, lambda o: at(o, u))))
    build, r, rho, put, get = programs(u, u, u, e, d, e, d, v0, True)
    ensure(r == rho and same(ty(r), all_t(lambda k: arr(p.step(v, k), v, k))), "own R")

    def once(t):
        head, taken = spine(sf.head(t))
        ensure(head == d and [k for k, _ in taken] == ["app", "at", "app", "app", "app"],
               "open decoder head")
        head, made = spine(sf.head(taken[0][1]))
        ensure(head == e and [k for k, _ in made] == ["at", "app", "app", "app"],
               "open encoder head")
        ensure(same(sf.nf(taken[2][1]), sf.nf(p.nothing(result(taken[1][1])))), "none")
        ensure(same(sf.nf(taken[3][1]), sf.nf(p.nil(taken[1][1]))), "nil")
        rhs = at(taken[4][1], *(a0 for _, a0 in made))
        ensure(same(ty(t), ty(rhs)), "law at the same type")
        return rhs

    q, g, h = free(G(v)), free(p.step(v, y)), free(v)
    j, s = free(arr(x, v)), free(H(v, y))
    for name, target, into, back in (("open", z, free(arr(v, z)), free(arr(z, v))),
                                     ("identity", v, identity(v), identity(v))):
        tag = "conditional " + name
        code = build(target, into, back, q)
        ensure(same(ty(code), v), "same carrier constructor")
        repeated = compose(v, get, compose(v, put, compose(v, back, into)))
        after = once(at(r, y, g, code))
        check(tag + " exposed", y, after, at(g, v, repeated,
              at(r, y, p.lift_step(v, y, g, repeated)), q))
        check(tag + " first map", v, once(call(repeated, h)), call(back, call(into, h)))
        end = compose(v, back, into)
        final = at(g, v, end, at(r, y, p.lift_step(v, y, g, end)), q)
        check(tag + " same recursive call", y, final,
              at(g, v, identity(v), at(r, y, g), q), name == "identity")
        step = gen(lambda k: two(arr(k, v), arr(k, G(v)), lambda f, _:
            lam(G(k), lambda packet: a.mapped(k, v, f, packet))))
        value = build(target, into, back, pack(v, x, j))
        reply = at(once(at(r, G(v), step, value)), y, s)
        check(tag + " same index", y, reply, at(s, x, compose(x, repeated, j)))

def replace_cases(u, v, w, build, r, rho, v0):
    x, y, z = atom(), atom(), atom()
    g, q, j, s = free(p.step(v, y)), free(G(v)), free(arr(x, v)), free(H(v, y))
    for name, target, into, back, works in (
            ("open", z, free(arr(v, z)), free(arr(z, v)), False),
            ("whole", v, identity(v), identity(v), True),
            ("larger", result(v), inject(v), extract(v), True),
            ("reset", I, const(v, a.unit), const(I, v0), False),
            ("two projections", u, extract(u), inject(u), False)):
        code = build(target, into, back, q)
        ensure(same(ty(code), w), "code type")
        end = compose(v, back, into)
        got = at(r, y, g, code)
        check(name + " replacement", y, got,
              at(g, v, end, at(rho, y, p.lift_step(v, y, g, end)), q))
        check(name + " law", y, got, at(g, v, identity(v), at(rho, y, g), q), works)
        reply = at(b.observer(v, r, build(target, into, back, pack(v, x, j))), y, s)
        check(name + " free map", y, reply, at(s, x, j), works)


def change_m(shape, value, key, psi):
    if shape[0] == "T":
        return value
    if shape[0] == "arr":
        return lam(shape[1], lambda z: change_m(shape[2], call(value,
            change_m(shape[1], z, key, psi)), key, psi))
    if shape[1] == key:
        # Exactly M(Z) = ∀Y.K(Z,Y)→Y→Y.
        z = shape[2][1][2][1][2]
        ensure(same(shape, p.witness(z)), "method")
        return gen(lambda y: lam(p.step(z, y), lambda g: at(value, y,
            p.lift_step(z, y, g, at(psi, z)))))
    return gen(lambda z: change_m(sf.sub(shape[2], shape[1], z), at(value, z), key, psi))


def markers(u, v, w, src, dst, build, r, rho):
    x, y = atom(), atom()
    q, g, j, s = free(G(v)), free(p.step(v, y)), free(arr(x, v)), free(H(v, y))
    probe = free(all_t(lambda z: arr(z, z)))
    site, local = (result(("T", key))[1] for key in (dst, src))
    top_m, bottom_m = (p.witness(("T", key))[1] for key in (dst, src))
    node = build(v, identity(v), identity(v), q)
    encoded = build(v, identity(v), identity(v), pack(v, x, j))
    for mode in ("operand", "input", "method"):
        if mode == "method":
            def mark(t):
                return change_m(w, t, top_m, probe)

            op = lam(u, lambda t: change_m(u, t, bottom_m, probe))
            effect = compose(v, promote(u, u, op), at(probe, v))
        else:
            access = probe if mode == "input" else None

            def mark(t):
                return b.marked(w, t, {site}, probe=access)

            op = lam(u, lambda t: b.marked(u, t, {local}, probe=access))
            into = promote(u, v, inject(u))
            back = promote(v, u, compose(v, op, extract(u)))
            middle = lam(result(v), lambda z:
                b.marked(result(v), z, {result(v)[1]}, probe=access))
            effect = compose(v, back, compose(v, middle, into))

        actual = at(r, y, g, mark(node))
        adjusted = at(rho, y, p.lift_step(v, y, g, effect))
        check(mode + " step", y, actual, at(g, v, effect, adjusted, q))
        check(mode + " omit step change", y, actual, at(g, v, effect, at(rho, y, g), q), False)
        answer = at(b.observer(v, r, mark(encoded)), y, s)
        check(mode + " map", y, answer, at(s, x, compose(x, effect, j)))
        check(mode + " inner only", y, answer, at(s, x, compose(x, promote(u, u, op), j)), False)
        if mode == "operand":
            wrong = lam(v, lambda z: b.marked(v, z, {v[1], local}))
            check("whole parent cannot be U", y, answer, at(s, x, compose(x, wrong, j)), False)
        else:
            # In the open full step, demand only the first argument.
            who, args = spine(sf.head(actual))
            ensure(who == g, "free step")
            value, a0 = free(v), atom()
            k = free(arr(u, a0))
            who, args = spine(sf.head(at(call(args[1][1], value), a0, k)))
            if mode == "method":
                ensure(who == probe and same(args[0][1], v), "method first stops at V")
                check("all of free value", v, args[1][1], value)
            else:
                ensure(who == value, "the input probe is later")
                h = free(u)
                who, args = spine(sf.head(call(args[1][1], h)))
                ensure(who == k, "callback before input probe")
                z, shape = args[0][1], u
                while shape[0] != "T":
                    if shape[0] == "all":
                        var = atom()
                        z, shape = at(z, var), sf.sub(shape[2], shape[1], var)
                    else:
                        z, shape = call(z, free(shape[1])), shape[2]
                who, args = spine(sf.head(z))
                ensure(who == probe and same(args[0][1], v), "input first stops at V")
                check("whole injection", v, args[1][1], call(inject(u), h))


def trace(u, v, w, dst, build, r):
    site = result(("T", dst))[1]
    x, y = atom(), atom()
    j, s = free(arr(x, v)), free(H(v, y))
    tr = b.Returns()
    tr.fresh.update((x, y))
    node = build(v, identity(v), identity(v), pack(v, x, j))
    who, args = tr.head(at(b.observer(v, r, tr.seal(Gate(w, {}, 1), node)), y, s))
    ensure(who == s and tr.plain(tr.raw(args[0][1])) == x, "observer")
    tr.compare(tr.raw(args[1][1]), j)
    calls = [(q, ch) for q, ch in tr.histories if any(tr.tags[t][1] == site for t in ch)]
    (a0, (first,)), (b0, (second,)) = calls
    ensure(first != second and a0 != b0, "two sole transfers")
    earlier, given = (tr.locations[key].env[dst][2] for key in (first, second))
    ((z, (actual,)),) = [(q, ch) for q, ch in tr.histories
                         if any(tr.tags[t][1] == dst for t in ch)]
    ensure(given == actual and same(tr.plain(earlier), v), "V then Z")
    for t, parameter, output in ((first, u, a0), (second, z, b0)):
        ((gate,),) = [path for typ, path in tr.carries if same(typ, arr(parameter, output))]
        ensure(gate.ty == arr(("T", dst), ("T", site)) and gate.env[site][2] == t,
               "one direct gate per callback")

    # Identity of a match, not equality of its types or terminal addresses.
    early = []
    after = []
    for name, branch, used in tr.saved:
        (method,) = [p0 for p0 in used if tr.tags[p0[0]][1] == dst and p0[0] != earlier]
        ensure(method[2].ty[0] == "arr" and method[2].ty[2] == ("T", dst), "method output")
        ensure(same(tr.plain(method[0]), v), "the complete prior choice")
        early.append(method)
        if name != a0:
            cut = branch[1][0]
            (origin,) = cut.route
            (item,) = [p0 for p0 in used if p0[0] == earlier]
            ensure(item[2].ty == ("T", dst) and item[2].env[site][2] == first, "answer input")
            ensure(item[2].lineage[1] == origin and same(tr.plain(ty(cut.var)), u),
                   "the earlier terminal on the unique route to U")
            after.append(item)
    ensure(len(early) == 22 and len(after) == 21, "all fresh choices")
    ensure(all(m is early[0] for m in early) and all(m is after[0] for m in after),
           "two actual matches")
    print("PASS 22 and 21 uses of two V returns, two direct gates,",
          tr.counts["projections"], "earlier projections")


if __name__ == "__main__":
    conditional()
    u, v, w, src, dst, build, r, rho, v0 = make()
    replace_cases(u, v, w, build, r, rho, v0)
    markers(u, v, w, src, dst, build, r, rho)
    trace(u, v, w, dst, build, r)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
