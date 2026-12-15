"""Three split stages at one handler. A finite control for (52)-(54)."""
from functools import cache
import sys

import activations as a
import obstruction as o
import parents as b
import power as p
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, pack, sf, two)
from levels import abstract
from method import nodes
from parents import result, promote
from paths import Gate, same, spine, ty
from whole import extract, inject


@cache
def data(x):
    return p.option(x), p.option(result(x)), p.option(o.inner(x))


def algebra(y):
    return all_t(lambda x: arr(*data(x), arr(x, result(y)), y))


d = all_t(lambda y: arr(y, algebra(y), result(y)))
small = all_t(lambda y: arr(all_t(lambda x: arr(data(x)[1], y)), y))
u, v, w = o.inner(small), result(o.inner(small)), result(o.inner(d))
i, l = inject(u), extract(u)
u0 = o.trivial(small)
v0 = call(i, u0)
columns = (small, u, v, v)
state = all_t(lambda r: arr(arr(*columns, r), r))


def lifted(src, dst, f, right_only=False):
    def at_method(z, m):
        def apply(y, h, l0):
            step = h if right_only else p.lift_step(src, y, h, f)
            next_l = gen(lambda x: lam(arr(x, src), lambda j:
                at(l0, x, compose(x, f, j))))
            return at(m, y, step, next_l)
        return gen(lambda y: two(p.step(dst, y), o.branch(dst, z, y), lambda h, l0:
            apply(y, h, l0)))

    def act(t, r, h):
        return at(t, r, gen(lambda z: two(o.method(src, z), G(z), lambda m, e:
            at(h, z, at_method(z, m), e))))
    return lam(o.inner(src), lambda t: gen(lambda r:
        lam(o.handler(dst, r), lambda h: act(t, r, h))))


def tag(x, n):
    return gen(lambda y: lam(all_t(lambda z: arr(data(z)[1], y)), lambda h: at(h, x, n)))


def first(t):
    def leaf(a0, base, h):
        return gen(lambda r: lam(arr(a0, r), lambda k:
            at(t, r, gen(lambda x: lam(data(x)[1], lambda n:
                call(k, at(h, x, p.nothing(x), n, p.nothing(o.inner(x)),
                           const(x, call(inject(a0), base)))))))))
    return gen(lambda a0: two(a0, algebra(a0), lambda base, h: leaf(a0, base, h)))


def stage(x, c, n, m, j):
    return gen(lambda y: two(y, algebra(y), lambda base, h:
        call(inject(y), at(h, x, c, n, m, lam(x, lambda t: at(call(j, t), y, base, h))))))


def encode():
    low = lam(u, lambda t: stage(small, p.nothing(small), p.nothing(result(small)),
        p.some(o.inner(small), t), lam(small, first)))
    mid = lam(v, lambda t: stage(v, p.nothing(v),
        p.some(result(v), call(promote(u, v, i), t)), p.nothing(o.inner(v)),
        compose(v, low, l)))
    return lam(v, lambda t: stage(v, p.some(v, t), p.nothing(result(v)),
                                   p.nothing(o.inner(v)), mid))


def tuple4(*values):
    return gen(lambda r: lam(arr(*columns, r), lambda k: call(k, *values)))


def get(index, t):
    return at(t, columns[index], abstract(columns, lambda *args: args[index]))


def decode():
    base = tuple4(tag(sf.O, p.nothing(result(sf.O))), u0, v0, v0)

    def read0(t):
        return gen(lambda y: lam(all_t(lambda z: arr(data(z)[1], y)), lambda k:
            at(t, y, lam(state, lambda b0: at(get(0, b0), y, k)))))

    def step(x, c, n, m, j):
        via0 = lam(x, lambda t: read0(call(j, t)))

        def via(index):
            return lam(x, lambda t: at(call(j, t), columns[index], lam(state, lambda b0:
                get(index, b0))))
        return tuple4(tag(x, n), at(m, u, lifted(x, small, via0), u0),
                      at(n, v, promote(x, u, via(1)), v0), at(c, v, via(2), v0))
    alg = gen(lambda x: abstract((*data(x), arr(x, result(state))),
                                 lambda *args: step(x, *args)))
    return lam(d, lambda z: at(at(z, state, base, alg), v, lam(state, lambda t: get(3, t))))


def programs():
    e, view = encode(), decode()
    p.closed(e, arr(v, d))
    p.closed(view, arr(d, v))
    r = o.recursor(v, d, view)
    p.closed(r, all_t(lambda y: arr(p.step(v, y), w, y)))
    rho = free(all_t(lambda y: arr(p.step(v, y), v, y)))
    c = o.constructor(v, d, e, rho)
    ensure(same(ty(c), arr(G(v), w)), "finite constructor")
    print("PASS sizes", *(nodes(t) for t in (small, d, v, w)))
    return e, view, r, rho, c


def direct(parts):
    e, view, r, rho, c = parts
    check("three split stages", arr(v, v), compose(v, view, e), identity(v))
    y = atom()
    g, term = free(p.step(v, y)), free(G(v))
    check("finite full step", y, at(r, y, g, call(c, term)),
          at(g, v, identity(v), at(rho, y, g), term))
    check("finite split", G(v), b.observer(v, r, call(c, term)), term)


dst = d[2][2][1][1]
site = result(("T", dst))[1]


def symbolic():
    # Same carrier. The only hypothesis used for these schematic comparisons
    # is (52). Each application is exposed and typed, outside the normalizer.
    old = atom()
    u1 = o.inner(old)
    v1 = result(u1)
    i1, l1 = inject(u1), extract(u1)
    empty = o.trivial(old)
    zero = call(i1, empty)

    def handlers(y):
        return all_t(lambda x: arr(*data(x), arr(x, old), y))

    def handler(f):
        return gen(lambda x: abstract((*data(x), arr(x, old)), lambda *args: f(x, *args)))

    make = free(handlers(old))
    read = free(arr(old, all_t(lambda y: arr(handlers(y), y))))

    def once(t):
        what, args = spine(sf.head(t))
        ensure(what == read and [op for op, _ in args] == ["app", "at", "app"],
               "decoder at one head")
        head, stored = spine(sf.head(args[0][1]))
        ensure(head == make and [op for op, _ in stored] == ["at"] + ["app"] * 4,
               "encoder at that argument")
        after = at(args[2][1], *(arg for _, arg in stored))
        ensure(same(ty(t), ty(after)), "typed use of (52)")
        return after

    e0 = lam(u1, lambda z: at(make, old, p.nothing(old), p.nothing(result(old)),
                               p.some(u1, z), identity(old)))
    p0 = lam(old, lambda t: at(call(read, t), u1,
        handler(lambda x, c, n, m, j: at(m, u1, lifted(x, old, j), empty))))
    e1 = lam(v1, lambda z: at(make, v1, p.nothing(v1),
        p.some(result(v1), call(promote(u1, v1, i1), z)), p.nothing(o.inner(v1)),
        compose(v1, e0, l1)))
    p1 = lam(old, lambda t: at(call(read, t), v1,
        handler(lambda x, c, n, m, j: at(n, v1, promote(x, u1, compose(x, p0, j)), zero))))
    view = lam(old, lambda t: at(call(read, t), v1,
        handler(lambda x, c, n, m, j: at(c, v1, compose(x, p1, j), zero))))
    inner, child = free(u1), free(v1)
    check("premise stage 0", u1, once(call(p0, call(e0, inner))), inner)
    stage1 = lam(arr(u1, u1), lambda end: call(promote(v1, u1, compose(v1, end, l1)),
                                             call(promote(u1, v1, i1), child)))
    check("premise stage 1", v1, once(call(p1, call(e1, child))),
          call(stage1, compose(u1, p0, e0)))
    check("stage 1 after stage 0", v1, call(stage1, identity(u1)), child)
    r = o.recursor(v1, old, view)
    y, x = atom(), atom()
    g, term = free(p.step(v1, y)), free(G(v1))
    ans = lam(arr(v1, v1), lambda end: at(g, v1, end,
        at(r, y, p.lift_step(v1, y, g, end)), term))
    desired = at(g, v1, identity(v1), at(r, y, g), term)
    ensure(same(ty(r), all_t(lambda z: arr(p.step(v1, z), v1, z))), "same R")
    for name, z, into, back in (("same", v1, identity(v1), identity(v1)),
                                ("open", x, free(arr(v1, x)), free(arr(x, v1)))):
        code = lam(v1, lambda t: at(make, z, p.some(z, call(into, t)),
            p.nothing(result(z)), p.nothing(o.inner(z)), compose(z, e1, back)))
        c = o.constructor(v1, old, code, r)
        ensure(same(ty(c), arr(G(v1), v1)), "same C")
        moved = call(back, call(into, child))
        check(name + " premise stage 2", v1, once(call(view, call(code, child))),
              call(p1, call(e1, moved)))
        check(name + " actual expansion", y, at(r, y, g, call(c, term)),
              call(ans, compose(v1, view, code)))
        check(name + " after stage 2", y, call(ans, compose(v1, back, into)), desired,
              name == "same")


def option_map(t, op, value):
    return gen(lambda r: lam(arr(t, r), lambda k: at(value, r, compose(t, k, op))))


def changes(mode):
    probe = free(all_t(lambda x: arr(x, x)))

    def psi(x):
        return at(probe, x) if mode == "value" else identity(x)

    def sigma(x):
        if mode == "value":
            return identity(result(x))
        if mode == "input":
            return promote(x, x, at(probe, x))
        ensure(mode == "operand", "probe name")
        return lam(result(x), lambda w0: b.marked(result(x), w0, {result(x)[1]}))

    def marked_branch(x, h, c, n, m, j):
        return at(h, x, option_map(x, psi(x), c),
                  option_map(result(x), sigma(x), n), m, j)

    def act(t, y, base, h):
        alg = gen(lambda x: abstract((*data(x), arr(x, result(y))),
                                     lambda *args: marked_branch(x, h, *args)))
        return at(t, y, base, alg)

    top = lam(d, lambda t: gen(lambda y: two(y, algebra(y), lambda base, h:
        act(t, y, base, h))))
    bottom = lam(small, lambda t: gen(lambda y:
        lam(all_t(lambda x: arr(data(x)[1], y)), lambda h:
            at(t, y, gen(lambda x: lam(data(x)[1], lambda n:
                at(h, x, option_map(result(x), sigma(x), n))))))))
    q = lifted(small, small, bottom)
    back = promote(v, u, compose(v, q, l))
    advance = promote(u, v, i)
    effect = compose(v, back, compose(v, sigma(v), compose(v, advance, psi(v))))
    return top, q, effect, probe


def marked_test(parts, mode):
    e, view, r, rho, c = parts
    top, q, effect, probe = changes(mode)
    check(mode + " through e", arr(v, v), compose(v, view, compose(v, top, e)), effect)
    y, x = atom(), atom()
    g, term = free(p.step(v, y)), free(G(v))
    mark = promote(o.inner(d), o.inner(d), lifted(d, d, top, right_only=True))
    node = call(mark, call(c, term))
    obs = at(r, y, g, node)
    check(mode + " step", y, obs, at(g, v, effect, at(rho, y, g), term))
    check(mode + " wrong recursive operand", y, sf.nf(obs),
          at(g, v, effect, at(rho, y, p.lift_step(v, y, g, effect)), term), False)
    s, j = free(H(v, y)), free(arr(x, v))
    tagged = call(mark, call(c, pack(v, x, j)))
    reply = at(b.observer(v, r, tagged), y, s)
    check(mode + " map", y, reply, at(s, x, compose(x, effect, j)))
    check(mode + " missing exterior", y, sf.nf(reply),
          at(s, x, compose(x, promote(u, u, q), j)), False)
    if mode == "operand":
        local = result(("T", small[2][1][1]))[1]
        wrong = lam(v, lambda t: b.marked(v, t, {v[1], local}))
        check("wrong parent U", y, sf.nf(reply), at(s, x, compose(x, wrong, j)), False)
        return

    who, args = spine(sf.head(obs))
    ensure(who == g, "free step")
    value, a0 = free(v), atom()
    k = free(arr(u, a0))
    who, args = spine(sf.head(at(call(args[1][1], value), a0, k)))
    if mode == "value":
        ensure(who == probe and same(args[0][1], v), "first probe at V")
        check("complete argument", v, args[1][1], value)
        return
    ensure(who == value, "free value first")
    z = free(u)
    who, args = spine(sf.head(call(args[1][1], z)))
    ensure(who == k, "callback before input probe")
    t, shape = args[0][1], u
    while shape[0] != "T":
        if shape[0] == "all":
            var = atom()
            t, shape = at(t, var), sf.sub(shape[2], shape[1], var)
        else:
            t, shape = call(t, free(shape[1])), shape[2]
    who, args = spine(sf.head(t))
    ensure(who == probe and same(args[0][1], v), "later probe at V")
    check("injected argument", v, args[1][1], call(i, z))


def trace(parts):
    _, _, r, _, c = parts
    x, y = atom(), atom()
    j, s = free(arr(x, v)), free(H(v, y))
    tr = b.Returns()
    tr.fresh.update((x, y))
    node = call(c, pack(v, x, j))
    who, args = tr.head(at(b.observer(v, r, tr.seal(Gate(w, {}, 1), node)), y, s))
    ensure(who == s and tr.plain(tr.raw(args[0][1])) == x, "observer")
    tr.compare(tr.raw(args[1][1]), j)
    inspect_trace(tr, v)


def inspect_trace(tr, expected_parent):
    def calls_at(key):
        return [(q, ch) for q, ch in tr.histories if any(tr.tags[t][1] == key for t in ch)]
    ((outer, (first_call,)), *rest) = calls_at(site)
    parent = tr.locations[first_call].env[dst][2]
    ensure(same(tr.plain(parent), expected_parent), "first parent V")
    parents = calls_at(dst)
    ensure(len(rest) == len(parents) == 2, "the two D occurrences")
    tests = [(outer, first_call, u)]
    for (inner, (child,)), (z, (actual,)) in zip(rest, parents):
        ensure(tr.locations[child].env[dst][2] == actual, "local parent")
        tests.append((inner, child, z))
    ensure(len({name for name, _, _ in tests}) == len({q for _, q, _ in tests}) == 3,
           "independent operands at distinct activations")
    for name, q, typ in tests:
        ((gate,),) = [path for expr, path in tr.carries if same(expr, arr(typ, name))]
        ensure(gate.ty == arr(("T", dst), ("T", site)) and gate.env[site][2] == q,
               "one direct gate")

    front, later = [], []
    for name, branch, used in tr.saved:
        actual = [entry for entry in used if tr.tags[entry[0]][1] == dst
                  and same(tr.plain(entry[0]), expected_parent)]
        (early,) = [item for item in actual if item[0] != parent]
        ensure(early[2].ty == ("T", dst) and site not in early[2].env, "P terminal")
        front.append(early)
        if name != outer:
            (match,) = [item for item in actual if item[0] == parent]
            ensure(match[2].ty == ("T", dst) and match[2].env[site][2] == first_call,
                   "N terminal")
            position = branch[1][0]
            (route,) = position.route
            ensure(match[2].lineage[1] == route and same(tr.plain(ty(position.var)), u),
                   "supplied input on the path to U")
            later.append(match)
    ensure(len(front) == len(list(o.binders(v))) == 18 and len(later) == 17,
           "all exterior arguments")
    ensure(all(item is front[0] for item in front) and all(item is later[0] for item in later),
           "the two actual copies")
    print("PASS common returns", len(front), len(later), "three direct gates",
          tr.counts["projections"], "earlier projections")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else "direct"
    if mode == "direct":
        direct(programs())
    elif mode == "symbolic":
        symbolic()
    elif mode == "trace":
        trace(programs())
    elif mode in ("input", "operand", "value"):
        marked_test(programs(), mode)
    else:
        raise ValueError(mode)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
