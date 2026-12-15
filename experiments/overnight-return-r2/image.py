"""Same public carrier and the precise obstruction at the first map."""
from functools import cache
import sys

import activations as a
import chain as t
import obstruction as o
import parents as b
import power as p
from activations import (G, H, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, pack, sf, two)
from chain import d, w
from levels import abstract
from parents import promote, result
from method import nodes
from paths import Gate, spine
from whole import extract, inject

depth = int(sys.argv[2]) if __name__ == "__main__" and len(sys.argv) == 3 else 1
ensure(depth in (1, 6), "check the two stated depths")


def fields(n, x):
    return (t.data(x)[1],) + ((arr(x, slot(n-1)),) if n > 1 else ())


@cache
def branch(n, y):
    return all_t(lambda x: arr(*fields(n, x), y))


@cache
def slot(n):
    return all_t(lambda y: arr(branch(n, y), y))


def store(n, x, *values):
    return gen(lambda y: lam(branch(n, y), lambda h: at(h, x, *values)))


def enter(n, z, y, seed, h):
    def act(r, k, x, opt, *rest):
        if n == 1:
            child = const(x, call(inject(y), seed))
        else:
            child = lam(x, lambda a0: enter(n-1, call(rest[0], a0), y, seed, h))
        return call(k, at(h, x, p.nothing(x), opt, p.nothing(o.inner(x)), child))
    return gen(lambda r: lam(arr(y, r), lambda k:
        at(z, r, gen(lambda x: abstract(fields(n, x), lambda *args: act(r, k, x, *args))))))


small = slot(depth)
inner = o.inner(d)
u = o.inner(small)
v = result(u)
up = lam(small, lambda z: gen(lambda y: two(y, t.algebra(y),
    lambda seed, h: enter(depth, z, y, seed, h))))


def fold(long):
    slots = tuple(slot(n) for n in range(1, depth + 1))
    types = slots + ((u, v, v) if long else ())
    state = all_t(lambda r: arr(arr(*types, r), r))

    def build(*values):
        return gen(lambda r: lam(arr(*types, r), lambda h: call(h, *values)))

    def field(index, z):
        return at(z, types[index], abstract(types, lambda *args: args[index]))

    def read(n, z):
        return gen(lambda y: lam(branch(n, y), lambda h:
            at(z, y, lam(state, lambda b0: at(field(n-1, b0), y, h)))))

    def default(n):
        empty = p.nothing(result(sf.O))
        if n == 1:
            return store(n, sf.O, empty)
        return store(n, sf.O, empty, lam(sf.O, lambda a0: at(a0, slot(n-1))))

    seed = o.trivial(small)
    point = call(inject(u), seed)
    initial = tuple(default(n) for n in range(1, depth + 1))
    base = build(*initial, *((seed, point, point) if long else ()))

    def act(x, c, opt, m, j):
        def take(n):
            return lam(x, lambda v0: read(n, call(j, v0)))

        def cell(i):
            return lam(x, lambda v0: at(call(j, v0), types[i],
                lam(state, lambda z: field(i, z))))

        values = [store(1, x, opt)] + [
            store(n, x, opt, take(n-1)) for n in range(2, depth+1)]
        if long:
            values.extend((at(m, u, t.lifted(x, small, take(depth)), seed),
                           at(opt, v, promote(x, u, cell(depth)), point),
                           at(c, v, cell(depth+1), point)))
        return build(*values)
    alg = gen(lambda x: abstract((*t.data(x), arr(x, result(state))),
                                 lambda *args: act(x, *args)))

    def run(z):
        val = at(z, state, base, alg)
        if long:
            return at(val, v, lam(state, lambda tup: field(depth+2, tup)))
        return read(depth, val)
    return lam(d, run)


down = fold(False)
decode = fold(True)
lift = t.lifted(small, d, up)
lower = t.lifted(d, small, down)
into = promote(u, inner, lift)
back = promote(inner, u, lower)
endo = compose(w, into, back)


def encode():
    low = lam(u, lambda z: t.stage(small, p.nothing(small), p.nothing(result(small)),
        p.some(u, z), up))
    feed = compose(w, low, compose(w, lower, extract(inner)))
    mid = lam(w, lambda z: t.stage(w, p.nothing(w),
        p.some(result(w), call(promote(inner, w, inject(inner)), z)),
        p.nothing(o.inner(w)), feed))
    return lam(w, lambda z: t.stage(w, p.some(w, z), p.nothing(result(w)),
                                    p.nothing(o.inner(w)), mid))


def split():
    p.closed(up, arr(small, d))
    p.closed(down, arr(d, small))
    check("lower split", arr(small, small), compose(small, down, up), identity(small))
    check("lifted split", arr(v, v), compose(v, back, into), identity(v))
    check("idempotent", arr(w, w), compose(w, endo, endo), endo)
    check("proper", arr(w, w), endo, identity(w), False)
    e = encode()
    view = compose(d, into, decode)
    p.closed(e, arr(w, d))
    p.closed(view, arr(d, w))
    check("two returns at W", arr(w, w), compose(w, view, e), endo)
    check("range", arr(d, w), compose(d, endo, view), view)


def programs():
    view = compose(d, into, decode)
    r = o.recursor(w, d, view)
    c = o.constructor(w, d, encode(), r)
    p.closed(c, arr(G(w), w))
    p.closed(r, all_t(lambda y: arr(p.step(w, y), w, y)))
    return c, r


def step():
    c, r = programs()
    y = atom()
    g, packet = free(p.step(w, y)), free(G(w))
    check("recursive operand", arr(w, y),
          at(r, y, p.lift_step(w, y, g, endo)), at(r, y, g))
    actual = at(r, y, g, call(c, packet))
    check("first map only", y, actual, at(g, w, endo, at(r, y, g), packet))
    check("open full law", y, sf.nf(actual),
          at(g, w, identity(w), at(r, y, g), packet), False)


def packet_test():
    c, r = programs()
    packet = free(G(w))
    # Normalize the open step *before* substituting the large result type
    # and the packet, to stay within the same CPU budget.
    result_type = atom()
    handler = free(p.step(w, result_type))
    step_body = sf.nf(at(r, result_type, handler, call(c, packet)))
    probe = gen(lambda x: two(arr(x, w), arr(x, G(w)), lambda j, _:
        lam(G(x), lambda payload: mapped(x, w, j, payload))))
    p.closed(probe, p.step(w, G(w)))
    response = sf.sub(sf.sub(step_body, result_type[1], G(w)), handler[1], probe)
    check("payload formula", G(w), response, mapped(w, w, endo, packet))
    read_output = lam(G(w), lambda z: sf.sub(sf.nf(response), packet[1], z))
    p.closed(read_output, arr(G(w), G(w)))
    check("free payload", G(w), sf.nf(response), packet, False)
    x, y = atom(), atom()
    j, h = free(arr(x, w)), free(H(w, y))
    answer = at(call(read_output, pack(w, x, j)), y, h)
    check("packed formula", y, answer, at(h, x, compose(x, endo, j)))
    check("free map", y, sf.nf(answer), at(h, x, j), False)
    z = free(G(v))
    via = call(read_output, mapped(v, w, into, z))
    check("image recovery", G(v), mapped(w, v, back, via), z)


def tight(outer_only=False):
    # J is the padded construction at the full input v, with a method
    # taking values at the public type w by way of the embedding.
    e = encode()
    r = o.recursor(w, d, compose(d, into, decode))

    def body(packet, y, k, source=e, rec=r):
        z, f, g = o.wrapping(v, inner, y, k)
        m = gen(lambda a0: two(p.step(d, a0), o.branch(d, z, a0), lambda h, l:
            at(l, w, source, at(rec, a0, p.lift_step(w, a0, h, source)), compose(z, into, g))))
        return call(k, o.put(d, z, m, mapped(v, z, f, packet)))

    section = lam(G(v), lambda packet: gen(lambda y:
        lam(arr(inner, y), lambda k: body(packet, y, k))))
    create = lam(G(w), lambda pkt: call(section, mapped(w, v, back, pkt)))
    proj = gen(lambda x: two(arr(x, w), arr(x, G(v)), lambda j, _:
        lam(G(x), lambda payload: mapped(x, v, compose(x, back, j), payload))))
    p.closed(section, arr(G(v), w))
    p.closed(create, arr(G(w), w))
    p.closed(r, all_t(lambda y: arr(p.step(w, y), w, y)))
    p.closed(proj, p.step(w, G(v)))
    p.closed(at(r, G(v), proj), arr(w, G(v)))
    x = atom()
    g, z = free(p.step(w, x)), free(G(v))
    if outer_only:
        # P is extraction, I is J after the observation of an injected value.
        project = extract(inner)
        delta = compose(inner, at(r, G(v), proj), inject(inner))
        include = compose(inner, section, delta)
        p.closed(project, arr(w, inner))
        p.closed(include, arr(inner, w))
        # Run the same constructor and observer first at generic e, p.
        # Substitution in the single remaining map is much cheaper than
        # repeatedly normalizing unrelated copies of the large decoder.
        enc, view = free(arr(w, d)), free(arr(d, w))
        observe = o.recursor(w, d, view)
        j0 = lam(G(v), lambda packet: gen(lambda y:
            lam(arr(inner, y), lambda k: body(packet, y, k, enc, observe))))
        response = at(observe, x, g, call(inject(inner), call(project, call(j0, z))))
        change = compose(w, view, enc)
        check("extracted section", x, response,
              at(g, w, change, at(observe, x, p.lift_step(w, x, g, change)),
                 mapped(v, w, into, z)))
        ans = sf.sub(sf.sub(sf.nf(response), x[1], G(v)), g[1], proj)
        op = compose(v, back, compose(v, change, into))
        check("delta after extraction", G(v), ans, mapped(v, v, op, z))
        real = sf.sub(sf.sub(op, enc[1], e), view[1], compose(d, into, decode))
        check("actual map", arr(v, v), real, identity(v))
        arg = free(G(w))
        left = mapped(v, v, sf.nf(real), mapped(w, v, back, arg))
        check("same input to J", G(v), left, mapped(w, v, back, arg))

        # On unrestricted inputs the two composites have different heads
        # from the corresponding free variables. Only inspect these heads.
        a0 = free(inner)
        h = free(o.handler(d, x))
        k = free(arr(inner, x))
        ensure(spine(sf.head(at(call(project, call(include, a0)), x, h)))[0] == h,
               "P I starts at the handler")
        val = free(w)
        ensure(spine(sf.head(at(call(include, call(project, val)), x, k)))[0] == k,
               "I P starts at the callback")
        check("old projection changes e", arr(w, d),
              compose(w, up, compose(w, down, e)), e, False)
        print("PASS proper composites through", nodes(inner))
        return
    reply = at(r, x, g, call(section, z))
    check("section response", x, reply, at(g, w, endo, at(r, x, g), mapped(v, w, into, z)))
    ans = sf.sub(sf.sub(sf.nf(reply), x[1], G(v)), g[1], proj)
    check("split on all values", G(v), ans, z)
    a0 = free(G(w))
    via = sf.sub(sf.nf(reply), z[1], mapped(w, v, back, a0))
    check("public response", x, via, at(g, w, endo, at(r, x, g), mapped(w, w, endo, a0)))
    check("public law", x, via, at(g, w, identity(w), at(r, x, g), a0), False)
    # The actual section has no access to a0. Check both that its inputs
    # agree after projection and that G(endo) is a proper identification.
    recovered = sf.sub(sf.nf(ans), z[1], mapped(w, v, back, a0))
    check("fix section input", G(v), recovered, mapped(w, v, back, a0))
    check("image", G(v), mapped(w, v, back, mapped(w, w, endo, a0)),
          mapped(w, v, back, a0))
    check("loss", G(w), mapped(w, w, endo, a0), a0, False)


def trace():
    # The selected D only, after restricting to a free small value.
    tr = b.Returns()
    z = free(v)
    sealed = tr.seal(Gate(d, {}, 1), call(encode(), call(into, z)))
    tr.compare(call(decode, sealed), z)
    t.inspect_trace(tr, w)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) >= 2 else "split"
    ensure(nodes(small) == 22*depth - 3 and nodes(v) == 44*depth + 51, "sizes")
    print("sizes", nodes(small), nodes(v), nodes(G(v)), nodes(w))
    if mode == "split":
        split()
    elif mode == "step":
        step()
    elif mode == "input":
        packet_test()
    elif mode in ("tight", "weak"):
        tight(mode == "weak")
    elif mode == "trace":
        ensure(depth == 1, "the reported trace is at depth one")
        trace()
    else:
        raise ValueError(mode)
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
