"""Tracing which copy of an encoder supplies a chosen state type."""
from composition import Visits
from cps import Z, changed, lift
from simultaneous import mapped
from specialization import I, unit
from spines import (all_t, alpha, arr, at, call, compare, ensure, f, gen,
                    identity, lam, readers)


def field_handler(a, r):
    return all_t(lambda q: arr(q, arr(q, a), r))


def field(a):
    return all_t(lambda r: arr(field_handler(a, r), r))


def handler(r):
    return all_t(lambda a: arr(arr(a, field(a)), field(a), r))


N = all_t(lambda r: arr(handler(r), r))
p, h, z = (("v", name) for name in ("p", "h", "z"))


def tagged(i):
    return ("all", -i, f.sub(N[2], N[1], ("T", -i)))


def unpack(body):
    return gen(lambda a: lam(arr(a, field(a)), lambda g:
        lam(field(a), lambda v: body(a, g, v))))


def project(a, body):
    return gen(lambda q: lam(q, lambda x: lam(arr(q, a), lambda u: body(q, x, u))))


def pack(a, g, v):
    return gen(lambda r: lam(handler(r), lambda k: at(k, a, g, v)))


def child(a, g, x):
    return pack(a, g, call(g, x))


def method(v, r, k):
    def step(a, g, b):
        return at(b, r, project(a, lambda q, x, u:
            at(k, q, x, lam(q, lambda y: child(a, g, call(u, y))))))
    return at(v, r, unpack(step))


m0 = lam(N, lambda v: gen(lambda r: lam(field_handler(N, r), lambda k:
    method(v, r, k))))


def send(p, i=1):
    a = tagged(i)
    return pack(a, m0, gen(lambda r: lam(field_handler(a, r), lambda k:
        at(p, r, lam(a, lambda x: at(k, a, x, identity(a)))))))


def observe(v, r, g):
    return at(v, r, unpack(lambda a, m, b: at(b, r, project(a, lambda q, x, u:
        call(g, child(a, m, call(u, x)))))))


d = lam(N, lambda v: gen(lambda r: lam(arr(N, r), lambda k: observe(v, r, k))))
j = lam(N, lambda v: child(N, m0, v))


def test(n):
    ts = [N]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def encode(i, t):
        if not i:
            return t
        a = ts[i-1]
        return send(lift(a, N, lam(a, lambda x: encode(i-1, x)), t), n+1-i)

    def decode(i, t):
        if not i:
            return t
        return lift(N, ts[i-1], lam(N, lambda x: decode(i-1, x)), call(d, t))

    source, body = encode(n, p), decode(n, h)
    typ = ts[-1]
    ensure(alpha(f.infer(source, set(), {"p": typ})) == alpha(N), "source")
    ensure(alpha(f.infer(body, set(), {"h": N})) == alpha(typ), "observer")
    if n < 5:
        a = f.sub(body, "h", source)
        b = mapped(n, n, ts, p, lambda v: call(j, v))
        compare("reconstruction " + str(n), a, b, typ, {"p": typ})
        changed("last " + str(n), a, p, typ, {"p": typ}, set())
    v = Visits()
    v.expose(v.start(body, N, source), typ, p, stop=2*n)
    events = compound(v, N)
    ensure(events[0] == ((0,), 0, 1, [(k, j) for k in range(2, 2*n, 2)
                                       for j in (2, 3)]), events)
    for i, row in enumerate(events[1:], start=1):
        want = [(2*i, 2), (2*i, 1)] if i < n else []
        ensure(row == ((0, 1, 0) if i == 1 else (0, 0, 1), 2*i-1, i, want), row)
    ensure(len(events) == n+1, "field count")
    print("field", n, "steps", v.steps)


def compound(log, typ):
    rows = []
    for index, (addr, clock, w) in enumerate(log.assignments):
        if w[0] == "T":
            continue
        ensure(alpha(w) == alpha(typ) and w[1] < 0, "copy")
        rows.append((addr, clock, -w[1],
                     [(c, d) for c, j0, d, _ in log.moves if j0 == index]))
    return rows


def moved(n):
    hdr = lambda r: all_t(lambda a: arr(arr(a, field(a)), a, r))
    v = all_t(lambda r: arr(hdr(r), r))

    def roll(a, m, x, r, k):
        return at(call(m, x), r, project(a, lambda q, y, l: at(k, a, m, call(l, y))))

    def repack(a, m, x):
        return gen(lambda r: lam(hdr(r), lambda k: roll(a, m, x, r, k)))

    def opened(t, r, body):
        return at(t, r, gen(lambda a: lam(arr(a, field(a)), lambda m:
            lam(a, lambda x: body(a, m, x)))))

    m0 = lam(v, lambda t: gen(lambda r: lam(field_handler(v, r), lambda k:
        opened(t, r, lambda a, m, x: at(k, a, x, lam(a, lambda y: repack(a, m, y)))))))
    obs = lam(v, lambda t: gen(lambda r: lam(arr(v, r), lambda k:
        opened(t, r, lambda a, m, x: call(k, repack(a, m, x))))))
    action = lam(v, lambda t: repack(v, m0, t))
    ts = [v]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def encode(i, t):
        if not i:
            return t
        a = ts[i-1]
        tag = i-n-1
        fresh = ("all", tag, f.sub(v[2], v[1], ("T", tag)))
        return gen(lambda r: lam(hdr(r), lambda k:
            at(t, r, lam(a, lambda x: at(k, fresh, m0, encode(i-1, x))))))

    def decode(i, t):
        if not i:
            return t
        return lift(v, ts[i-1], lam(v, lambda x: decode(i-1, x)), call(obs, t))

    source, body = encode(n, p), decode(n, h)
    typ = ts[-1]
    ensure(alpha(f.infer(source, set(), {"p": typ})) == alpha(v), "moved source")
    ensure(alpha(f.infer(body, set(), {"h": v})) == alpha(typ), "moved decoder")
    if n == 1:
        compare("moved commutation", call(obs, call(action, z)),
                lift(v, v, action, call(obs, z)), Z(v), {"z": v})
    if n < 5:
        a = f.sub(body, "h", source)
        b = mapped(n, n, ts, p, lambda y: call(action, y))
        compare("moved reconstruction " + str(n), a, b, typ, {"p": typ})
        changed("moved last " + str(n), a, p, typ, {"p": typ}, set())
    log = Visits()
    log.expose(log.start(body, v, source), typ, p, stop=2*n)
    events = compound(log, v)
    ensure(events[0] == ((0,), 1, 1, [(k, j) for k in range(2, 2*n, 2)
                                      for j in (2, 1 if k == 2 else 3)]), events)
    for i, row in enumerate(events[1:], start=2):
        want = [(2*i, 2), (2*i, 1)] if i < n else []
        ensure(row == ((0, 0, 1), 2*i-1, 2, want), row)
    ensure(len(events) == n, "moved count")
    print("moved", n, "steps", log.steps)


def guarded(n):
    def cb(a, r):
        return all_t(lambda q: arr(q, arr(q, a), arr(q, I), r))

    def value(a):
        return all_t(lambda r: arr(cb(a, r), r))

    def hdr(r):
        return all_t(lambda a: arr(arr(a, value(a)), value(a), r))

    v = all_t(lambda r: arr(hdr(r), r))
    w = all_t(lambda r: arr(arr(I, v, r), r))
    first = lam(w, lambda y: at(y, I, lam(I, lambda u: lam(v, lambda _: u))))
    second = lam(w, lambda y: at(y, v, lam(I, lambda _: identity(v))))

    def pair(x):
        return gen(lambda r: lam(arr(I, v, r), lambda k: call(k, unit, x)))

    def node(a, m, y):
        return gen(lambda r: lam(hdr(r), lambda k: at(k, a, m, y)))

    def fold(t, r, fn):
        def inside(a, m, y):
            return at(y, r, gen(lambda q: lam(q, lambda x: lam(arr(q, a), lambda u:
                lam(arr(q, I), lambda s: fn(a, m, q, x, u, s))))))
        return at(t, r, gen(lambda a: lam(arr(a, value(a)), lambda m:
            lam(value(a), lambda y: inside(a, m, y)))))

    def forward(t, r, k):
        def branch(a, m, q, x, u, s):
            return at(k, q, x, lam(q, lambda y: node(a, m, call(m, call(u, y)))), s)
        return fold(t, r, branch)

    m0 = lam(v, lambda t: gen(lambda r: lam(cb(v, r), lambda k: forward(t, r, k))))

    def step(a, m, q, x, u, s):
        mm = lam(a, lambda y: at(call(s, x), value(a), call(m, y)))
        return node(a, mm, call(mm, call(u, x)))

    obs = lam(v, lambda t: gen(lambda r: lam(arr(v, r), lambda k:
        fold(t, r, lambda *args: call(k, step(*args))))))
    action = lam(v, lambda t: node(v, m0, call(m0, t)))
    ts = [v]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def encode(i, t):
        if not i:
            return t
        a = ts[i-1]
        tag = i-n-1
        fresh = ("all", tag, f.sub(w[2], w[1], ("T", tag)))
        return node(v, m0, gen(lambda r: lam(cb(v, r), lambda k:
            at(t, r, lam(a, lambda x:
                at(k, fresh, pair(encode(i-1, x)), second, first))))))

    def decode(i, t):
        if not i:
            return t
        return lift(v, ts[i-1], lam(v, lambda x: decode(i-1, x)), call(obs, t))

    source, body = encode(n, p), decode(n, h)
    typ = ts[-1]
    ensure(alpha(f.infer(source, set(), {"p": typ})) == alpha(v), "guard encoder")
    ensure(alpha(f.infer(body, set(), {"h": v})) == alpha(typ), "guard decoder")
    if n == 1:
        changed("commutation fails", call(obs, call(action, z)),
                lift(v, v, action, call(obs, z)), Z(v), {"z": v}, set())
    if n < 5:
        a = f.sub(body, "h", source)
        b = mapped(n, n, ts, p, lambda y: call(action, y))
        compare("guard rebuild " + str(n), a, b, typ, {"p": typ})
        changed("guard last " + str(n), a, p, typ, {"p": typ}, set())
    log = Visits()
    log.expose(log.start(body, v, source), typ, p, stop=2*n)
    markers = [(index, clock, -u[1]) for index, (_, clock, u) in enumerate(log.assignments)
               if u[0] == "all" and alpha(u) == alpha(w)]
    ensure([(clock, layer) for _, clock, layer in markers] ==
           [(2*i-1, i) for i in range(1, n+1)], markers)
    for i, _, layer in markers:
        ds = [(c, b) for c, j0, b, _ in log.moves if j0 == i]
        expected = [(c, b) for c in range(2*layer, 2*n, 2) for b in (2, 1)]
        ensure(ds == expected[:2]+expected, ds)
    print("guarded", n, "steps", log.steps)


def flagged(n, both):
    def cb(a, r):
        extra = [f.Bool] if both else []
        return all_t(lambda q: arr(q, arr(q, a), arr(q, I), *extra, r))

    def value(a):
        return all_t(lambda r: arr(cb(a, r), r))

    def hdr(r):
        return all_t(lambda a: arr(arr(a, value(a)), a, arr(a, I), f.Bool, r))

    v = all_t(lambda r: arr(hdr(r), r))
    w = all_t(lambda r: arr(arr(I, v, r), r))
    first = lam(w, lambda y: at(y, I, lam(I, lambda u: lam(v, lambda _: u))))
    second = lam(w, lambda y: at(y, v, lam(I, lambda _: identity(v))))

    def pair(x):
        return gen(lambda r: lam(arr(I, v, r), lambda k: call(k, unit, x)))

    def node(a, m, x, s):
        return gen(lambda r: lam(hdr(r), lambda k: at(k, a, m, x, s, f.true)))

    def open_v(t, r, fn):
        return at(t, r, gen(lambda a: lam(arr(a, value(a)), lambda m:
            lam(a, lambda x: lam(arr(a, I), lambda s:
                lam(f.Bool, lambda c: fn(a, m, x, s, c)))))))

    def open_m(a, m, x, r, fn):
        def args(*items):
            return lam(f.Bool, lambda c: fn(*items, c)) if both else fn(*items)
        return at(call(m, x), r, gen(lambda q: lam(q, lambda y: lam(arr(q, a), lambda u:
            lam(arr(q, I), lambda t: args(q, y, u, t))))))

    def initial(a, s):
        return lam(a, lambda _: unit) if both else s

    def forward(z, r, k):
        def branch(a, m, x, s, c):
            wrap = lambda b: pair(node(a, m, b, initial(a, s)))
            direct = at(k, a, x, lam(a, wrap), s, *([c] if both else []))
            shift = open_m(a, m, x, r, lambda q, y, u, t, *flags:
                at(k, q, y, lam(q, lambda b: wrap(call(u, b))), t, *flags))
            return at(c, r, shift, direct)
        return open_v(call(second, z), r, branch)

    m0 = lam(w, lambda t: gen(lambda r: lam(cb(w, r), lambda k: forward(t, r, k))))

    def observe(r, k, tag):
        def branch(a, m, x, s, c):
            if both:
                def result2(q, y, u, t, choice):
                    typ = ("all", tag, f.sub(I[2], I[1], ("T", tag)))
                    stamp = at(call(t, y), typ, unit)
                    mm = lam(a, lambda b: call(m, at(stamp, a, b)))
                    ss = lam(a, lambda b: gen(lambda l: lam(l, lambda v0:
                        at(stamp, l, at(call(s, b), l, v0)))))
                    answer = call(k, node(a, mm, call(u, y), ss))
                    return at(choice, r, answer, answer)
                shift = open_m(a, m, at(call(s, x), a, x), r, result2)
                return at(c, r, shift, call(k, node(a, m, x, initial(a, s))))

            def result(y, stamp):
                mm = lam(a, lambda b: at(stamp, value(a), call(m, b)))
                return call(k, node(a, mm, y, s))
            shift = open_m(a, m, x, r, lambda q, y, u, t:
                result(call(u, y), call(t, y)))
            return at(c, r, shift, result(x, call(s, x)))
        return branch

    def obs(tag):
        return lam(v, lambda t: gen(lambda r: lam(arr(v, r), lambda k:
            open_v(t, r, observe(r, k, tag)))))
    action = lam(v, lambda t: node(w, m0, pair(t), initial(w, first)))
    ts = [v]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def encode(i, t):
        if not i:
            return t
        a = ts[i-1]
        tag = i-n-1
        fresh = ("all", tag, f.sub(w[2], w[1], ("T", tag)))
        return gen(lambda r: lam(hdr(r), lambda k: at(t, r, lam(a, lambda x:
            at(k, fresh, m0, pair(encode(i-1, x)), first, f.false)))))

    def decode(i, t):
        if not i:
            return t
        return lift(v, ts[i-1], lam(v, lambda x: decode(i-1, x)), call(obs(i-n-1), t))

    source, body = encode(n, p), decode(n, h)
    typ = ts[-1]
    ensure(alpha(f.infer(source, set(), {"p": typ})) == alpha(v), "flag encoder")
    ensure(alpha(f.infer(body, set(), {"h": v})) == alpha(typ), "flag decoder")
    label = "double" if both else "single"
    if n == 1:
        changed(label + " commutation fails", call(obs(-1), call(action, z)),
                lift(v, v, action, call(obs(-1), z)), Z(v), {"z": v}, set())
    if n < 5:
        a = f.sub(body, "h", source)
        b = mapped(n, n, ts, p, lambda y: call(action, y))
        compare(label + " rebuild " + str(n), a, b, typ, {"p": typ})
        changed(label + " last " + str(n), a, p, typ, {"p": typ}, set())
    log = Visits()
    log.expose(log.start(body, v, source), typ, p, stop=2*n)
    print("flagged", both, n, log.steps)
    if not both:
        ids = {idx: -u[1] for idx, (_, _, u) in enumerate(log.assignments)
               if alpha(u) == alpha(w)}
        for i in range(1, n):
            word = [(ids[j0], k % 2) for c, j0, k, _ in log.moves if c == 2*i and j0 in ids]
            order = list(range(i, 0, -1)) + ([1] if i > 1 else []) + [i]
            ensure(word == [(l, d) for l in order for d in (0, 1)], word)
        return
    check_words(log, n, w)


def check_words(log, n, w):
    names, by_name, answers = {}, {}, {}
    for idx, (addr, clock, u) in enumerate(log.assignments):
        layer = clock//2+1
        if u[0] == "T":
            if clock % 2 == 0:
                name = ("L", layer)
                ensure(addr == (() if layer == 1 else (0, 0)), "method")
                answers[layer] = u
            else:
                name = ("B", layer)
                ensure(u == answers[layer], "flag result")
                ensure(addr == ((0, 3) if layer == 1 else (0, 0, 1, 3)), "flag")
        elif alpha(u) == alpha(w):
            ensure(u[1] == -layer and clock % 2, "encoder copy")
            ensure(addr == ((0,) if layer == 1 else (0, 0, 1)), "hidden state")
            name = ("Q", layer)
        else:
            ensure(alpha(u) == alpha(I) and addr == (0, 0, 1, 2), "guard input")
            source = -u[1]
            ensure(2 <= source < layer and clock % 2 == 0, "decoder copy")
            side = 1 if ("U", layer, source, 0) in by_name else 0
            name = ("U", layer, source, side)
        ensure(name not in by_name, "duplicate event")
        names[idx], by_name[name] = name, idx
    ensure(len(set(answers.values())) == n, "fresh external names")
    ensure(len(names) == 3*n+(n-1)*(n-2), "assignment count")
    words = []
    for i in range(n):
        even = [(("L", i+1), 0)]
        if i:
            even.append((("Q", 1), 2))
            for side in (0, 1):
                for j in (range(2, i+1) if side == 0 else range(i, 1, -1)):
                    guard = ("U", i+1, j, side)
                    even.extend([(guard, 0), (("Q", j), 2), (("Q", j), 1), (guard, 1)])
            even.append((("Q", 1), 1 if i == 1 else 3))
            if i > 1:
                even.extend([(("Q", i), 2), (("Q", i), 1)])
        words.extend([even, [(("L", i+1), 1), (("B", i+1), 0), (("B", i+1), 1)]])
    ensure([(c, names[j0], k) for c, j0, k, _ in log.moves] ==
           [(c, name, d) for c, word in enumerate(words) for name, d in word],
           "whole words")

    def shift(name):
        op, layer, *args = name
        if op == "U":
            return (op, layer+1, args[0]+1, args[1])
        return (op, layer+1)

    for c in range(len(words)-2):
        dest = iter(words[c+2])
        for name, d in words[c]:
            image = shift(name)
            ensure(any(other == image and d % 2 == dist % 2 and (not d or dist)
                       for other, dist in dest), ("subsequence", c, name))
    if n >= 3:
        ensure(all(alpha(u) != alpha(I) for _, c, u in log.assignments if c <= 2)
               and ("U", 3, 2, 0) in by_name, "missing earlier whole type")


if __name__ == "__main__":
    compare("opening", call(d, send(p)), lift(N, N, j, p), Z(N), {"p": Z(N)})
    compare("commutation", call(d, call(j, z)), lift(N, N, j, call(d, z)),
            Z(N), {"z": N})
    for n in (1, 2, 3, 4, 8, 12):
        test(n)
        moved(n)
        guarded(n)
        flagged(n, False)
        flagged(n, True)
    for q in (True, False):
        readers(q)
    print("checks", f.checks, "cached contractions", f.steps)
