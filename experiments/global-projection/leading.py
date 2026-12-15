"""Program checks for deletion at leading applications."""
from cps import Z, changed, reduce_pair
from specialization import I, b, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure, f,
                    gen, identity, lam, readers)

p, g, z = (("v", name) for name in ("p", "g", "z"))
Y, A, B = (("T", name) for name in ("Y", "A", "B"))
ctx = {"p": Z(I), "b": O, "g": arr(I, Y)}
expected = at(p, Y, g)


def slot(x):
    return arr(I, x)


def test(name, t):
    compare(name, t, expected, Y, ctx, {"Y"})


def typed(t, want):
    ensure(alpha(f.infer(t, {"Y"}, ctx)) == alpha(want), "type")


def first_return(term, markers, pairs, stop):
    # Weak-head evaluation. Only a v with an operand can demand its head.
    seen = []
    def expose(t):
        while True:
            fn, stack = t, []
            while fn[0] in ("at", "app"):
                stack.append((fn[0], fn[2]))
                fn = fn[1]
            if fn[0] in ("lam", "gen") and stack:
                op, operand = stack.pop()
                ensure((fn[0] == "lam") == (op == "app"), "sort")
                fn = f.sub(fn[-1], fn[1], operand)
            elif fn[0] == "v" and fn[1] in markers and stack:
                seen.append(fn[1])
                if fn[1] == stop:
                    return fn, stack
                _, arg = stack.pop()
                hd, args = expose(arg)
                if hd == ("v", stop):
                    raise ValueError("stop under pending v")
                ensure((fn[1], hd[1]) in pairs and len(args) == 1, "pending marker")
                fn = args[0][1]
            else:
                return fn, stack
            t = fn
            for op, arg in reversed(stack):
                t = (op, t, arg)
    hd, stack = expose(term)
    ensure(hd == ("v", stop) and len(stack) == 1, "expected atomic stop")
    return seen


def switch():
    carrier = all_t(lambda a: all_t(lambda x:
        arr(arr(x, a), arr(a, x), slot(x), a)))
    # This application uses the same to position twice. The outer transfer
    # cancels with s, the inner one supplies the surviving v.
    def enc(t, a, x, to, back, k):
        return call(to, call(back, call(to, at(t, x, k))))

    sender = gen(lambda a: gen(lambda x: lam(arr(x, a), lambda to:
        lam(arr(a, x), lambda back: lam(slot(x), lambda k:
            enc(p, a, x, to, back, k))))))
    typed(sender, carrier)

    def project(t, x, k):
        to, back = lam(x, lambda y: const(I, y)), lam(slot(x), lambda w: call(w, unit))
        return call(at(at(t, slot(x)), x, to, back, k), unit)

    test("two calls", project(sender, Y, g))
    r = lam(carrier, lambda t: gen(lambda x: lam(slot(x), lambda k: project(t, x, k))))

    def insert(use):
        def go(a, x, to, back, k):
            c = at(z, x, k)
            new = const(x, call(to, c)) if use else to
            return enc(at(b, Z(I)), a, x, new, back, at(b, slot(x)))
        return gen(lambda a: gen(lambda x: lam(arr(x, a), lambda to:
            lam(arr(a, x), lambda back: lam(slot(x), lambda k: go(a, x, to, back, k))))))
    compare("smaller open variable", call(r, insert(True)), z, Z(I), {"b": O, "z": Z(I)})
    changed("no early return", call(r, insert(False)), z, Z(I), {"b": O, "z": Z(I)}, set())
    compare("changed output", call(r, sender), p, Z(I), {"p": Z(I)})

    # Marked application. W_A = I→Y, W_X=Y, P_A = A, P_X = B.
    va, ua, va2, vx, ux, uk = (("v", name) for name in ("va", "ua", "va2", "vx", "ux", "uk"))
    to = lam(B, lambda x: call(ua, const(I, call(vx, x))))
    back = lam(A, lambda a: call(ux, call(va2, a, unit)))
    k = lam(I, lambda x: call(uk, call(g, x)))
    marked = call(va, enc(p, A, B, to, back, k), unit)
    local = ctx | {"va": arr(A, slot(Y)), "va2": arr(A, slot(Y)),
                   "ua": arr(slot(Y), A), "vx": arr(B, Y),
                   "ux": arr(Y, B), "uk": arr(Y, B)}
    pairs = {("va", "ua"), ("va2", "ua"), ("vx", "ux"), ("vx", "uk")}
    trace = first_return(marked, {"va", "va2", "vx"}, pairs, "vx")
    ensure(trace == ["va", "vx"], "first return")
    print("head-first marker sequence to stop", trace)
    steps = []
    normal = reduce_pair(marked, pairs, steps)
    tail = call(vx, at(p, B, k))
    compare("surviving non-result binder", normal, tail, Y, local, {"Y", "A", "B"})
    ensure(f.infer(marked, {"Y", "A", "B"}, local) == Y, "typing before")
    ensure(set(steps) == {("va", "ua"), ("va2", "ua"), ("vx", "ux")}, steps)
    print("switch cancellations", steps)


def end(x):
    return arr(x, x)


def keep(a, x):
    return arr(end(x), I, a)


def service(a):
    return lam(end(slot(a)), lambda op: lam(a, lambda w:
        call(op, const(I, w), unit)))


def key(a, fn):
    return lam(end(slot(a)), lambda op: lam(I, lambda u:
        call(op, const(I, call(fn, u)), unit)))


def run(t, a, h, g0, k, ident):
    return call(h, lam(t, lambda y: call(g0, call(g0, y))), at(p, a, call(k, ident)))


def two_sides():
    t = slot(Y)
    test("shared B", run(t, Y, service(Y), identity(t), key(Y, g), identity(t)))
    # The two B positions in h have opposite signs. The declaration of k
    # also uses both, but no matched B call joins k to h or g0.
    names = ["ha", "hb", "gb", "kb", "ka"]
    maps = {side+n: ("v", side+n) for side in ("u", "v") for n in names}
    maps["vo"] = ("v", "vo")
    local = ctx | {"vo": arr(A, Y)}
    for n in names:
        src, dest = (Y, A) if n[-1] == "a" else (t, B)
        local["u"+n], local["v"+n] = arr(src, dest), arr(dest, src)
    del local["vka"]

    def adapt(fn, target, take, give):
        return lam(target, lambda y: call(give, call(fn, call(take, y))))

    def adjust_k(k, x, v, u, out):
        return lam(end(x), lambda op: lam(I, lambda i:
            call(out, call(k, adapt(op, t, u, v), i))))

    def adjust_h(h, a, x, v, u, left, right):
        return lam(end(x), lambda op: lam(a, lambda y:
            call(right, call(h, adapt(op, t, u, v), call(left, y)))))

    h = adjust_h(service(Y), A, B, maps["vhb"], maps["uhb"], maps["vha"], maps["uha"])
    old = adapt(identity(t), B, maps["vgb"], maps["ugb"])
    k = adjust_k(key(Y, g), B, maps["vkb"], maps["ukb"], maps["uka"])
    marked = call(maps["vo"], run(B, A, h, old, k, identity(B)))
    pairs = {(v, u) for v in local if v.startswith("v")
             for u in local if u.startswith("u") and (v == "vo" and u[-1] == "a"
                 or v[-1] == u[-1])}
    steps = []
    normal = reduce_pair(marked, pairs, steps)
    ensure(f.infer(marked, {"Y", "A", "B"}, local) == Y, "shared B typed")
    residual = call(maps["vha"], at(p, A, lam(I, lambda y: call(maps["uka"], call(g, y)))))
    compare("exceptional answer", normal, residual, Y, local, {"Y", "A", "B"})
    ensure(("vkb", "ukb") in steps and ("vhb", "ugb") in steps and
           all((v == "vkb") == (u == "ukb") for v, u in steps), steps)
    print("shared cancellations", steps)

    def project(x, a, wrong=False):
        rtype = slot(a)
        pair = all_t(lambda c: arr(arr(x, rtype, c), c))
        fst = lam(pair, lambda w: at(w, x, lam(x, lambda y: const(rtype, y))))
        snd = lam(pair, lambda w: at(w, rtype, const(x, identity(rtype))))
        put1 = lam(x, lambda y: gen(lambda c: lam(arr(x, rtype, c), lambda apply:
            call(apply, y, at(b, rtype)))))
        put2 = lam(rtype, lambda y: gen(lambda c: lam(arr(x, rtype, c), lambda apply:
            call(apply, at(b, x), y))))
        g0 = adapt(identity(rtype), pair, snd, put2)
        h1 = lam(end(pair), lambda op: call(service(a), adapt(op, rtype, put2, snd)))

        def bind(k0):
            chosen = lam(end(pair), lambda op:
                         call(k0, adapt(op, x, put1, fst)))
            return run(pair, a, h1, g0, chosen,
                       const(pair, at(b, pair)) if wrong else identity(pair))
        return lam(keep(a, x), bind)

    def result(bad):
        enc = gen(lambda a: gen(lambda x: project(x, a, bad)))
        typ = all_t(lambda a: all_t(lambda x: arr(keep(a, x), a)))
        typed(enc, typ)
        return at(at(enc, Y), t, key(Y, g))

    test("kept k only", result(False))
    changed("dropped retained wire", result(True), expected, Y, ctx, {"Y"})


def direct():
    # Both slots receive Y. Neither leaves an exposed bridge.
    test("bare but direct", call(identity(Y), at(p, Y, g)))
    out, vb, ua, ub = (("v", name) for name in ("out", "vb", "ua", "ub"))
    local = ctx | {"out": arr(A, Y), "vb": arr(B, Y),
                   "ua": arr(Y, A), "ub": arr(Y, B)}
    marked = call(out, call(ua, call(vb, call(ub, at(p, Y, g)))))
    ensure(f.infer(marked, {"Y", "A", "B"}, local) == Y, "bare")
    steps = []
    red = reduce_pair(marked, {("out", "ua"), ("vb", "ub")}, steps)
    ensure(set(steps) == {("out", "ua"), ("vb", "ub")}, "missing direct pair")
    test("direct with two cancellations", red)


if __name__ == "__main__":
    switch()
    two_sides()
    direct()
    readers(True)
    readers(False)
    print("typed checks", f.checks, "cached contractions", f.steps)
