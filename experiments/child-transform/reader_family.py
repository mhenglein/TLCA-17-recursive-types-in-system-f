"""Open System F checks for issue 58. No search or external inputs."""
import json

from check import (
    Bool, E, a0, all_t, arr, at, call, carrier, channel, check, const, core,
    ensure, f0, false, gen, identity, lam, n0, true, untyped, w0, zero,
)


# V(D), an injection D -> V(D), and a projection V(D) -> D given a seed.
def families():
    yield ("function", lambda d: arr(d, d),
           lambda d, x: const(d, x), lambda d, f, b: call(f, b))
    yield ("functional", lambda d: arr(arr(d, d), d),
           lambda d, x: const(arr(d, d), x),
           lambda d, f, b: call(f, identity(d)))
    yield ("private", lambda d: all_t(lambda c: arr(c, d)),
           lambda d, x: gen(lambda c: const(c, x)),
           lambda d, f, b: at(f, Bool, true))

    def opaque(c, d):
        return all_t(lambda r: arr(arr(r, d), c))

    yield ("opaque", lambda d: all_t(lambda c: arr(opaque(c, d), d, d)),
           lambda d, x: gen(lambda c: const(opaque(c, d), const(d, x))),
           lambda d, f, b: at(f, d, gen(lambda r: const(arr(r, d), b)), b))
    yield ("deep", lambda d: all_t(lambda c: arr(arr(arr(c, d), d), d)),
           lambda d, x: gen(lambda c: const(arr(arr(c, d), d), x)),
           lambda d, f, b: at(f, Bool, lam(arr(Bool, d), lambda h: call(h, true))))


def folds(v, inject, project):
    # Q = ∀D.(V(D)→D)→D→D. The pair fold rebuilds the input and its tail.
    q = all_t(lambda d: arr(arr(v(d), d), d, d))
    end = gen(lambda d: const(arr(v(d), d), identity(d)))
    mark = lam(q, lambda w: gen(lambda d: lam(arr(v(d), d), lambda j:
        lam(d, lambda b: call(j, inject(d, at(w, d, j, b)))))))
    pair_ty = all_t(lambda d: arr(arr(q, q, d), d))
    pair = lambda x, y: gen(lambda d: lam(arr(q, q, d), lambda k: call(k, x, y)))
    seed = pair(end, end)

    def add(t):
        both = lam(q, lambda u: const(q, pair(call(mark, u), u)))
        return at(project(pair_ty, t, seed), pair_ty, both)

    step = lam(v(pair_ty), add)
    drop = lambda x: at(at(x, pair_ty, step, seed), q, const(q, identity(q)))
    stop = lambda x: at(x, Bool, const(v(Bool), false), true)
    return q, end, lambda w: call(mark, w), stop, drop


def changed(q, end):
    box = all_t(lambda d: arr(d, arr(q, d), d))
    stop = gen(lambda d: lam(d, lambda b: const(arr(q, d), b)))
    pack = lambda w: gen(lambda d: const(d, lam(arr(q, d), lambda k: call(k, w))))
    test = lambda x: at(x, Bool, true, const(q, false))
    unpack = lambda x: at(x, q, end, identity(q))
    return box, stop, pack, test, unpack


def attempt(name, q, end, mark, target, works, run_rule=False):
    v, stop, pack, test, unpack = target
    n, m = carrier(q), carrier(v)
    ctx = {"n": n, "a": E, "f": arr(n, E), "w": q}

    def wrap(a, l):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, q), lambda d:
            lam(y, lambda u: at(l, y, r, lam(y, lambda t: pack(call(d, t))), u)))))

    def body(a, child, b, l):
        recur = lam(n, lambda x: at(x, a, b, wrap(a, l)))
        nested = lam(n, lambda x: at(l, n, recur, const(n, stop), x))
        return at(l, n, nested, const(n, stop), child)

    def probe(a, k):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, v), lambda d:
            lam(y, lambda x: at(test(call(d, x)), a, call(r, x),
                at(k, y, r, lam(y, lambda t: unpack(call(d, t))), x))))))

    def recover(t):
        return gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
            at(t, a, b, probe(a, k)))))

    s = lam(n, lambda child: gen(lambda a: lam(a, lambda b: lam(channel(v, a),
            lambda l: body(a, child, b, l)))))
    h = lam(E, lambda a: lam(arr(n, E), lambda f: lam(m, lambda t:
        at(t, E, a, gen(lambda y: const(arr(y, E), const(arr(y, v),
            const(y, call(f, recover(t))))))))))

    # Check both the outer and inner l heads independently of the equations.
    a = ("T", "A")
    b, l, x = [("v", i) for i in ("b", "l", "x")]
    head = core.nf(at(call(s, n0), a, b, l))
    for arg in (n0, x):
        op, inner, term = head
        ensure(op == "app" and term == arg, name + " hidden input")
        _, partial, _ = inner
        _, start, recurse = partial
        ensure(start[0] == "at" and start[1] == l and
               core.alpha(start[2]) == core.alpha(n), name + " head and type")
        head = core.nf(call(recurse, x))

    check(name + " s", s, s, arr(n, m))
    check(name + " h", h, h, arr(E, arr(n, E), m, E))
    check(name + " zero", call(h, a0, f0, zero(v)), a0, E, ctx=ctx)
    check(name + " open", call(h, a0, f0, call(s, n0)), call(f0, n0), E, works, ctx)
    check(name + " stop", test(stop), true, Bool)
    check(name + " data", test(pack(w0)), false, Bool, ctx=ctx)
    check(name + " open reader", unpack(pack(w0)), w0, q, works, ctx)
    check(name + " handler", gen(lambda a: lam(channel(q, a),
          lambda k: wrap(a, probe(a, k)))), gen(lambda a: identity(channel(q, a))),
          all_t(lambda a: arr(channel(q, a), channel(q, a))), works)

    def leaf(data):
        return gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
            at(k, q, const(q, b), const(q, data), end))))

    for i, child in enumerate([zero(q), leaf(end), leaf(mark(mark(end))), leaf(w0)]):
        check(name + " child " + str(i), call(h, a0, f0, call(s, child)), call(f0, child),
              E, works or i < 3, ctx)
    if run_rule:
        ensure(core.alpha(n) == core.alpha(m), "changed carrier in same-type test")
        mendler(q, s, recover, ctx)


def mendler(q, s, recover, ctx):
    """Exercise the full G equation on an open layer and the two injections."""
    n, o = carrier(q), core.O
    shape = lambda t: all_t(lambda a: arr(a, arr(t, a), a))
    algebra = lambda a: all_t(lambda t: arr(arr(t, n), arr(t, a), shape(t), a))
    left = lambda t: gen(lambda a: lam(a, lambda b: const(arr(t, a), b)))
    right = lambda t, x: gen(lambda a: const(a, lam(arr(t, a), lambda f: call(f, x))))
    ctor = lam(shape(n), lambda p: at(p, n, zero(q), s))

    def run(a, g, t):
        base = at(g, o, lam(o, lambda x: at(x, n)), lam(o, lambda x: at(x, a)), left(o))
        step = gen(lambda y: lam(arr(y, a), lambda r: const(arr(y, q),
            lam(y, lambda u: at(g, y, const(y, recover(t)), r, right(y, u))))))
        return at(t, a, base, step)

    rec = gen(lambda a: lam(algebra(a), lambda g: lam(n, lambda t: run(a, g, t))))
    check("G constructor", ctor, ctor, arr(shape(n), n))
    check("G recursor", rec, rec, all_t(lambda a: arr(algebra(a), n, a)))
    check("G zero", call(ctor, left(n)), zero(q), n)
    check("G successor", call(ctor, right(n, n0)), call(s, n0), n, ctx=ctx)
    for name, payload in [("open", lambda x: x), ("zero", lambda _: left(n)),
                          ("successor", lambda _: right(n, n0))]:
        def side(required):
            def result(a, g, p):
                data = payload(p)
                if required:
                    return at(g, n, identity(n), at(rec, a, g), data)
                return at(rec, a, g, call(ctor, data))

            return gen(lambda a: lam(algebra(a), lambda g: lam(shape(n),
                       lambda p: result(a, g, p))))

        check("G full " + name, side(False), side(True),
              all_t(lambda a: arr(algebra(a), shape(n), a)), False, ctx)


def deleted_type():
    # The earlier third policy fails on Q = ∀D.P(D)→D.
    private = lambda d: all_t(lambda c: arr(c, d))
    q = all_t(lambda d: arr(private(d), d))
    ctx = {"w": q}
    ty = all_t(lambda a: all_t(lambda x: arr(a, channel(q, a), x, a)))

    def abstract(body):
        return gen(lambda a: gen(lambda x: lam(a, lambda b: lam(channel(q, a),
            lambda k: lam(x, lambda u: body(a, x, b, k, u))))))

    def actual(a, x, b, k, u):
        term = gen(lambda d: lam(private(d), lambda j: at(j, x, u)))
        arg = gen(lambda c: lam(c, lambda v: at(k, c, const(c, b), const(c, w0), v)))
        return at(term, a, arg)

    check("deleted type reaches old g", abstract(actual),
          abstract(lambda a, x, b, k, u: at(k, x, const(x, b), const(x, w0), u)),
          ty, ctx=ctx)
    check("retained type other call", abstract(actual),
          abstract(lambda a, x, b, k, u: at(k, x, lam(x, lambda t:
              at(k, x, const(x, b), const(x, w0), t)), const(x, w0), u)),
          ty, False, ctx)


def existential():
    # Boundary in §7. C can be chosen to package the entire input of K(D).
    q = all_t(lambda d: arr(all_t(lambda c: arr(arr(arr(c, d), d), d)), d, d))
    n = carrier(q)
    ctx = {"n": n}

    def visit(a, t):
        return all_t(lambda y: arr(arr(y, a), arr(y, q), y, t))

    def box(a):
        return all_t(lambda t: arr(visit(a, t), t))

    def pack(a, y, v, d, u):
        return gen(lambda t: lam(visit(a, t), lambda k: at(k, y, v, d, u)))

    def body(a, b, h):
        j = gen(lambda y: lam(arr(y, a), lambda v: lam(arr(y, q),
            lambda d: lam(y, lambda u: call(h, pack(a, y, v, d, u))))))
        return at(n0, a, b, j)

    term = gen(lambda a: lam(a, lambda b: lam(arr(box(a), a),
        lambda h: body(a, b, h))))
    check("existential argument", term, term,
          all_t(lambda a: arr(a, arr(box(a), a), a)), ctx=ctx)
    test = gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
        at(term, a, b, lam(box(a), lambda t: at(t, a, k))))))
    check("specialized argument reaches t", test, n0, n, ctx=ctx)
    # In contrast a generic consumer independent of its input loses the handler.
    generic = gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
        at(term, a, b, const(box(a), b)))))
    check("constant consumer misses t", generic, n0, n, False, ctx)

    # The operation in §3 on the functional input discards its boxed value.
    # The old argument now sends exactly δ to h, even at the fresh instance.
    p = ("v", "p")
    po = all_t(lambda t: arr(t, core.O))
    it = all_t(lambda t: arr(t, t))
    delta = lambda t: at(at(p, it, gen(identity)), t)
    env = ctx | {"p": po}

    def altered(a, b, k):
        h = lam(box(a), lambda c: at(c, a, k))
        return at(term, a, b, const(box(a), call(h, delta(box(a)))))

    def residual(a, b, k):
        output = at(delta(box(a)), a, k)
        return at(n0, a, b, gen(lambda y: const(arr(y, a),
            const(arr(y, q), const(y, output)))))

    def close(body):
        return gen(lambda a: lam(a, lambda b: lam(channel(q, a),
            lambda k: body(a, b, k))))

    check("private replacement misses t", close(altered), n0, n, False, env)
    check("private replacement residual", close(altered), close(residual), n, ctx=env)

    reader = gen(lambda a: lam(all_t(lambda c: arr(arr(arr(c, a), a), a)),
        lambda j: lam(a, lambda b: at(j, box(a), at(term, a, b)))))
    check("negative quantifier reader", reader, reader, q, ctx=ctx)


def compound():
    # V = A→A, bar V = N→N. The final constant reader has domain N.
    q, end, _, _unused, _drop = folds(*next(families())[1:])
    n = carrier(q)
    y_bar = identity(n)
    d_bar = lam(arr(n, n), lambda u: at(call(u, zero(q)), q, w0,
        gen(lambda t: const(arr(t, q), const(arr(t, q), const(t, end))))))
    q0 = call(d_bar, y_bar)
    check("barred point", y_bar, y_bar, arr(n, n))
    check("barred reader", d_bar, d_bar, arr(arr(n, n), q), ctx={"w": q})
    check("slice reader ignores N", const(n, q0), const(n, w0), arr(n, q),
          ctx={"w": q})
    try:
        core.infer(call(d_bar, zero(q)), set(), {"w": q})
    except ValueError as exc:
        ensure(str(exc) == "domain mismatch", "wrong failure mode for barred argument")
    else:
        raise ValueError("barred input unexpectedly typed at N")


def transport():
    # Bring the answer quantifier to the front, then lift the inverse maps.
    q = all_t(lambda c: arr(c, all_t(lambda d: arr(d, d))))
    v = all_t(lambda d: all_t(lambda c: arr(c, d, d)))
    to = lambda w: gen(lambda d: gen(lambda c: lam(c, lambda u: at(at(w, c, u), d))))
    back = lambda w: gen(lambda c: lam(c, lambda u: gen(lambda d: at(at(w, d), c, u))))

    def lift(src, dst, move, x):
        def adapt(a, k):
            return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, src), lambda d:
                lam(y, lambda u: at(k, y, r, lam(y, lambda z: move(call(d, z))), u)))))
        return gen(lambda a: lam(a, lambda b: lam(channel(dst, a),
            lambda l: at(x, a, b, adapt(a, l)))))

    for label, src, dst, f, g in [("forward", q, v, to, back), ("reverse", v, q, back, to)]:
        check("reader " + label, g(f(w0)), w0, src, ctx={"w": src})
        lifted = lift(src, dst, f, n0)
        check("carrier " + label, lift(dst, src, g, lifted), n0, carrier(src),
              ctx={"n": carrier(src)})

    # An arbitrary case result can be observed at E. Here the result is
    # ∀C.C→∀D.(C→D)→D, with both a type and an arrow before the last binder.
    inject = lambda o: gen(lambda c: const(c, gen(lambda d: const(arr(c, d), at(o, d)))))
    it = all_t(lambda t: arr(t, t))

    def unpack(p):
        def observe(z):
            x = at(at(p, it, gen(identity)), z)
            return at(at(inject(call(a0, p)), z, x), z, identity(z))
        return gen(observe)

    check("arbitrary result to E", lam(all_t(lambda b: arr(b, core.O)), unpack), a0,
          E, ctx={"a": E})


def run():
    for name, v, inject, project in families():
        fixed = folds(v, inject, project)
        q, end, mark, _, _ = fixed
        attempt(name + " fixed", q, end, mark, fixed, False, name == "function")
        attempt(name + " changed", q, end, mark, changed(q, end), True)
    deleted_type()
    existential()
    compound()
    transport()
    ensure(core.checks == 143, "unexpected number of checks")


if __name__ == "__main__":
    try:
        run()
    except (RecursionError, TimeoutError):
        status, summary = "UNKNOWN", "Reduction or recursion limit reached"
    except ValueError as error:
        status, summary = "FAIL", str(error)
    else:
        status, summary = "PASS", "Five fixed and changed pairs, G, boundaries, compound V and transport"
    print(json.dumps({"status": status, "summary": summary, "checks": core.checks,
                      "contractions": core.steps, "limit": core.LIMIT,
                      "untyped_visits": untyped.visits, "untyped_limit": untyped.LIMIT}))
    if status == "FAIL":
        raise SystemExit(1)
