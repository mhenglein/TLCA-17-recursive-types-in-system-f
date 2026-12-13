"""Direct recursive calls starting with the handler. No external inputs."""
import json

from check import (
    Bool, E, L, N, R, W, Z, a0, all_t, arr, at, call, carrier,
    case_checks, cases, channel, check, const, context, core, ensure,
    f0, false, full_rule, gen, identity, lam, n0, nil, true, untyped,
    w0, zero,
)


def check_head(q):
    """Inspect Q[A] n b l x on five fresh variables, before any case test."""
    a = ("T", "A")
    n, b, handler, x = [("v", key) for key in ("n", "b", "l", "x")]
    body = core.nf(at(q, a, n, b, handler, x))
    inputs = []
    while body[0] in ("app", "at"):
        inputs.append((body[0], body[2]))
        body = body[1]
    ensure(body == handler, "Q must have head l")
    ensure([op for op, _ in inputs] == ["app", "app", "app", "at"], "Q spine")
    ensure(core.alpha(inputs[-1][1]) == core.alpha(N) and inputs[0][1] == x,
           "Q must call l at N with hidden input x")


def run_case(name, v, outer, inner, pack, follow, unpack, works):
    # The recursive call invokes l again, using a different stop word.
    def wrap(a, handler):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, W), lambda d:
            lam(y, lambda u: at(handler, y, r, lam(y, lambda z: pack(call(d, z))), u)))))

    def nested(a, b, handler, x):
        recur = lam(N, lambda t: at(t, a, b, wrap(a, handler)))
        return at(handler, N, recur, const(N, inner), x)

    q = gen(lambda a: const(N, lam(a, lambda b: lam(channel(v, a), lambda handler:
        lam(N, lambda x: nested(a, b, handler, x))))))
    check(name + " Q", q, q, all_t(lambda a: arr(N, a, channel(v, a), N, a)))
    check_head(q)

    def step(a, n, b, handler, variant):
        supplied = at(q, a, n, b, handler)
        if variant == "direct":
            return at(handler, N, supplied, const(N, outer), n)
        # Exercise both branches of the stop transfer's choice of V.
        hidden, value = (a, b) if variant == "atomic" else (arr(a, a), identity(a))
        return at(handler, hidden, const(hidden, call(supplied, n)),
                  const(hidden, outer), value)

    def probe(a, k):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, v), lambda d:
            lam(y, lambda u: at(follow(call(d, u)), a, call(r, u),
                at(k, y, r, lam(y, lambda z: unpack(call(d, z))), u))))))

    def restore(t, _):
        return gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
                   at(t, a, b, probe(a, k)))))

    h = cases(v, restore)
    check(name + " distinct stops", outer, inner, v, False)
    check(name + " outer call", follow(outer), true, Bool)
    check(name + " inner call", follow(inner), true, Bool)
    check(name + " data", follow(pack(w0)), false, Bool, ctx=context)
    check(name + " unpack variable", unpack(pack(w0)), w0, W, works, context)
    check(name + " whole handler",
          gen(lambda a: lam(channel(W, a), lambda k: wrap(a, probe(a, k)))),
          gen(lambda a: identity(channel(W, a))),
          all_t(lambda a: arr(channel(W, a), channel(W, a))), works)
    for variant in ("direct", "atomic", "compound"):
        s = lam(N, lambda n: gen(lambda a: lam(a, lambda b: lam(channel(v, a),
                lambda handler: step(a, n, b, handler, variant)))))
        case_checks(name + " " + variant, carrier(v), zero(v), s, h, works)
        if variant != "direct":
            continue
        if v == W:
            full_rule(s, restore)
        leaf = lambda w: gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
            at(k, W, const(W, b), const(W, w), nil))))
        for tag, child in [("zero", Z), ("empty", leaf(nil)),
                           ("letters", leaf(call(R, call(L, nil)))), ("variable", leaf(w0))]:
            check(name + " child " + tag, call(h, a0, f0, call(s, child)),
                  call(f0, child), E, works or tag != "variable", context)


def changed():
    v = all_t(lambda b: arr(b, b, arr(W, b), b))
    outer = gen(lambda b: lam(b, lambda u: const(b, const(arr(W, b), u))))
    inner = gen(lambda b: const(b, lam(b, lambda u: const(arr(W, b), u))))
    pack = lambda w: gen(lambda b: const(b, const(b, lam(arr(W, b), lambda d: call(d, w)))))
    follow = lambda v: at(v, Bool, true, true, const(W, false))
    unpack = lambda v: at(v, W, nil, nil, identity(W))
    run_case("changed", v, outer, inner, pack, follow, unpack, True)


def fixed():
    pair_type = all_t(lambda b: arr(arr(W, W, b), b))
    pair = lambda u, v: gen(lambda b: lam(arr(W, W, b), lambda k: call(k, u, v)))
    add = lambda p: lam(pair_type, lambda t: at(t, pair_type,
        lam(W, lambda u: const(W, pair(call(p, u), u)))))
    unpack = lambda w: at(at(w, pair_type, add(L), add(R), pair(nil, nil)),
                          W, const(W, identity(W)))
    follow = lambda w: at(w, Bool, const(Bool, false), const(Bool, true), true)
    run_case("fixed", W, nil, call(R, nil), lambda w: call(L, w), follow, unpack, False)


def hidden_input():
    # Two different hidden atoms. The value g_i can be the hidden input y
    # at A with set S_j for j != i. Replacing S_j by only T loses that y.
    def form(make):
        def bind(a, x, y, b, k, u, v):
            gx = at(k, x, const(x, b), const(x, w0), u)
            gy = at(k, y, const(y, b), const(y, nil), v)
            return make(a, b, gx, gy, at(n0, a, b, k))

        return gen(lambda a: gen(lambda x: gen(lambda y:
            lam(a, lambda b: lam(channel(W, a), lambda k:
                lam(x, lambda u: lam(y, lambda v: bind(a, x, y, b, k, u, v))))))))

    ty = all_t(lambda a: all_t(lambda x: all_t(lambda y:
               arr(a, channel(W, a), x, y, a))))
    y = form(lambda a, b, gx, gy, t: gx)
    check("y differs from t", y, form(lambda a, b, gx, gy, t: t), ty, False, context)
    check("y differs from other goal", y, form(lambda a, b, gx, gy, t: gy), ty, False, context)
    check("y equals excluded goal", y, form(lambda a, b, gx, gy, t: call(identity(a), gx)),
          ty, ctx=context)
    check("call can ignore y", form(lambda a, b, gx, gy, t: call(const(a, b), gx)),
          form(lambda a, b, gx, gy, t: b), ty, ctx=context)


def boundaries():
    # A word CAN return the forbidden f answer at Z. It cannot in general
    # pass every choice. The third policy in the argument changes Z.
    p = ("v", "p")
    po = all_t(lambda b: arr(b, core.O))
    ctx = context | {"p": po}
    bad = gen(lambda b: const(arr(b, b), const(arr(b, b),
              const(b, at(call(f0, n0, p), b)))))
    check("word depending on f", bad, bad, W, ctx=ctx)
    check("word reaches e", gen(lambda z: lam(z, lambda u:
          at(bad, z, identity(z), identity(z), u))),
          gen(lambda z: const(z, at(call(f0, n0, p), z))),
          all_t(lambda z: arr(z, z)), ctx=ctx)

    # Try to pass k into n via an endomorphism at the answer type.
    word = gen(lambda t: lam(arr(t, t), lambda j: const(arr(t, t), lam(t, lambda u:
        at(n0, t, u, gen(lambda y: lam(arr(y, t), lambda r: const(arr(y, W),
            lam(y, lambda v: call(j, call(r, v)))))))))))
    def attempt(a, b, k):
        j = lam(a, lambda t: at(k, a, identity(a), const(a, nil), t))
        return at(word, a, j, identity(a), b)

    check("word uses n", word, word, W, ctx=context)
    check("word misses t", gen(lambda a: lam(a, lambda b: lam(channel(W, a),
          lambda k: attempt(a, b, k)))), n0, N, False, context)
    # Outside (1), the identity successor satisfies only the next law.
    take_child = const(E, identity(arr(N, E)))
    check("identity successor", call(take_child, a0, f0, n0),
          call(f0, n0), E, ctx=context)
    check("identity zero", call(take_child, a0, f0, Z), a0, E, False, context)


if __name__ == "__main__":
    try:
        changed()
        fixed()
        boundaries()
        hidden_input()
        ensure(core.checks == 63, "unexpected number of checks")
    except (RecursionError, TimeoutError):
        status, summary = "UNKNOWN", "Reduction or recursion limit reached"
    except ValueError as error:
        status, summary = "FAIL", str(error)
    else:
        status, summary = "PASS", f"{core.checks} typed comparisons and both Q heads checked"
    print(json.dumps({"status": status, "summary": summary, "checks": core.checks,
                      "contractions": core.steps, "limit": core.LIMIT,
                      "untyped_visits": untyped.visits, "untyped_limit": untyped.LIMIT}))
