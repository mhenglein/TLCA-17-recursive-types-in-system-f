"""Check concrete System F programs from notes/positive-encoding.md.

Python 3.11+, no packages. The syntax uses fresh names for both sorts. The
normalizer reduces only the instances below. A resource limit is UNKNOWN.
"""
from functools import cache
import json
from itertools import count

ids = count()
steps = 0
checks = 0
LIMIT = 20_000


def bind(kind, body, *annotations):
    name = next(ids)
    variable = ("T" if kind != "lam" else "v", name)
    return (kind, name, *annotations, body(variable))


def all_t(body):
    return bind("all", body)


def gen(body):
    return bind("gen", body)


def lam(t, body):
    return bind("lam", body, t)


def arr(t, *types):
    return ("arr", t, arr(*types)) if types else t


def call(f, *args):
    for x in args:
        f = ("app", f, x)
    return f


def at(f, t, *args):
    return call(("at", f, t), *args)


def alpha(t, env=()):
    op, *xs = t
    if op in ("T", "v"):
        x, = xs
        return (op, env.index(x)) if x in env else ("free", op, x)
    if op in ("all", "lam", "gen"):
        x, *ann, b = xs
        return (op, *(alpha(a, env) for a in ann), alpha(b, (x,) + env))
    return (op, *(alpha(x, env) for x in xs))


@cache
def free(t):
    op, *xs = t
    if op in ("T", "v"):
        return frozenset(xs)
    if op in ("all", "lam", "gen"):
        x, *ann, b = xs
        return (free(b) - {x}).union(*(free(a) for a in ann))
    return free(xs[0]) | free(xs[1])


@cache
def sub(t, x, u):
    if x not in free(t):
        return t
    op, *xs = t
    if op in ("T", "v"):
        return u
    if op in ("all", "lam", "gen"):
        y, *ann, b = xs
        if y in free(u):
            z = next(ids)
            b = sub(b, y, ("v" if op == "lam" else "T", z))
            y = z
        return (op, y, *(sub(a, x, u) for a in ann), sub(b, x, u))
    return (op, *(sub(a, x, u) for a in xs))


def ensure(ok, reason):
    if not ok:
        raise ValueError(reason)


def wf(t, types):
    match t:
        case ("T", x):
            ensure(x in types, "unbound type")
        case ("arr", a, b):
            wf(a, types)
            wf(b, types)
        case ("all", x, b):
            wf(b, types | {x})
        case _:
            raise ValueError("not a type")


def infer(t, types, terms):
    match t:
        case ("v", x):
            ensure(x in terms, "unbound variable")
            return terms[x]
        case ("lam", x, a, b):
            wf(a, types)
            return arr(a, infer(b, types, terms | {x: a}))
        case ("gen", x, b):
            # A closed combinator can occur inside a second copy of itself.
            # Rename its bound type before extending the current context.
            if x in types:
                z = next(ids)
                b, x = sub(b, x, ("T", z)), z
            ensure(all(x not in free(a) for a in terms.values()), "type escapes")
            return ("all", x, infer(b, types | {x}, terms))
        case ("app", f, x):
            a = infer(f, types, terms)
            ensure(a[0] == "arr", "non-function")
            ensure(alpha(a[1]) == alpha(infer(x, types, terms)), "domain mismatch")
            return a[2]
        case ("at", f, u):
            wf(u, types)
            a = infer(f, types, terms)
            ensure(a[0] == "all", "non-universal")
            return sub(a[2], a[1], u)
        case _:
            raise ValueError("not a term")


@cache
def head(t):
    global steps
    op, *xs = t
    if op not in ("app", "at"):
        return t
    f, x = xs
    f = head(f)
    if (op, f[0]) in (("app", "lam"), ("at", "gen")):
        steps += 1
        if steps > LIMIT:
            raise TimeoutError
        return head(sub(f[-1], f[1], x))
    return (op, f, x)


@cache
def nf(t):
    global steps
    op, *xs = head(t)
    if op == "v":
        return (op, *xs)
    if op in ("app", "at"):
        f, x = xs
        return (op, nf(f), nf(x) if op == "app" else x)
    x, *ann, b = xs
    b = nf(b)
    app, var = ("app", "v") if op == "lam" else ("at", "T")
    if b[0] == app and b[2] == (var, x) and x not in free(b[1]):
        steps += 1
        if steps > LIMIT:
            raise TimeoutError
        return b[1]
    return (op, x, *ann, b)


def passed(*parts):
    global checks
    checks += 1
    print("PASS", *parts)


def check(name, a, b, ty, equal=True, ctx=None):
    ctx = ctx or {}
    wf(ty, set())
    for t in ctx.values():
        wf(t, set())
    for u in (a, b):
        ensure(alpha(infer(u, set(), ctx)) == alpha(ty), name + " type")
        ensure(alpha(infer(nf(u), set(), ctx)) == alpha(ty), name + " normal type")
    same = alpha(nf(a)) == alpha(nf(b))
    ensure(same == equal, name + " conversion")
    passed(name, "equal" if same else "distinct normal forms")


def identity(t):
    return lam(t, lambda x: x)


def const(t, v):
    return lam(t, lambda _: v)


O = all_t(lambda a: a)
E = arr(all_t(lambda b: arr(b, O)), O)
Bool = all_t(lambda a: arr(a, a, a))
true = gen(lambda a: lam(a, lambda x: const(a, x)))
false = gen(lambda a: const(a, identity(a)))
W = all_t(lambda b: arr(arr(b, b), arr(b, b), b, b))
nil = gen(lambda b: const(arr(b, b), const(arr(b, b), identity(b))))


def letter(left):
    return lam(W, lambda w: gen(lambda b: lam(arr(b, b), lambda l:
        lam(arr(b, b), lambda r: lam(b, lambda z:
            call(l if left else r, at(w, b, l, r, z)))))))


L, R = letter(True), letter(False)


def channel(q, a):
    return all_t(lambda x: arr(arr(x, a), arr(x, q), x, a))


def carrier(q):
    return all_t(lambda a: arr(a, channel(q, a), a))


def zero(q):
    return gen(lambda a: lam(a, lambda b: const(channel(q, a), b)))


N = carrier(W)
Z = zero(W)
a0, f0, n0, w0 = (("v", i) for i in ("a", "f", "n", "w"))
context = {"a": E, "f": arr(N, E), "n": N, "w": W}


def case_checks(name, m, z, s, h, works):
    check(name + " selector", h, h, arr(E, arr(N, E), m, E))
    check(name + " step", s, s, arr(N, m))
    check(name + " zero", call(h, a0, f0, z), a0, E, ctx=context)
    check(name + " open", call(h, a0, f0, call(s, n0)), call(f0, n0), E, works, context)


def controls():
    # Blindly projecting the hidden child to N is ill typed.
    bad = lam(arr(N, E), lambda f: gen(lambda x: lam(x, lambda y: call(f, y))))
    try:
        infer(bad, set(), {})
    except ValueError as ex:
        ensure(str(ex) == "domain mismatch", "wrong rejection")
        passed("rejects hidden child at N")
    else:
        raise ValueError("accepted hidden child at N")
    # Check both eta laws and a type binder crossing a free variable.
    check("term eta", lam(N, lambda x: call(f0, x)), f0, arr(N, E), ctx=context)
    check("type eta", gen(lambda t: at(n0, t)), n0, N, ctx=context)
    outer, inner = next(ids), next(ids)
    u = sub(("all", inner, ("T", outer)), outer, ("T", inner))
    ensure(free(u) == {inner}, "captured a free type argument")
    passed("type substitution avoids capture")


def direct():
    read = lam(N, lambda n: at(n, W, nil, gen(lambda x: lam(arr(x, W), lambda r:
        const(arr(x, W), lam(x, lambda y: call(R, call(r, y))))))))
    s = lam(N, lambda n: gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
        at(k, N, lam(N, lambda x: at(x, a, b, k)), read, n)))))
    quote = lam(W, lambda w: at(w, N, identity(N), s, Z))
    h = lam(E, lambda a: lam(arr(N, E), lambda f: lam(N, lambda t:
        at(t, E, a, gen(lambda x: const(arr(x, E), lam(arr(x, W), lambda d:
            lam(x, lambda y: call(f, call(quote, call(d, y)))))))))))
    case_checks("live", N, Z, s, h, False)
    back = lambda t: call(quote, call(read, t))
    check("live residual", call(h, a0, f0, call(s, n0)), call(f0, back(n0)), E, ctx=context)
    check("round trip fixes zero", back(Z), Z, N)
    check("round trip commutes", back(call(s, n0)), call(s, back(n0)), N, ctx=context)
    t = Z
    for i in range(4):
        check("live numeral " + str(i), call(h, a0, f0, call(s, t)), call(f0, t), E, ctx=context)
        t = call(s, t)


def bypass():
    # A relay that ignores its reader and simply invokes the live call.
    # This is a counterexample to dropping the zero law for arbitrary builders.
    p = gen(lambda a: const(a, const(channel(W, a), gen(lambda x:
        lam(arr(x, a), lambda r: const(arr(x, W), lam(x, lambda y: call(r, y))))))))
    d = const(N, const(N, nil))
    s = lam(N, lambda n: gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
        at(at(p, a, b, k), N, lam(N, lambda x: at(x, a, b, k)), call(d, n), n)))))
    h = const(E, identity(arr(N, E)))
    check("bypass identity", s, identity(N), arr(N, N))
    check("bypass open", call(h, a0, f0, call(s, n0)), call(f0, n0), E, ctx=context)
    check("bypass zero fails", call(h, a0, f0, Z), a0, E, False, context)


def reroute(name, q, stop, push, base, drop, works):
    # s and h go between N(W) and N(q). An open input uses an arbitrary
    # reader d, so returning its value only at the current child is insufficient.
    m = carrier(q)

    def adapt(a, k):
        return gen(lambda x: lam(arr(x, a), lambda r: lam(arr(x, W), lambda d:
            lam(x, lambda y: at(k, x, r, lam(x, lambda v: call(push, call(d, v))), y)))))

    def probe(a, k):
        return gen(lambda x: lam(arr(x, a), lambda r: lam(arr(x, q), lambda d:
            lam(x, lambda y: at(call(base, call(d, y)), a, call(r, y),
                at(k, x, r, lam(x, lambda v: call(drop, call(d, v))), y))))))

    s = lam(N, lambda n: gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
        at(k, N, lam(N, lambda x: at(x, a, b, adapt(a, k))), const(N, stop), n)))))
    recover = lambda t: gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
        at(t, a, b, probe(a, k)))))
    h = lam(E, lambda a: lam(arr(N, E), lambda f: lam(m, lambda t:
        at(t, E, a, gen(lambda x: const(arr(x, E), const(arr(x, q),
            const(x, call(f, recover(t))))))))))
    check(name + " base", call(base, stop), true, Bool)
    check(name + " skip", call(base, call(push, w0)), false, Bool, ctx=context)
    check(name + " read", call(drop, call(push, w0)), w0, W, works, context)
    check(name + " handler", gen(lambda a: lam(channel(W, a), lambda k: adapt(a, probe(a, k)))),
          gen(lambda a: identity(channel(W, a))),
          all_t(lambda a: arr(channel(W, a), channel(W, a))), works)
    # A concrete observer extracts the remaining word equation from
    # the handler composite, even for the failed same-carrier candidate.
    pick = gen(lambda x: const(arr(x, W), lam(arr(x, W), lambda d:
        lam(x, lambda y: call(d, y)))))
    observed = at(adapt(W, probe(W, pick)), W, identity(W), identity(W), w0)
    check(name + " observer", observed, call(drop, call(push, w0)), W, ctx=context)
    case_checks(name, m, zero(q), s, h, works)
    # Specialize n to a probe packing the free w. This exposes the
    # offending subterm through the result type E, without a cast.
    child = gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
        at(k, W, const(W, b), identity(W), w0))))
    pack = lambda w: lam(all_t(lambda b: arr(b, O)), lambda p: at(p, W, w))
    f = lam(N, lambda n: pack(at(n, W, nil, pick)))
    check(name + " exposed", call(h, a0, f, call(s, child)),
          pack(call(drop, call(push, w0))), E, ctx=context)
    check(name + " required", call(f, child), pack(w0), E, ctx=context)


def changed():
    q = all_t(lambda a: arr(a, arr(W, a), a))
    stop = gen(lambda a: lam(a, lambda b: const(arr(W, a), b)))
    push = lam(W, lambda w: gen(lambda a: const(a, lam(arr(W, a), lambda f: call(f, w)))))
    base = lam(q, lambda v: at(v, Bool, true, const(W, false)))
    drop = lam(q, lambda v: at(v, W, nil, identity(W)))
    reroute("changed", q, stop, push, base, drop, True)


def same():
    pair_t = all_t(lambda b: arr(arr(W, W, b), b))
    pair = lambda x, y: gen(lambda b: lam(arr(W, W, b), lambda k: call(k, x, y)))
    step = lambda p: lam(pair_t, lambda t: at(t, pair_t,
        lam(W, lambda x: const(W, pair(call(p, x), x)))))
    last = const(W, identity(W))
    drop = lam(W, lambda w: at(at(w, pair_t, step(L), step(R), pair(nil, nil)), W, last))
    base = lam(W, lambda w: at(w, Bool, const(Bool, false), const(Bool, false), true))
    for i, w in enumerate([nil, call(L, nil), call(R, call(L, nil))]):
        check("word " + str(i), call(drop, call(L, w)), w, W)
    reroute("same", W, nil, L, base, drop, False)


if __name__ == "__main__":
    try:
        controls()
        direct()
        bypass()
        changed()
        same()
        ensure(checks == 43, "unexpected number of checks")
    except (TimeoutError, RecursionError):
        status, summary = "UNKNOWN", "Reduction or recursion limit reached"
    except ValueError as error:
        status, summary = "FAIL", str(error)
    else:
        status, summary = "PASS", f"{checks} program checks matched their expected outcomes"
    print(json.dumps({"status": status, "summary": summary, "checks": checks,
                      "contractions": steps, "limit": LIMIT}))
