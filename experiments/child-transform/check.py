"""Open System F controls for notes/child-transform.md. Requires Python 3.12."""
import json
from pathlib import Path
import sys

import untyped

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from positive_encoding import check as core
from positive_encoding.check import (
    Bool, E, L, N, R, W, Z, a0, all_t, arr, at, call, carrier,
    channel, const, context, ensure, f0, false, gen, identity, lam,
    n0, nil, true, w0, zero,
)


def check(name, lhs, rhs, ty, equal=True, ctx=None):
    ensure((untyped.normal(lhs) == untyped.normal(rhs)) == equal, name + " erasure")
    core.check(name, lhs, rhs, ty, equal, ctx)


def case_checks(name, m, z, s, h, works):
    check(name + " selector", h, h, arr(E, arr(N, E), m, E))
    check(name + " step", s, s, arr(N, m))
    check(name + " zero", call(h, a0, f0, z), a0, E, ctx=context)
    check(name + " open", call(h, a0, f0, call(s, n0)), call(f0, n0), E, works, context)


def flag(n):
    empty_step = gen(lambda y: const(arr(y, Bool), const(arr(y, W), const(y, false))))
    return at(n, Bool, true, empty_step)


def tag(n, x):
    return at(flag(n), Bool, flag(x), false)


def transform(q, pack):
    def adapt(a, n, k, x):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, W), lambda d:
            lam(y, lambda u: at(k, y, r,
                lam(y, lambda v: pack(tag(n, x), call(d, v))), u)))))

    return gen(lambda a: lam(N, lambda n: const(a, lam(channel(q, a), lambda k:
        lam(N, lambda x: adapt(a, n, k, x))))))


def repack(q):
    # J changes the hidden type X to the reading type q.
    return gen(lambda a: const(a, lam(channel(q, a), lambda k:
        gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, q), lambda d:
            lam(y, lambda x: at(k, q, const(q, call(r, x)), identity(q), call(d, x)))))))))


def supplied(q, make_call, read, builder=None):
    def use(a, b, k):
        return k if builder is None else at(builder, a, b, k)

    return lam(N, lambda n: gen(lambda a: lam(a, lambda b: lam(channel(q, a), lambda k:
        at(use(a, b, k), N, lam(N, lambda x: make_call(a, n, b, k, x)),
           at(read, a, n, b, k), n)))))


def successor(q, change, read, builder=None):
    return supplied(q, lambda a, n, b, k, x: at(x, a, b, at(change, a, n, b, k, x)),
                    read, builder)


def cases(q, restore):
    m = carrier(q)
    return lam(E, lambda a: lam(arr(N, E), lambda f: lam(m, lambda t:
        at(t, E, a, gen(lambda y: const(arr(y, E), lam(arr(y, q), lambda d:
            lam(y, lambda x: call(f, restore(t, call(d, x)))))))))))


def test(name, q, stop, pack, is_stop, unbox, works):
    def probe(a, k):
        return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, q), lambda d:
            lam(y, lambda x: at(is_stop(call(d, x)), a, call(r, x),
                at(k, y, r, lam(y, lambda v: unbox(call(d, v))), x))))))

    def recover(t, _):
        return gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
            at(t, a, b, probe(a, k)))))

    change = transform(q, pack)
    read = gen(lambda a: const(N, const(a, const(channel(q, a), const(N, stop)))))
    s = successor(q, change, read)
    h = cases(q, recover)
    if q == W:
        full_rule(s, recover)
    check(name + " typed T", change, change, all_t(lambda a:
          arr(N, a, channel(q, a), N, channel(W, a))))
    case_checks(name, carrier(q), zero(q), s, h, works)
    case_checks(name + " repack", carrier(q), zero(q),
                successor(q, change, read, repack(q)), h, works)
    check(name + " stop", is_stop(stop), true, Bool)
    check(name + " marked", is_stop(pack(tag(n0, n0), w0)), false, Bool, ctx=context)
    check(name + " open word", unbox(pack(tag(n0, n0), w0)), w0, W, works, context)
    # The word in the reader is constant here. The hidden instance is W.
    leaf = lambda w: gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
        at(k, W, const(W, b), const(W, w), nil))))
    check(name + " first bit", tag(Z, Z), true, Bool)
    check(name + " second bit", tag(Z, leaf(nil)), false, Bool)
    check(name + " first child matters", pack(tag(Z, Z), nil),
          pack(tag(leaf(nil), Z), nil), q, False)
    check(name + " call argument matters", pack(tag(Z, Z), nil),
          pack(tag(Z, leaf(nil)), nil), q, False)
    for i, n in enumerate([Z, leaf(nil), leaf(call(L, call(R, nil))), leaf(w0)]):
        check(name + " child " + str(i), call(h, a0, f0, call(s, n)), call(f0, n),
              E, works or i < 3, context)
    check(name + " full handler", gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
          at(change, a, n0, b, probe(a, k), n0)))),
          gen(lambda a: const(a, identity(channel(W, a)))),
          all_t(lambda a: arr(a, channel(W, a), channel(W, a))), works, context)


def full_rule(s, recover):
    """Compare one typed recursor attempt with the required two-map step."""
    o = core.O

    def shape(t):
        return all_t(lambda b: arr(b, arr(t, b), b))

    def step(y):
        return all_t(lambda x: arr(arr(x, N), arr(x, y), shape(x), y))

    left = lambda t: gen(lambda b: lam(b, lambda u: const(arr(t, b), u)))
    right = lambda t, x: gen(lambda b: const(b, lam(arr(t, b), lambda f: call(f, x))))
    constructor = lam(shape(N), lambda p: at(p, N, Z, s))

    def run(y, g, t):
        # Empty hidden type at zero. At a successor, try the recovered
        # predecessor as a constant map and the supplied call unchanged.
        base = at(g, o, lam(o, lambda x: at(x, N)), lam(o, lambda x: at(x, y)), left(o))
        handler = gen(lambda x: lam(arr(x, y), lambda r: const(arr(x, W),
            lam(x, lambda u: at(g, x, const(x, recover(t, None)), r, right(x, u))))))
        return at(t, y, base, handler)

    rec = gen(lambda y: lam(step(y), lambda g: lam(N, lambda t: run(y, g, t))))
    check("G constructor", constructor, constructor, arr(shape(N), N))
    check("G recursor", rec, rec, all_t(lambda y: arr(step(y), N, y)))
    check("G zero", call(constructor, left(N)), Z, N)
    check("G successor", call(constructor, right(N, n0)), call(s, n0), N, ctx=context)
    for name, payload in [
            ("variable", identity(shape(N))),
            ("zero", const(shape(N), left(N))),
            ("successor", const(shape(N), right(N, n0)))]:
        def side(required):
            def apply(y, g, p):
                data = call(payload, p)
                if required:
                    return at(g, N, identity(N), at(rec, y, g), data)
                return at(rec, y, g, call(constructor, data))

            return gen(lambda y: lam(step(y), lambda g: lam(shape(N), lambda p:
                       apply(y, g, p))))

        check("G full rule " + name, side(False), side(True),
              all_t(lambda y: arr(step(y), shape(N), y)), False, context)


def bigger():
    # Extra constructor carrying both the original word and the child bit.
    q = all_t(lambda b: arr(b, arr(W, Bool, b), b))
    stop = gen(lambda b: lam(b, lambda z: const(arr(W, Bool, b), z)))
    pack = lambda bit, w: gen(lambda b: const(b, lam(arr(W, Bool, b),
                              lambda f: call(f, w, bit))))
    is_stop = lambda v: at(v, Bool, true, const(W, const(Bool, false)))
    unbox = lambda v: at(v, W, nil, lam(W, lambda w: const(Bool, w)))
    test("changed carrier", q, stop, pack, is_stop, unbox, True)


def fixed():
    # L followed by L or R. Two drops work on closed words.
    pair_t = all_t(lambda b: arr(arr(W, W, b), b))
    pair = lambda u, v: gen(lambda b: lam(arr(W, W, b), lambda k: call(k, u, v)))
    step = lambda p: lam(pair_t, lambda t: at(t, pair_t,
        lam(W, lambda u: const(W, pair(call(p, u), u)))))
    drop = lam(W, lambda w: at(at(w, pair_t, step(L), step(R), pair(nil, nil)),
                                  W, const(W, identity(W))))
    pack = lambda bit, w: call(L, at(bit, W, call(L, w), call(R, w)))
    is_stop = lambda w: at(w, Bool, const(Bool, false), const(Bool, false), true)
    test("fixed carrier", W, nil, pack, is_stop,
         lambda w: call(drop, call(drop, w)), False)


def through_word():
    # Use the reader at the desired A. It supplies the right head n[A] b
    # but only an endomorphism can be passed to the fold at that instance.
    read = gen(lambda a: const(N, const(a, const(channel(W, a), lam(N, lambda x:
        gen(lambda b: lam(arr(b, b), lambda j: const(arr(b, b), lam(b, lambda e:
            at(x, b, e, gen(lambda y: lam(arr(y, b), lambda g:
                const(arr(y, W), lam(y, lambda u: call(j, call(g, u))))))))))))))))
    change = gen(lambda a: const(N, const(a, lam(channel(W, a), lambda k: const(N, k)))))
    s = successor(W, change, read)
    h = cases(W, lambda _, word: gen(lambda a: lam(a, lambda b:
              const(channel(W, a), at(word, a, identity(a), identity(a), b)))))
    case_checks("through word", N, Z, s, h, False)
    residual = gen(lambda a: lam(a, lambda b: const(channel(W, a), at(n0, a, b,
        gen(lambda y: lam(arr(y, a), lambda g:
            const(arr(y, W), lam(y, lambda u: call(g, u)))))))))
    check("through word residual", call(h, a0, f0, call(s, n0)), call(f0, residual),
          E, ctx=context)


def dependent_reader():
    # This tail uses n, b, k and x under a leading letter, at a compound
    # instance of x. A selector can ignore that tail but must restore k.
    pick = gen(lambda y: const(arr(y, W), lam(arr(y, W), lambda d:
               lam(y, lambda z: call(d, z)))))
    project = lam(N, lambda t: at(t, W, nil, pick))

    def tail(a, n, b, k, x):
        def body(t, e):
            u = arr(a, a, t)
            step = gen(lambda y: lam(arr(y, u), lambda r: const(arr(y, W),
                       lam(y, lambda z: call(r, z)))))
            answer = at(k, N, const(N, b), project, n)
            return call(at(x, u, const(a, const(a, e)), step), b, answer)

        return call(L, gen(lambda t: const(arr(t, t), const(arr(t, t),
                       lam(t, lambda e: body(t, e))))))

    read = gen(lambda a: lam(N, lambda n: lam(a, lambda b:
        lam(channel(W, a), lambda k: lam(N, lambda x: tail(a, n, b, k, x))))))
    check("dependent reader type", read, read,
          all_t(lambda a: arr(N, a, channel(W, a), N, W)))
    k = pick
    k2 = gen(lambda y: const(arr(y, W), const(arr(y, W), const(y, call(R, nil)))))
    q = at(read, W, n0, nil, k, n0)
    for name, other in [
        ("child", at(read, W, Z, nil, k, n0)),
        ("base", at(read, W, n0, w0, k, n0)),
        ("handler", at(read, W, n0, nil, k2, n0)),
        ("call input", at(read, W, n0, nil, k, Z)),
    ]:
        check("reader changes with " + name, q, other, W, False, context)
    check("reader prefix", at(q, Bool, const(Bool, true), identity(Bool), false),
          true, Bool, ctx=context)

    def restore(t, _):
        def select(a, b):
            return gen(lambda y: lam(arr(y, a), lambda r: lam(arr(y, W), lambda d:
                lam(y, lambda x: at(call(d, x), a,
                    const(a, call(r, x)), identity(a), b)))))

        return gen(lambda a: lam(a, lambda b:
            const(channel(W, a), at(t, a, b, select(a, b)))))

    change = transform(W, lambda bit, w: at(bit, W, call(L, w), call(R, w)))
    case_checks("dependent reader", N, Z,
                successor(W, change, read, repack(W)), cases(W, restore), False)


def follow_at(a):
    return gen(lambda y: lam(arr(y, a), lambda r:
               const(arr(y, W), lam(y, lambda x: call(r, x)))))


def take_call():
    return gen(lambda a: const(a, const(channel(W, a), follow_at(a))))


def extended():
    # The same handler simply follows the supplied call on its hidden input.
    follow = take_call()
    read = gen(lambda a: const(N, const(a, const(channel(W, a), const(N, nil)))))

    def recover(t, _):
        return gen(lambda a: lam(a, lambda b: lam(channel(W, a), lambda k:
            at(t, a, b, at(follow, a, b, k)))))

    h = cases(W, recover)
    change = transform(W, lambda bit, w: at(bit, W, call(L, w), call(R, w)))
    for name, make in [
        ("constant base", lambda a, n, b, k, x: b),
        ("changed base", lambda a, n, b, k, x:
            at(x, a, at(n, a, b, k), at(change, a, n, b, k, x))),
        ("enclosing child", lambda a, n, b, k, x:
            at(n, a, b, at(change, a, n, b, k, x))),
        ("compound answer", lambda a, n, b, k, x:
            call(at(x, arr(a, a), identity(a), follow_at(arr(a, a))), b)),
    ]:
        s = supplied(W, make, read)
        case_checks(name, N, Z, s, h, False)

    # No assumptions on v. The open equation here tests the representation
    # used in step 4, with no assertion that v has either case law.
    ty = arr(N, N)
    represent = lam(ty, lambda v: supplied(W, lambda a, n, b, k, x:
                    at(call(v, n), a, b, k), read, follow))
    check("arbitrary call represents v", represent, identity(ty), arr(ty, ty))


def bypass():
    # J returns the supplied call applied to its hidden argument.
    builder = take_call()
    change = gen(lambda a: const(N, const(a, lam(channel(W, a), lambda k: const(N, k)))))
    read = gen(lambda a: const(N, const(a, const(channel(W, a), const(N, nil)))))
    s = successor(W, change, read, builder)
    h = const(E, identity(arr(N, E)))
    check("bypass identity", s, identity(N), arr(N, N))
    check("bypass open", call(h, a0, f0, call(s, n0)), call(f0, n0), E, ctx=context)
    check("bypass zero fails", call(h, a0, f0, Z), a0, E, False, context)


if __name__ == "__main__":
    try:
        bigger()
        fixed()
        through_word()
        dependent_reader()
        bypass()
        extended()
        ensure(core.checks == 84, "unexpected number of checks")
    except (TimeoutError, RecursionError):
        status, summary = "UNKNOWN", "Reduction or recursion limit reached"
    except ValueError as error:
        status, summary = "FAIL", str(error)
    else:
        status, summary = "PASS", f"{core.checks} typed checks matched expected outcomes"
    print(json.dumps({"status": status, "summary": summary, "checks": core.checks,
                      "contractions": core.steps, "limit": core.LIMIT,
                      "untyped_visits": untyped.visits, "untyped_limit": untyped.LIMIT}))
