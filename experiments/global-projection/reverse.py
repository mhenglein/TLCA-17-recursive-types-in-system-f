"""Two surviving neutral heads with changing type transfers. Python 3.11+."""
from cps import Z, changed
from deep import Y, direct, rule
from dependence import small
from specialization import I, pure, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)


def two_calls():
    # D uses one code site at B=Y (before j) and B=L (after j).
    j, p, z = (("v", name) for name in ("j", "p", "z"))
    s = I
    k = all_t(lambda a: arr(Z(s), arr(s, a), a))
    v = arr(k, Z(s), Y)
    run = gen(lambda a: lam(Z(s), lambda w: lam(arr(s, a), lambda h:
        at(w, a, h))))
    env = {"j": arr(Z(s), Y), "p": Z(s)}
    source = pure(s, unit)

    def send(bare):
        def late(r, q, a, g):
            if bare:
                return at(r, a, q, g)
            return call(at(r, arr(I, a), q,
                           lam(s, lambda u: const(I, call(g, u)))), unit)
        return lam(k, lambda r: lam(Z(s), lambda q:
            at(r, Y, source, const(s, call(j, gen(lambda a:
                lam(arr(s, a), lambda g: late(r, q, a, g))))))))

    for bare in (True, False):
        term = send(bare)
        ensure(alpha(f.infer(term, {"Y"}, env)) == alpha(v), "supplier")
        (compare if bare else changed)("open late bare " + str(bare),
            call(term, run, p), call(j, p), Y, env, {"Y"})
        # Testing the constructors alone misses the error on open p.
        sample = pure(s, z)
        compare("pure late bare " + str(bare), call(term, run, sample),
                call(j, sample), Y, env | {"z": s}, {"Y"})
    ensure(rule(v), "open test class")

    # An early copy can use I at the old site. Reusing it at the
    # second visit tests q on a projection and loses the neutral p.
    first = gen(lambda a: lam(Z(s), lambda w: lam(arr(s, a), lambda h:
        call(h, at(w, s, identity(s))))))
    copies = lam(k, lambda early: lam(k, lambda late:
        at(early, Y, source, const(s, call(j, gen(lambda a:
            lam(arr(s, a), lambda h: at(late, a, p, h))))))))
    for title, test, last in (("separate", compare, run), ("reuse", changed, first)):
        test(title, call(copies, first, last), call(j, p), Y, env, {"Y"})

    # Check the residual under a free L.
    a = ("T", "L")
    g = ("v", "g")
    compare("second answer", at(run, a, p, g), at(p, a, g), a,
            {"p": Z(s), "g": arr(s, a)}, {"L"})
    compare("continuation", call(identity(arr(s, a)), g), g, arr(s, a),
            {"g": arr(s, a)}, {"L"})


def shapes():
    reverse_only = all_t(lambda x: arr(Z(x), arr(x, I), x))
    ensure(not rule(reverse_only) and rule(arr(reverse_only, Y)), "new shape")
    for flag in (True, False):
        t = readers(flag)[2]
        print("reader meets reversed test", rule(arr(t, Y)))
    total = yes = new = 0
    for n in range(2, 13):
        for t in small(n):
            open_ok = rule(arr(t, Y))
            ensure(open_ok == direct(arr(t, O)), t)
            total += 1
            yes += open_ok
            new += open_ok and not rule(t)
            if total % 2000 == 0:
                f.free.cache_clear()
    print("cases, reversed class, extra over forward", total, yes, new)


if __name__ == "__main__":
    two_calls()
    shapes()
    print("checks", f.checks, "cached contractions", f.steps)
