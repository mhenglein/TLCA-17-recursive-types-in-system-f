"""Private slots, explicit wrappers, live fields and unmatched returns."""
from composition import Visits
from cps import Z, changed, layers
from specialization import I, b, pure, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)

z, h = ("v", "z"), ("v", "h")
old = all_t(lambda a: all_t(lambda x: arr(arr(x, a), arr(x, x), arr(a, x), a, a)))
env = {"z": I, "b": O}


def split(swap=False):
    return all_t(lambda a: all_t(lambda q: all_t(lambda p:
        arr(arr(q, a), arr(p, p if swap else q), arr(a, q if swap else p), a, a))))


def send(a, q, p):
    return lam(arr(q, a), lambda k: lam(arr(p, q), lambda m:
        lam(arr(a, p), lambda i: lam(a, lambda x:
            call(k, call(m, call(i, at(z, a, x))))))))


def tuple_wrap(w, swap=False):
    def change(a, q, p):
        c = all_t(lambda r: arr(arr(q, p, r), r))

        def pr(first, v):
            return at(v, q, lam(q, lambda t: const(p, t))) if first else at(v, p, const(q, identity(p)))

        def inj(first, v):
            return gen(lambda r: lam(arr(q, p, r), lambda l:
                call(l, v, at(b, p)) if first else call(l, at(b, q), v)))

        return lam(arr(q, a), lambda k: lam(arr(p, p if swap else q), lambda m:
            lam(arr(a, q if swap else p), lambda i:
                at(at(w, a), c, lam(c, lambda v: call(k, pr(True, v))),
                   lam(c, lambda v: inj(not swap, call(m, pr(False, v)))),
                   lam(a, lambda x: inj(swap, call(i, x)))))))
    return gen(lambda a: gen(lambda q: gen(lambda p: change(a, q, p))))


def diagonal(use_two, bare):
    def read(a):
        u = a if bare else arr(I, a)
        k = identity(a) if bare else lam(u, lambda t: call(t, unit))
        i = identity(a) if bare else lam(a, lambda t: const(I, t))
        v = at(at(h, a), u)
        return call(at(v, u) if use_two else v, k, identity(u), i)
    return gen(read)


def records(keep):
    def read(a):
        p = Z(a)
        q = Z(p)
        k = lam(q, lambda v: at(at(v, p, identity(p)), a, identity(a)))
        m = lam(p, lambda t: pure(p, t if keep else at(b, p)))
        return at(at(at(h, a), q), p, k, m, lam(a, lambda x: pure(a, x)))
    return gen(read)


def test(name, public, sender, reader, indices=None):
    ensure(alpha(f.infer(sender, set(), env)) == alpha(public), name+" encode")
    ensure(alpha(f.infer(reader, set(), {"h": public, "b": O})) == alpha(I), name+" decode")
    out = f.sub(reader, "h", sender)
    if indices is None:
        changed(name, out, z, I, env, set())
        return
    compare(name, out, z, I, env)
    log = Visits()
    log.expose(log.start(reader, public, sender), I, z)
    ensure(len(set(a for _, _, _, a in log.moves)) == len(log.moves), "linearity")
    ensure([(j, d) for _, j, d, _ in log.moves if j] ==
           list(zip(indices, (2, 1, 2, 1))), log.moves)
    ensure([c for c, _, _, _ in log.moves] == [0]*7+[1], log.moves)
    print(name, [(j,d) for _,j,d,_ in log.moves])


def pairing():
    one = gen(lambda a: gen(lambda x: send(a, x, x)))
    two = gen(lambda a: gen(lambda q: gen(lambda p: send(a, q, p))))
    for bare in (True, False):
        label = "bare" if bare else "private arrow"
        test(label, old, one, diagonal(False, bare), [1]*4)
        test(label+" paired", split(), tuple_wrap(one), diagonal(True, bare), [1,1,2,2])
        test(label+" wrong match", split(True), tuple_wrap(one, True), diagonal(True, bare))
    test("records", split(), two, records(True), [1,1,2,2])
    test("omit live field", split(), two, records(False))
    changed("wrap then collapse", gen(lambda a: gen(lambda x:
        at(at(at(tuple_wrap(h), a), x), x))), h, old, {"h": old, "b": O}, set())


if __name__ == "__main__":
    pairing()
    readers(True)
    readers(False)
    layers()
    print("checks", f.checks, "cached contractions", f.steps)
