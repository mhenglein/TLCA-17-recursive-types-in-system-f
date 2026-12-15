"""Both sides of a retraction use records. Python 3.11+, no packages."""
from cps import Z, changed
from specialization import I, b, consumer, pure, unit, x
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure, f,
                    gen, identity, lam, readers)


def pack(a, z, mode):
    return const(I, z) if mode == "private" else pure(a, z)


def family(a, mode):
    return arr(I, a) if mode == "private" else Z(a)


def unpack(a, z, mode):
    if mode == "drop":
        return at(b, a)
    return call(z, unit) if mode == "private" else at(z, a, identity(a))


def check(label, s, t, enc, decode, ok):
    env = {"x": s, "b": O}
    ensure(alpha(f.infer(enc, set(), env)) == alpha(t), label + " encoder")
    ensure(alpha(f.infer(decode, set(), {"b": O})) == alpha(arr(t, s)), label + " decoder")
    (compare if ok else changed)(label, call(decode, enc), x, s, env, set())


def nested(em, dm):
    # The actual type of the inner record is Z(Z(U)) with both changes.
    t = all_t(lambda u: all_t(lambda a: arr(consumer(a), a, arr(a, u), u)))

    def field(u, a, k, z, m):
        q = family(a, em)
        unwrap = lam(q, lambda r: unpack(a, r, em))
        return at(x, u, call(m, at(k, q, unwrap, pack(a, z, em))))

    enc = gen(lambda u: gen(lambda a: lam(consumer(a), lambda k:
        lam(a, lambda z: lam(arr(a, u), lambda m: field(u, a, k, z, m))))))

    def body(h, u, y):
        p = family(u, dm)
        k = gen(lambda a: lam(arr(a, p), lambda l: lam(a, lambda z: call(l, z))))
        return at(at(h, u), p, k, pack(u, y, dm), lam(p, lambda r: unpack(u, r, dm)))

    dec = lam(t, lambda h: gen(lambda u: lam(u, lambda y: body(h, u, y))))
    check("nested " + em + " " + dm, I, t, enc, dec, "drop" not in (em, dm))


def higher(em, dm, wrong=False):
    # The recovered argument is a variable at Z(X), with all its type applications.
    s = all_t(lambda a: arr(Z(a), a))

    def offer(a, p):
        return all_t(lambda y: all_t(lambda q: arr(arr(a, q), arr(q, y), p, y)))

    t = all_t(lambda a: all_t(lambda p: arr(offer(a, p), p, a)))

    def forward(a, p, m, r, y, k):
        if em == "private":
            q = arr(I, y)
            l = lam(a, lambda z: const(I, call(k, z)))
            n = lam(q, lambda w: call(w, unit))
        else:
            q = Z(a)
            l = lam(a, lambda z: pure(a, z))
            n = lam(q, lambda w: at(w, y, k) if em != "drop" else at(b, y))
        return at(at(m, y), q, l, n, r)

    def encode(a, p, m, r):
        return at(x, a, gen(lambda y: lam(arr(a, y), lambda k:
            forward(a, p, m, r, y, k))))

    enc = gen(lambda a: gen(lambda p: lam(offer(a, p), lambda m:
        lam(p, lambda r: encode(a, p, m, r)))))

    def decode(h, a, v):
        p = family(Z(a), dm)

        def pass_on(y, q, l, n, r):
            g = unpack(Z(a), r, dm)
            if wrong:
                return call(at(g, arr(I, y),
                    lam(a, lambda z: const(I, call(n, call(l, z))))), unit)
            return at(g, y, lam(a, lambda z: call(n, call(l, z))))

        m = gen(lambda y: gen(lambda q: lam(arr(a, q), lambda l: lam(arr(q, y),
            lambda n: lam(p, lambda r: pass_on(y, q, l, n, r))))))
        return at(at(h, a), p, m, pack(Z(a), v, dm))

    dec = lam(t, lambda h: gen(lambda a: lam(Z(a), lambda v: decode(h, a, v))))
    check("higher " + em + " " + dm + (" wrong" if wrong else ""), s, t, enc, dec,
          not wrong and "drop" not in (em, dm))


if __name__ == "__main__":
    for e, d in (("private", "private"), ("private", "record"),
                 ("record", "private"), ("record", "record"),
                 ("record", "drop"), ("drop", "record")):
        nested(e, d)
        higher(e, d)
    higher("record", "record", True)
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
