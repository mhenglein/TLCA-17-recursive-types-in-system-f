"""Single positive field and a pending private tail. Python 3.11+, no packages."""
from cps import Z, changed
from specialization import I, b
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure,
                    f, gen, identity, lam, readers)

Y = ("T", "Y")
p, h, z = (("v", name) for name in ("p", "h", "z"))
S = all_t(lambda u: all_t(lambda v: arr(u, v, v)))
R = all_t(lambda a: arr(all_t(lambda u: arr(u, a)), a))


def field(q):
    return arr(q, I)


def accept(a):
    return all_t(lambda q: arr(all_t(lambda u: arr(u, q)), field(q), a))


T = all_t(lambda a: arr(accept(a), a))


def store():
    return gen(lambda u: lam(u, lambda y: gen(lambda a:
        lam(all_t(lambda v: arr(v, a)), lambda k: at(k, u, y)))))


def run(s):
    # E opens the packet. Its first term argument brings a type.
    return lam(R, lambda w: at(w, I, gen(lambda u: lam(u, lambda y:
        gen(lambda v: lam(v, lambda t: call(at(at(s, u), v), y, t)))))))


def recover(st, r, drop=False):
    def body(u, v, y, t):
        packet = at(b, R) if drop else at(st, u, y)
        return at(call(r, packet), v, t)

    return gen(lambda u: gen(lambda v: lam(u, lambda y: lam(v, lambda t:
        body(u, v, y, t)))))


def make(src):
    return gen(lambda a: lam(accept(a), lambda k: at(src, a,
        lam(S, lambda t: at(k, R, store(), run(t))))))


def decode(term, tail):
    w = arr(I, Y) if tail else Y

    def deliver(r):
        val = call(h, r)
        return const(I, val) if tail else val

    k = gen(lambda q: lam(all_t(lambda u: arr(u, q)), lambda st:
        lam(field(q), lambda r: deliver(recover(st, r)))))
    value = at(term, w, k)
    return call(value, gen(identity)) if tail else value


def check():
    env = {"p": Z(S), "h": arr(S, Y), "z": S, "b": O}
    ensure(alpha(f.infer(make(p), set(), {"p": Z(S)})) == alpha(T), "encoder")
    pure = gen(lambda a: lam(arr(S, a), lambda k: call(k, z)))
    for tail in (False, True):
        name = "tail" if tail else "direct"
        check_open = changed if tail else compare
        check_open(name + " open p", decode(make(p), tail), at(p, Y, h), Y, env, {"Y"})
        compare(name + " isolated", decode(make(pure), tail), call(h, z), Y, env, {"Y"})

    # A genuine overapplied split, instantiating the outer Z(T) only.
    def extra(src):
        t = gen(lambda a: lam(arr(T, a), lambda k: call(k, make(src))))
        k = lam(T, lambda m: const(I, decode(m, False)))
        return call(at(t, arr(I, Y), k), gen(identity))

    compare("outer tail open p", extra(p), at(p, Y, h), Y, env, {"Y"})
    compare("outer tail isolated", extra(pure), call(h, z), Y, env, {"Y"})

    # At f, r has type P→I. Abstract that occurrence only.
    r = ("v", "r")
    ensure(alpha(f.infer(recover(store(), r), set(), {"r": field(R)})) ==
           alpha(S), "consumer")
    ensure(alpha(f.infer(run(z), set(), {"z": S})) == alpha(field(R)), "selected field")
    compare("selected domain", recover(store(), run(z)), z, S, env)
    changed("omit packet", recover(store(), run(z), True), z, S, env, set())


if __name__ == "__main__":
    check()
    readers(True)
    readers(False)
    print("checks", f.checks, "cached contractions", f.steps)
