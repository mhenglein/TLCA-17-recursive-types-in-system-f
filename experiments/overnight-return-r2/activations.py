"""Small open beta-eta checks for repeated activations. Run with python3.12 -B."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "positive_encoding"))
import check as sf
from check import all_t, alpha, arr, at, call, const, ensure, gen, identity, infer, lam, nf

types, terms, checked = set(), {}, 0


def atom():
    key = next(sf.ids)
    types.add(key)
    return ("T", key)


def free(t):
    sf.wf(t, types)
    key = next(sf.ids)
    terms[key] = t
    return ("v", key)


def check(name, ty, actual, expected, equal=True):
    global checked
    sf.wf(ty, types)
    for t in (actual, expected):
        for expression in (t, nf(t)):
            ensure(alpha(infer(expression, types, terms)) == alpha(ty), name + " typing")
    ensure((alpha(nf(actual)) == alpha(nf(expected))) == equal, name + " conversion")
    print("PASS", name, "equal" if equal else "distinct")
    checked += 1


def two(a, b, body):
    return lam(a, lambda f: lam(b, lambda g: body(f, g)))


def compose(a, f, g):
    return lam(a, lambda x: call(f, call(g, x)))


I = all_t(lambda z: arr(z, z))
unit = gen(identity)


@cache
def H(a, r):
    return all_t(lambda x: arr(arr(x, a), r))


@cache
def G(a):
    return all_t(lambda r: arr(H(a, r), r))


def pack(a, x, j):
    return gen(lambda r: lam(H(a, r), lambda s: at(s, x, j)))


def mapped(a, b, op, p):
    return gen(lambda r: lam(H(b, r), lambda s: at(p, r, gen(lambda x:
        lam(arr(x, a), lambda j: at(s, x, compose(x, op, j)))))))


@cache
def field(a):
    return all_t(lambda b: arr(arr(a, b), a))


S = all_t(lambda a: arr(arr(field(a), a), a))


@cache
def root(p, c, d):
    return arr(arr(d, p), arr(arr(c, d), d), d)


@cache
def leaf(p, c, d):
    return arr(arr(p, d), c)


@cache
def product(l, r):
    return all_t(lambda z: arr(arr(l, r, z), z))


def pair(l, r, x, y):
    return gen(lambda z: lam(arr(l, r, z), lambda k: call(k, x, y)))


def fst(l, r, t):
    return at(t, l, lam(l, lambda x: const(r, x)))


def snd(l, r, t):
    return at(t, r, const(l, identity(r)))


@cache
def method(p, c):
    return all_t(lambda d: product(root(p, c, d), leaf(p, c, d)))


@cache
def cont(p, r):
    return all_t(lambda c: arr(method(p, c), r))


W = all_t(lambda p: all_t(lambda r: arr(cont(p, r), r)))
T = G(W)


@cache
def store(p):
    return all_t(lambda z: arr(all_t(lambda b: arr(arr(p, b), z)), z))


def maker(z, p, c, d):
    def main(g, h):
        def run(w):
            open_code = lam(c, lambda t: at(t, d, gen(lambda b: lam(arr(p, b), lambda f:
                at(w, b, compose(d, f, g))))))
            return call(h, open_code)
        return at(z, d, lam(field(d), run))

    left = two(arr(d, p), arr(arr(c, d), d), main)
    right = lam(arr(p, d), lambda f: gen(lambda r:
        lam(all_t(lambda b: arr(arr(p, b), r)), lambda k: at(k, d, f))))
    return pair(root(p, c, d), leaf(p, c, d), left, right)


def to_w(z):
    return gen(lambda p: gen(lambda r: lam(cont(p, r), lambda k:
        at(k, store(p), gen(lambda d: maker(z, p, store(p), d))))))


def from_w(t, mode="compound"):
    def body(a, h):
        p = a if mode == "bare" else arr(I, a)
        up = identity(a) if mode == "bare" else lam(a, lambda x: const(I, x))
        down = identity(a) if mode == "bare" else lam(p, lambda f: call(f, unit))

        def use(c, m):
            left = fst(root(p, c, a), leaf(p, c, a), at(m, a))

            def inner(k, b, f):
                right = snd(root(p, c, b), leaf(p, c, b), at(m, b))
                return call(k, call(right, compose(p, f, down)))

            return call(left, up, lam(arr(c, a), lambda k: call(h, gen(lambda b:
                lam(arr(a, b), lambda f: inner(k, b, f))))))
        return at(at(t, p), a, gen(lambda c: lam(method(p, c), lambda m: use(c, m))))
    return gen(lambda a: lam(arr(field(a), a), lambda h: body(a, h)))


def alter(t, u, v, reset=False):
    # Transport the earlier P by the split i : P -> (I -> P), r : (I -> P) -> P.
    # Treat the repeated D by two free ordinary operations u and v.
    def body(p, r, k):
        pp = arr(I, p)
        put = lam(p, lambda x: const(I, x))
        take = lam(pp, lambda f: call(f, unit)) if not reset else const(pp, at(bottom, p))

        def entry(c, m, d):
            q = arr(label, d)
            up, down = at(u, d), at(v, d)
            left = root(p, c, d)
            right = leaf(p, c, d)

            def change(f, g):
                def adapt(h, k0):
                    h1 = compose(q, put, compose(q, h, down))
                    k1 = lam(arr(c, q), lambda a: call(up, call(k0, compose(c, down, a))))
                    return call(down, call(f, h1, k1))

                f0 = two(arr(d, p), arr(arr(c, d), d), adapt)
                g0 = lam(arr(p, d), lambda b: call(g, compose(pp, up, compose(pp, b, take))))
                return pair(left, right, f0, g0)

            return at(at(m, q), product(left, right), two(root(pp, c, q), leaf(pp, c, q), change))
        return at(at(t, pp), r, gen(lambda c: lam(method(pp, c), lambda m:
            at(k, c, gen(lambda d: entry(c, m, d))))))
    return gen(lambda p: gen(lambda r: lam(cont(p, r), lambda k: body(p, r, k))))


def expected(z, u, v):
    # No earlier P remains after cancellation. Both new operands keep their D tag.
    def body(a, h):
        qa = arr(label, a)

        def sub(w, b, f):
            qb = arr(label, b)
            arg = compose(qa, at(u, b), compose(qa, f, at(v, a)))
            return call(at(v, a), at(w, qb, arg))

        arg = lam(field(qa), lambda w: call(at(u, a), call(h, gen(lambda b:
            lam(arr(a, b), lambda f: sub(w, b, f))))))
        return call(at(v, a), at(z, qa, arg))
    return gen(lambda a: lam(arr(field(a), a), lambda h: body(a, h)))


label = atom()
bottom = free(sf.O)
up = free(all_t(lambda z: arr(z, arr(label, z))))
down = free(all_t(lambda z: arr(arr(label, z), z)))
z, payload = free(S), free(G(S))
encode = lam(S, to_w)
ensure(alpha(infer(encode, set(), {})) == alpha(arr(S, W)), "closed encoder")


def controls():
    x, y = atom(), atom()
    j, h = free(arr(x, S)), free(H(S, y))
    for mode in ("bare", "compound"):
        decode = lam(W, lambda w: from_w(w, mode))
        ensure(alpha(infer(decode, set(), {})) == alpha(arr(W, S)), "closed decoder")
        check(mode + " free z", S, call(decode, call(encode, z)), z)
        encoded = mapped(S, W, encode, payload)
        check(mode + " free package", G(S), mapped(W, S, decode, encoded), payload)
        code = mapped(S, W, encode, pack(S, x, j))
        check(mode + " open map", y, at(mapped(W, S, decode, code), y, h), at(h, x, j))
        crossed = alter(to_w(z), up, down)
        check(mode + " repeated binder", S, from_w(crossed, mode), expected(z, up, down))
        check(mode + " fresh maps stay", S, from_w(crossed, mode), z, False)
        check(mode + " earlier split damaged", S, from_w(alter(to_w(z), up, down, True), mode),
              expected(z, up, down), False)


if __name__ == "__main__":
    controls()
    print(checked, "comparisons,", sf.steps, "cached contractions")
