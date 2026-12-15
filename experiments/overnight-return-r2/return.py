"""Small, deterministic open System F controls. Run from the root with Python -B."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "positive_encoding"))
import check as sf
from check import all_t, alpha, arr, at, call, const, ensure, gen, identity, lam, nf

types, terms = set(), {}
comparisons = 0


def atom():
    key = next(sf.ids)
    types.add(key)
    return ("T", key)


def term(ty):
    sf.wf(ty, types)
    key = next(sf.ids)
    terms[key] = ty
    return ("v", key)


def test(name, ty, actual, expected, same=True):
    global comparisons
    sf.wf(ty, types)
    for expr in (actual, expected):
        for candidate in (expr, nf(expr)):
            ensure(alpha(sf.infer(candidate, types, terms)) == alpha(ty), name + " typing")
    ensure((alpha(nf(actual)) == alpha(nf(expected))) == same, name + " comparison")
    print("PASS", name, "equal" if same else "distinct", sf.steps)
    comparisons += 1


def lams(domains, body, args=()):
    if not domains:
        return body(*args)
    return lam(domains[0], lambda u: lams(domains[1:], body, args + (u,)))


def comp(domain, f, g):
    return lam(domain, lambda x: call(f, call(g, x)))


@cache
def handler(a, y):
    return all_t(lambda z: arr(arr(z, a), y))


@cache
def G(a):
    return all_t(lambda y: arr(handler(a, y), y))


def pack(x, a, j):
    return gen(lambda y: lam(handler(a, y), lambda s: at(s, x, j)))


def mapped(source, target, f, q):
    return gen(lambda y: lam(handler(target, y), lambda h:
        at(q, y, gen(lambda z: lam(arr(z, source), lambda j:
            at(h, z, comp(z, f, j)))))))


O = sf.O
I = all_t(lambda a: arr(a, a))
B = arr(I, O, I)
b0 = const(I, lam(O, lambda o: at(o, I)))


@cache
def V(d, a):
    return all_t(lambda u: arr(u, arr(u, d), a))


def after(d, f, h):
    return gen(lambda u: lams([u, arr(u, d)], lambda z, k: call(f, at(h, u, z, k))))


def lift(d, f, reset=None):
    return gen(lambda u: lams([u, arr(u, d)], lambda z, k:
        call(f, call(k, z if reset is None else at(reset, u)))))


@cache
def Q(a):
    return all_t(lambda d: arr(V(d, a), arr(a, d), a))


def fields(x, a):
    return [arr(x, a), arr(x, Q(a)), G(x), B]


@cache
def H(a, result):
    return all_t(lambda x: arr(*fields(x, a), result))


def node(a, body):
    return gen(lambda x: lams(fields(x, a), lambda *args: body(x, *args)))


T = all_t(lambda a: arr(arr(B, a), H(a, a), a))
E = lam(B, lambda b: gen(lambda a: lam(arr(B, a), lambda e:
    const(H(a, a), call(e, b)))))
pi = lam(T, lambda t: at(t, B, identity(B), node(B, lambda x, r, n, p, b: b)))


def tag(p):
    return at(p, B, gen(lambda z: lam(arr(z, T), lambda j:
        lams([I, O], lambda d, o: call(pi, call(j, at(o, z)), d, o)))))


def move(a, d, f, g, v):
    return gen(lambda z: lams([V(z, a), arr(a, z)], lambda left, right:
        call(f, at(v, z, after(z, g, left), comp(d, right, f)))))


def shift(x, a, d, f, g, r, n, q, b):
    return (comp(x, f, r), lam(x, lambda u: move(a, d, f, g, call(n, u))), q, b)


def pull(a, d, f, g, h):
    return node(d, lambda x, *args: call(g, at(h, x, *shift(x, a, d, f, g, *args))))


def make_constructor(read_tag):
    def body(p, a, e, h):
        r = lam(T, lambda x: at(x, a, e, h))
        def relay(x, d, f, g):
            base_map = lam(d, lambda z: at(f, d, z, identity(d)))
            return at(f, d, at(x, d, comp(B, g, e), pull(a, d, base_map, g, h)), identity(d))

        n = lam(T, lambda x: gen(lambda d: lams([V(d, a), arr(a, d)], lambda f, g:
            relay(x, d, f, g))))
        return at(h, T, r, n, p, read_tag(p))
    return lam(G(T), lambda p: gen(lambda a:
        lams([arr(B, a), H(a, a)], lambda e, h: body(p, a, e, h))))


C = make_constructor(tag)


def K(s):
    return node(T, lambda x, r, n, q, b: call(C, mapped(x, T, comp(x, s, r), q)))


def transform(r, s):
    return lam(T, lambda x: call(r, at(x, T, E, K(s))))


J = lam(T, lambda x: at(x, T, E, K(identity(T))))


@cache
def step(y):
    return all_t(lambda x: arr(arr(x, T), arr(x, y), G(x), y))


def make_step(y, body):
    return gen(lambda x: lams([arr(x, T), arr(x, y), G(x)], lambda *args: body(x, *args)))


def setup(y, g, reset=None, extra=None):
    w = all_t(lambda d: arr(arr(y, T, d), d))

    def pair(l, r):
        return gen(lambda d: lam(arr(y, T, d), lambda h: call(h, l, r)))

    left = lam(w, lambda t: at(t, y, lam(y, lambda u: const(T, u))))
    right = lam(w, lambda t: at(t, T, const(y, identity(T))))
    seed = at(g, O, lam(O, lambda o: at(o, T)), lam(O, lambda o: at(o, y)),
              pack(O, O, identity(O)))
    F = lam(T, lambda t: pair(seed, t))
    e = comp(B, F, E)
    relay = lift(T, F if extra is None else comp(T, F, extra), reset)
    a = node(w, lambda x, r, n, q, b: pair(
        at(g, x, lam(x, lambda u: call(right, at(call(n, u), T, relay, right))), comp(x, left, r), q),
        call(C, mapped(x, T, comp(x, right, r), q))))
    return w, left, right, F, e, a


def recursor(y, g):
    w, left, _, _, e, a = setup(y, g)
    return lam(T, lambda t: call(left, at(t, w, e, a)))


Y, X = atom(), atom()
g, p, child, b = term(step(Y)), term(G(T)), term(T), term(B)
j, data = term(arr(X, T)), term(arr(X, B))


def basic():
    # Check closure independently, before adding any input or reducing C and R.
    R = gen(lambda y: lam(step(y), lambda k: recursor(y, k)))
    for obj, ty in [(C, arr(G(T), T)), (R, all_t(lambda y: arr(step(y), T, y)))]:
        ensure(alpha(sf.infer(obj, set(), {})) == alpha(ty), "closed operator")
    r = at(R, Y, g)
    answer = call(r, call(C, p))
    test("actual recursion", Y, answer, at(g, T, J, r, p))
    extra = term(arr(T, T))
    w, left, _, _, e, a = setup(Y, g, extra=extra)
    modified = lam(T, lambda z: call(left, at(z, w, e, a)))
    test("both factors in callback", Y, call(modified, call(C, p)),
         at(g, T, transform(extra, extra), modified, p))
    test("free callback changes J", arr(T, T), transform(extra, extra), J, False)
    test("full step", Y, answer, at(g, T, identity(T), r, p), False)
    test("free child", T, call(J, child), child, False)
    test("base", T, call(J, call(E, b)), call(E, b))
    test("free node", T, call(J, call(C, p)), call(C, mapped(T, T, J, p)))
    test("free node not fixed", T, call(J, call(C, p)), call(C, p), False)
    test("fresh tag", B, call(pi, call(C, p)), tag(p))
    tree = call(E, b)
    for i in range(4):
        test(f"tag depth {i}", B, call(pi, tree), b)
        tree = call(C, pack(T, T, const(T, tree)))
    wrap = pack(T, T, const(T, child))
    test("constant child", B, call(pi, call(C, wrap)), call(pi, child))
    test("constant tag loses child", B, call(pi, call(make_constructor(lambda _: b0), wrap)),
         call(pi, child), False)
    d = recursor(G(T), make_step(G(T), lambda x, i, r, q: mapped(x, T, i, q)))
    test("unspecialized decoder", G(T), call(d, call(C, p)), mapped(T, T, J, p))
    s = term(handler(T, Y))
    for used, label, same in [(j, "open map", False), (comp(X, E, data), "open leaves", True)]:
        encoded = call(C, pack(X, T, used))
        test(label, Y, at(call(d, encoded), Y, s), at(s, X, used), same)
    tree_map = comp(X, E, data)
    for i in range(3):
        test(f"family depth {i}", arr(X, T), comp(X, J, tree_map), tree_map)
        tree_map = lam(X, lambda u: call(C, pack(X, T, const(X, call(tree_map, u)))))


def replay():
    # A smaller leaf storing T alone. No type equality W=T is used.
    w, left, right, F, e, a = setup(Y, g)
    S = T
    o = term(O)

    def slots(n, result):
        return [arr(S, result), arr(B, result), H(layer(n), result)]

    @cache
    def layer(n):
        if n == 0:
            return S
        return all_t(lambda d: arr(*slots(n - 1, d), d))

    def inject(n, branch):
        return gen(lambda d: lams(slots(n - 1, d), branch))

    @cache
    def leaf(n):
        if n == 0:
            return identity(S)
        return lam(S, lambda x: inject(n, lambda l, b, h: call(l, x)))

    @cache
    def base(n):
        return lam(B, lambda x: inject(n, lambda l, b, h: call(b, x)))

    @cache
    def constructor(n):
        return node(layer(n - 1), lambda x, *args:
                    inject(n, lambda l, b, h: at(h, x, *args)))

    def apply_fields(n, target, h, forward, back):
        return node(layer(n), lambda x, *args:
                    at(h, x, *shift(x, target, layer(n), forward, back, *args)))

    @cache
    def up(n):
        if n == 0:
            return leaf(1)
        target = layer(n + 1)
        return lam(layer(n), lambda p: at(p, target, leaf(n + 1),
            const(B, at(o, target)), node(layer(n - 1), lambda *args: at(o, target))))

    @cache
    def down(n):
        if n == 0:
            return lam(layer(1), lambda p: at(p, S, identity(S),
                const(B, at(o, S)), node(S, lambda *args: at(o, S))))
        shrink = apply_fields(n, layer(n - 1), constructor(n), down(n - 1), up(n - 1))
        return lam(layer(n + 1), lambda p: at(p, layer(n), leaf(n), base(n), shrink))

    N = 2
    P = layer(N)
    # Pre-reduce the fixed constructors for smaller test terms.
    bp = nf(comp(B, down(N), base(N + 1)))
    ap = nf(node(P, lambda x, *args: call(down(N), at(constructor(N + 1), x, *args))))
    u = nf(comp(w, leaf(N), right))
    bad = const(S, call(F, call(E, b0)))

    for tag, maps in [("both", [F, F, F]), ("outer lost", [F, bad, F]),
                      ("inner lost", [bad, F, F])]:
        vs = [maps[0]]
        for i in range(1, N + 1):
            observe = apply_fields(i - 1, w, a, vs[-1], comp(w, leaf(i - 1), right))
            vs.append(lam(layer(i), lambda t: at(t, w, maps[i], e, observe)))
        for i in range(N):
            for k in range(i, N):
                vs[i] = comp(layer(k + 1), vs[i], down(k))
        witness = [nf(comp(T, right, comp(T, vi, comp(T, u, F)))) for vi in vs]
        R = [lam(T, lambda t: call(left, call(vi, at(t, P, bp, ap)))) for vi in vs]
        recovered = transform(witness[1], witness[0])
        test(tag + " return formula", Y, call(R[2], call(C, p)), at(g, T, recovered, R[1], p))
        test(tag + " J preserved", arr(T, T), recovered, J, tag == "both")
        test(tag + " full law", Y, call(R[2], call(C, p)),
             at(g, T, identity(T), R[2], p), False)


def endpoints():
    # Test each of the seven leading occurrences in the very same comparison.
    decoder_step = make_step(G(T), lambda x, i, r, q: mapped(x, T, i, q))
    w, left, _, _, e, a = setup(G(T), decoder_step)
    sig = term(handler(T, Y))
    o = term(O)
    family = lam(X, lambda x: call(C, pack(X, T, const(X, call(E, call(data, x))))))
    _, _, _, _, _, damaged = setup(G(T), decoder_step, reset=o)
    erased = at(call(left, at(call(C, pack(X, T, family)), w, e, damaged)), Y, sig)
    test("inner polymorphic return reset", Y, erased, at(sig, X, family), False)
    idw, reset = identity(w), const(w, at(o, w))
    names = ("base", "node", "r", "n", "f", "d", "result")
    for changed in ("none", *names):
        ub, uh, vr, vn, uf, vd, out = [reset if k == changed else idw for k in names]

        def transported(x, r, n, q, b):
            alt = lam(x, lambda z: gen(lambda t: lams([V(t, w), arr(w, t)],
                lambda f, d: call(vn, at(call(n, z), t, after(t, uf, f), comp(w, d, vd))))))
            return call(uh, at(a, x, comp(x, vr, r), alt, q, b))

        h = node(w, transported)

        def apply(map_arg):
            code = call(C, pack(X, T, map_arg))
            return at(call(left, call(out, at(code, w, comp(B, ub, e), h))), Y, sig)

        test("fixed family reset " + changed, Y, apply(family),
             at(sig, X, family), changed == "none")
        if changed == "none":
            test("unrestricted family", Y, apply(j), at(sig, X, j), False)


def components():
    # One interleaved disconnected component. The core receives fresh slots later.
    core = all_t(lambda l: arr(arr(l, l), l, l))
    padded = all_t(lambda a: all_t(lambda l: arr(arr(l, l), arr(a, a), l, l)))
    proj = lam(padded, lambda t: gen(lambda l: lam(arr(l, l), lambda k:
        at(at(t, O), l, k, identity(O)))))
    inc = lam(core, lambda z: gen(lambda a: gen(lambda l: lam(arr(l, l), lambda k:
        const(arr(a, a), at(z, l, k))))))
    z, t = term(core), term(padded)
    test("core projection", core, call(proj, call(inc, z)), z)
    test("detached slot changes", padded, call(inc, call(proj, t)), t, False)
    saved = call(proj, t)
    for _ in range(3):
        saved = call(proj, call(inc, saved))
    l = atom()
    k, x, y = term(arr(l, l)), term(l), term(l)
    test("late core slots", l, at(saved, l, k, x), at(at(t, O), l, k, identity(O), x))
    test("late slot cannot change", l, at(saved, l, k, x), at(saved, l, k, y), False)

    # A strictly positive occurrence in a domain, under two nested input edges.
    small = all_t(lambda l: arr(arr(l, l), l))
    large = all_t(lambda a: all_t(lambda l: arr(arr(arr(a, l), l), l)))
    unit = gen(lambda v: identity(v))
    project = lam(large, lambda t: gen(lambda l: lam(arr(l, l), lambda h:
        at(at(t, I), l, lam(arr(I, l), lambda f: call(h, call(f, unit)))))))
    include = lam(small, lambda t: gen(lambda a: gen(lambda l:
        lam(arr(arr(a, l), l), lambda h: at(t, l, lam(l, lambda z: call(h, const(a, z))))))))
    u, v = term(small), term(large)
    test("closed deletion", small, call(project, call(include, u)), u)
    operand = term(arr(arr(T, l), l))
    new_operand = lam(l, lambda z: call(operand, const(T, z)))
    cast = lam(arr(I, l), lambda f: call(operand, const(T, call(f, unit))))
    test("closed deletion transport", l, at(call(project, v), l, new_operand), at(at(v, I), l, cast))

    # Dual variance, with a default under a fresh binder.
    larger = all_t(lambda a: all_t(lambda l: arr(arr(arr(l, a), l), l)))
    smaller = all_t(lambda a: all_t(lambda l: arr(l, l)))
    o = term(O)
    pr = lam(larger, lambda t: gen(lambda a: gen(lambda l:
        lam(l, lambda z: at(at(t, a), l, const(arr(l, a), z))))))
    ins = lam(smaller, lambda t: gen(lambda a: gen(lambda l:
        lam(arr(arr(l, a), l), lambda h: at(at(t, a), l, call(h, const(l, at(o, a))))))))
    m, n = term(smaller), term(larger)
    test("negative deletion", smaller, call(pr, call(ins, m)), m)
    operand2 = term(arr(arr(l, T), l))
    cast2 = const(arr(l, T), call(operand2, const(l, at(o, T))))
    test("negative transport", l, at(at(call(ins, call(pr, n)), T), l, operand2),
         at(at(n, T), l, cast2))


def coloured():
    # Encode q_b(U) as tag_b -> U with a different free atom for each binder.
    # Only the marked maps connect this type to U. No tag inhabitant is used.
    tags, ops = set(), {}

    def typed(t, ty):
        ensure(alpha(sf.infer(t, types, terms)) == alpha(ty), "marked typing")

    def cross(ty, t, env=None, positive=True):
        if env is None:
            env = {}
        if ty[0] == "all":
            _, key, body = ty
            tag = atom()
            tags.add(tag)

            def cont(a):
                return cross(body, at(t, arr(tag, a)), {**env, key: (positive, tag, a)}, positive)
            return gen(cont)
        if ty[0] == "arr":
            _, dom, cod = ty
            arg = dom
            for name, (sign, tag, a) in env.items():
                arg = sf.sub(arg, name, a if sign == positive else arr(tag, a))
            return lam(arg, lambda h: cross(cod, call(t, cross(dom, h, env, not positive)),
                                            env, positive))
        sign, tag, a = env[ty[1]]
        if sign == positive:
            op = term(all_t(lambda z: arr(arr(tag, z), z)))
            ops[op] = ("v", tag)
        else:
            op = term(all_t(lambda z: arr(z, arr(tag, z))))
            ops[op] = ("u", tag)
        return at(op, a, t)

    def erase(t):
        if t in ops:
            return gen(identity)
        if t[0] == "arr" and t[1] in tags:
            return erase(t[2])
        return tuple(erase(a) if isinstance(a, tuple) else a for a in t)

    @cache
    def beta(t):
        r = sf.head(t)
        if r[0] == "v":
            return r
        if r[0] == "app":
            return call(beta(r[1]), beta(r[2]))
        if r[0] == "at":
            return at(beta(r[1]), r[2])
        return (*r[:-1], beta(r[-1]))

    def marked(t):
        if t[0] == "app" and t[1][0] == "at" and t[1][1] in ops:
            return t[1][1], t[1][2], t[2]
        return None

    def contract(t, pairs):
        m = marked(t)
        if m and ops[m[0]][0] == "v":
            other = marked(m[2])
            if other and ops[other[0]][0] == "u":
                ensure(ops[other[0]][1] == ops[m[0]][1] and
                       alpha(m[1]) == alpha(other[1]), "different tags")
                pairs.append((m[0], other[0], m[1]))
                return other[2]
        if t[0] == "v":
            return t
        if t[0] == "app":
            return call(contract(t[1], pairs), contract(t[2], pairs))
        if t[0] == "at":
            return at(contract(t[1], pairs), t[2])
        return (*t[:-1], contract(t[-1], pairs))

    def survivors(t):
        m = marked(t)
        if m:
            ensure(erase(m[1])[0] == "T", "compound at an unpaired operation")
            return [m[0]] + survivors(m[2])
        if t[0] == "v":
            return []
        if t[0] == "app":
            return survivors(t[1]) + survivors(t[2])
        return survivors(t[1] if t[0] == "at" else t[-1])

    # S has a vacuous binder, mixed signs, and a binder in an argument.
    S = all_t(lambda a: all_t(lambda _:
        arr(all_t(lambda z: arr(arr(z, a), arr(a, z), a)), arr(a, a), a)))
    def model(S):
        hty = lambda r: all_t(lambda b: arr(b, arr(b, handler(S, r), r), r))
        U = all_t(lambda r: arr(hty(r), r))
        seed = gen(identity)

        def open_at(t, r, f):
            return at(t, r, gen(lambda b: lams([b, arr(b, handler(S, r), r)],
                lambda z, k: call(k, z, f))))

        def store(n, x, j):
            def body(r, a):
                if n == 0:
                    return at(a, I, seed, const(I, lam(handler(S, r), lambda f: at(f, x, j))))
                return at(a, U, store(n - 1, x, j), lams([U, handler(S, r)],
                    lambda z, f: open_at(z, r, f)))
            return gen(lambda r: lam(hty(r), lambda a: body(r, a)))

        wrap = gen(lambda z: lam(arr(z, S), lambda j: store(0, z, j)))

        def read(t, y, h):
            return open_at(open_at(t, U, wrap), y, h)

        return U, store, read, open_at

    U, store, decode, _ = model(S)
    source, h = term(arr(X, S)), term(handler(S, Y))

    def read(t):
        return decode(t, Y, h)

    test("whole type both ways", Y, read(store(2, X, source)), at(h, X, source))
    for layers in [1, 3]:
        start = set(ops)
        code = store(2, X, source)
        for _ in range(layers):
            code = cross(U, code)
        active = set(ops) - start
        term_now, pairs = read(code), []
        typed(term_now, Y)
        for _ in range(30):
            before = len(pairs)
            term_now = contract(beta(term_now), pairs)
            typed(term_now, Y)
            if len(pairs) == before:
                break
        else:
            raise ValueError("missed normalization bound")
        live = survivors(term_now)
        ensure(set(live).union(*(set(p[:2]) for p in pairs)) == active, "unused endpoint")
        ensure(sum(alpha(erase(a)) == alpha(U) for _, _, a in pairs) == 3 * layers,
               "expected inner and both outer crossings at the entire type")
        type_arg = term_now[1][2]
        for _ in range(layers):
            ensure(type_arg[0] == "arr" and type_arg[1] in tags, "short crossing list")
            type_arg = type_arg[2]
        ensure(type_arg == X, "wrong hidden type")
        test(f"crossed {layers} times, {len(pairs)} pairs and {len(live)} unpaired",
             Y, erase(term_now), at(h, X, source))
        if layers == 1:
            o = term(O)
            for k, v in enumerate(sorted(active)):
                kind, tag = ops[v]
                replacement = gen(lambda z:
                    const(arr(tag, z), at(o, z)) if kind == "v" else const(z, at(o, arr(tag, z))))
                reset = sf.sub(read(code), v[1], replacement)
                typed(reset, Y)
                test(f"marked endpoint {k} lost", Y, erase(reset), at(h, X, source), False)


    small = arr(O, I)
    big, save, get, observe = model(small)
    inc = lam(small, lambda z: save(0, I, const(I, z)))
    proj = lam(big, lambda t: lam(O, lambda o:
        observe(t, I, gen(lambda z: lam(arr(z, small), lambda k: call(k, at(o, z), o))))))
    t0, entry, sig = term(small), term(arr(X, big)), term(handler(big, Y))
    test("smaller payload projection", small, call(proj, call(inc, t0)), t0)
    code = save(2, X, comp(X, proj, entry))
    observed = get(code, Y, gen(lambda z: lam(arr(z, small), lambda k:
        at(sig, z, comp(z, inc, k)))))
    test("actual reverse composite", Y, observed, at(sig, X, comp(X, inc, comp(X, proj, entry))))
    test("same carrier", Y, observed, at(sig, X, entry), False)


if __name__ == "__main__":
    basic()
    replay()
    components()
    endpoints()
    coloured()
    print(comparisons, "comparisons,", sf.steps, "cached contractions")
