"""Conditional compiler for issue 117. Only contract the stated premise once."""
from probe import (P, all_t, alpha, arr, at, call, ensure, f, gen, identity, lam,
                   lift as marked_type, mark, nf)


def pair_type(a, b):
    return all_t(lambda z: arr(arr(a, b, z), z))


def pair(a, b, u, v):
    return gen(lambda z: lam(arr(a, b, z), lambda h: call(h, u, v)))


def handler(t, y, body):
    return all_t(lambda x: arr(arr(x, t), arr(x, y), body(x), y))


def iterator(body):
    return all_t(lambda y: arr(all_t(lambda x: arr(arr(x, y), body(x), y)), y))


def marker(body, s, x):
    # Raw System F. Do not insert further markers into these quantifiers.
    return all_t(lambda y: arr(handler(pair_type(s, x), y, body), y, y))


def carrier(t, body):
    s = iterator(body)
    return pair_type(s, marked_type(t, lambda x: marker(body, s, x)))


# The only assumption. Check the exact redex, including both type arguments
# and the complete map. Leave all other uses of c and d opaque.
c, d = ('v', 'c'), ('v', 'd')


def expose(term, u, y):
    match f.head(term):
        case ('app', ('app', ('at', ('app', dec, arg), result), _), step) if dec == d:
            match f.head(arg):
                case ('app', ('app', ('at', enc, x), m), j) if enc == c:
                    ensure(alpha(result) == alpha(y) and alpha(x) == alpha(u), 'instances')
                    ensure(alpha(nf(j)) == alpha(identity(u)), 'first map')
                    return at(step, x, m, j)
    raise ValueError('no head instance of the premise')


def programs(u, body, c, d, rebuild):
    s = iterator(body)
    v = pair_type(s, u)

    def m(x):
        return marker(body, s, x)

    def none(x):
        return gen(lambda b: f.const(handler(pair_type(s, x), b, body), identity(b)))

    def fst(t):
        return at(t, s, lam(s, lambda a: f.const(u, a)))

    def snd(t):
        return at(t, u, f.const(s, identity(u)))

    def lift(x, j, t, rebuild):
        if rebuild:
            # Intentionally wrong on a variable. Product projections have no eta law.
            a = at(t, s, lam(s, lambda b: f.const(x, b)))
            b = at(t, x, f.const(s, identity(x)))
            return pair(s, u, a, call(j, b))
        return gen(lambda b: lam(arr(s, u, b), lambda h:
            at(t, b, lam(s, lambda a: lam(x, lambda z: call(h, a, call(j, z)))))))

    def run(b, h, t, rebuild):
        fallback = at(fst(t), b, gen(lambda z: lam(arr(z, b), lambda r:
            at(h, z, f.const(z, t), r))))

        def send(x, a, j):
            relay = gen(lambda z: lam(arr(z, pair_type(s, x)), lambda i:
                at(h, z, lam(z, lambda w: lift(x, j, call(i, w), rebuild)))))
            return at(a, b, relay, fallback)
        return at(call(d, snd(t)), b, none(b), gen(lambda x: lam(m(x),
            lambda a: lam(arr(x, u), lambda j: send(x, a, j)))))

    rec = gen(lambda b: lam(handler(v, b, body), lambda h:
        lam(v, lambda t: run(b, h, t, rebuild))))

    def construct(q):
        it = gen(lambda b: lam(all_t(lambda x: arr(arr(x, b), body(x), b)),
            lambda h: at(h, v, lam(v, lambda z: at(fst(z), b, h)), q)))
        node = gen(lambda b: lam(handler(v, b, body), lambda h:
            f.const(b, at(h, v, identity(v), at(rec, b, h), q))))
        return pair(s, u, it, at(c, u, node, identity(u)))
    return rec, lam(body(v), construct)


def test(name, body):
    # U stands for any translated T. The original T, c and d remain unknown.
    u, y = ('T', 'U'), ('T', 'Y')
    step, p = ('v', 's'), ('v', 'p')
    s = iterator(body)
    v = pair_type(s, u)

    def m(x):
        return marker(body, s, x)

    g = all_t(lambda b: arr(m(b), all_t(lambda x: arr(m(x), arr(x, u), b)), b))
    env = {'c': all_t(lambda x: arr(m(x), arr(x, u), u)), 'd': arr(u, g),
           's': handler(v, y, body), 'p': body(v)}
    types = {'U', 'Y', 'L'}

    def typed(term, ty):
        ensure(alpha(f.infer(term, types, env)) == alpha(ty), name + ' typing')

    for rebuild in (False, True):
        rec, ctor = programs(u, body, c, d, rebuild)
        typed(rec, all_t(lambda b: arr(handler(v, b, body), v, b)))
        typed(ctor, arr(body(v), v))
        h = at(rec, y, step)
        lhs = call(h, call(ctor, p))
        rhs = at(step, v, identity(v), h, p)
        mid = expose(lhs, u, y)
        for side in (lhs, mid, rhs):
            typed(side, y)
            typed(nf(side), y)
        ensure(alpha(nf(lhs)) != alpha(nf(rhs)), name + ' needed premise')
        ensure((alpha(nf(mid)) == alpha(nf(rhs))) == (not rebuild), name + ' conversion')
        f.passed(name, 'rebuilding projections fails' if rebuild else 'one premise suffices')


def parameters():
    # Concrete closed c,d for inspecting substitution only. As in fixed_only
    # these are deliberately *not* witnesses to the open premise.
    t = all_t(lambda z: arr(z, z))
    enc = gen(lambda x: f.const(arr(x, t), gen(identity)))
    dec = lam(t, lambda v: gen(lambda y:
        lam(all_t(lambda x: arr(arr(x, t), y)), lambda h:
            at(v, y, at(h, t, identity(t))))))

    def compile_inner(a):
        # Inner fixed point in μA.μZ.Pair(A,Z), with A still a parameter.
        def body(z):
            return pair_type(a, z)

        s = iterator(body)

        def m(z):
            return marker(body, s, z)

        n = gen(lambda z: gen(lambda y: f.const(handler(pair_type(s, z), y, body),
                                                identity(y))))
        u = marked_type(t, m)
        e, r = (mark(q, lambda _: n, {}, m) for q in (enc, dec))
        rec, ctor = programs(u, body, e, r, False)
        v = pair_type(s, u)
        for p, ty in [(rec, all_t(lambda b: arr(handler(v, b, body), v, b))),
                      (ctor, arr(body(v), v))]:
            # The only possible free name is the *type* parameter.
            ensure(f.free(p) <= f.free(a), 'unbound marker')
            ensure(alpha(f.infer(p, set(f.free(a)), {})) == alpha(ty), 'compiled type')
        return m(t), n, u, e, r, v, ctor, rec

    replacement = P(f.O)
    before, after = compile_inner(('T', 'L')), compile_inner(replacement)
    for field, v, w in zip(('M', 'n', 'U', 'marked c', 'marked d', 'V', 'C', 'R'),
                           before, after, strict=True):
        ensure(alpha(f.sub(v, 'L', replacement)) == alpha(w), field + ' substitution')
        f.passed('substitution before reduction in', field)


def necessity():
    # After using the original full recursion rule for G once.
    t, x, y = [('T', a) for a in ('T', 'X', 'Y')]

    def step_type(a, b):
        return all_t(lambda z: arr(arr(z, a), b))

    def g(a):
        return all_t(lambda b: arr(step_type(a, b), b))

    # Check the actual parsed type. Quantifiers do not change sign.
    def paths(a):
        if a == t:
            return ['']
        if a[0] == 'arr':
            return (['D' + p for p in paths(a[1])] +
                    ['R' + p for p in paths(a[2])])
        if a[0] == 'all' and a[1] != t[1]:
            return paths(a[2])
        return []

    ensure(paths(g(t)) == ['DDR'] and paths(step_type(t, y)) == ['DR'], 'polarity')
    f.passed('G has one occurrence along domain, domain, result')

    step = gen(lambda a: lam(arr(a, t), lambda j: f.const(arr(a, g(t)),
        lam(g(a), lambda q: gen(lambda b: lam(step_type(t, b), lambda h:
            at(q, b, gen(lambda z: lam(arr(z, a), lambda i:
                at(h, z, lam(z, lambda u: call(j, call(i, u)))))))))))))
    j, h, q = [('v', a) for a in ('j', 'h', 'q')]
    env = {'j': arr(x, t), 'h': step_type(t, y), 'q': g(t), 'd': arr(t, g(t))}

    def post(z):
        return at(step, t, identity(t), d, z)

    request = gen(lambda b: lam(step_type(t, b), lambda k: at(k, x, j)))
    for term, ty in [(step, handler(t, g(t), g)), (post(q), g(t)), (request, g(t))]:
        ensure(alpha(f.infer(term, {'T', 'X', 'Y'}, env)) == alpha(ty), 'necessity typing')
    ensure(nf(post(q)) == q, 'split after full law')
    ensure(nf(at(post(request), y, h)) == at(h, x, j), 'request after full law')
    f.passed('G step after one full-law use gives the split and (1)')


def fixed_only():
    # A decoder which always supplies [I] id fools the specialized version.
    i = all_t(lambda z: arr(z, z))
    ctor = gen(lambda x: f.const(arr(x, i), gen(identity)))

    def k(y):
        return all_t(lambda x: arr(arr(x, i), y))

    dec = f.const(i, gen(lambda y: lam(k(y), lambda h: at(h, i, identity(i)))))
    y, x = ('T', 'Y'), ('T', 'X')
    h, j = ('v', 'h'), ('v', 'j')
    env = {'h': k(y), 'j': arr(x, i)}

    def check(label, a, b, context, equal):
        for z in a, b, nf(a), nf(b):
            ensure(f.infer(z, {'X', 'Y'}, context) == y, label + ' typing')
        ensure((alpha(nf(a)) == alpha(nf(b))) == equal, label)
        f.passed(label)

    def trial(t, fwd):
        return at(call(dec, at(ctor, t, fwd)), y, h)

    lhs, rhs = trial(i, identity(i)), at(h, i, identity(i))
    check('hardcoded decoder passes the fixed test', lhs, rhs, env, True)
    check('hardcoded decoder fails (1)', trial(x, j), at(h, x, j), env, False)

    s = iterator(P)

    def m(z):
        return marker(P, s, z)

    n = gen(lambda a: gen(lambda b: f.const(handler(pair_type(s, a), b, P), identity(b))))
    u = marked_type(i, m)
    a, b = ('v', 'a'), ('v', 'b')
    ctx = {'h': marked_type(k(y), m), 'a': m(u), 'b': m(y)}

    def tr(t):
        return mark(t, lambda _: n, {'Y': b}, m)

    check('compound supplies the default', tr(lhs), tr(rhs), ctx, True)
    actual = at(call(tr(dec), at(tr(ctor), u, a, identity(u))), y, b, h)
    check('replacing the input marker leaves the default', actual, tr(rhs), ctx, True)
    check('arbitrary marker lost', actual, at(h, u, a, identity(u)), ctx, False)

    # Same wire with distinct input and output types. Test raw substitution
    # and eta without assuming a solution to (1).
    pack = gen(lambda z: lam(arr(z, i), lambda r:
        gen(lambda w: lam(k(w), lambda g: at(g, z, r)))))
    ctx.update({'j': arr(x, u), 'mx': m(x)})
    mx = ('v', 'mx')
    check('genuine forwarding at a variable', at(at(tr(pack), x, mx, j), y, b, h),
          at(h, x, mx, j), ctx, True)
    check('specialize after forwarding', at(at(tr(pack), u, a, identity(u)), y, b, h),
          at(h, u, a, identity(u)), ctx, True)


def main():
    necessity()
    fixed_only()
    parameters()
    test('empty', lambda _: f.O)
    test('reader', P)
    test('mixed at the recursive slot', lambda x: arr(x, x))
    # A type sample for the inner T, not a proposed solution of the premise.
    t = all_t(lambda b: arr(all_t(lambda x: arr(arr(x, b), b)), b))

    def inner(x):
        return carrier(t, lambda z: pair_type(x, z))
    test('nested positive pair', inner)
    a, b = ('T', 'L'), P(f.O)
    ensure(alpha(f.sub(inner(a), 'L', b)) == alpha(inner(b)), 'substitution')
    f.passed('substituting a quantified parameter in the nested type')


if __name__ == '__main__':
    try:
        main()
    except (TimeoutError, RecursionError):
        raise SystemExit('UNKNOWN normalizer limit')
    print('PASS', f.checks, 'checks,', f.steps, 'contractions')
