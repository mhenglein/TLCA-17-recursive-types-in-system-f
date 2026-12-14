"""Can a fixed carrier template pass the marked reader test? Issue 117."""
from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam, nf


# The unmarked carrier and its image under inserting M(X) at every
# universal. The same T is used with both choices of D and arbitrary L.
L = ('T', 'L')


def k(b):
    return all_t(lambda x: arr(arr(x, b), b))


def q(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), k(b), a))


T = all_t(lambda a: arr(arr(q(a), a), a))


def mismatched_anchors():
    # A marker based on the first map's codomain can destroy an open split.
    o, i = f.O, all_t(lambda a: arr(a, a))
    unit = gen(identity)
    t = all_t(lambda x: arr(arr(x, o), o))
    v = all_t(lambda x: arr(arr(x, i), arr(x, o), o))
    e = lam(t, lambda z: gen(lambda x: f.const(arr(x, i), at(z, x))))
    d = lam(v, lambda z: gen(lambda x: at(z, x, f.const(x, unit))))
    z = ('v', 'z')
    f.check('before changing the binders', call(d, call(e, z)), z, t, ctx={'z': t})

    # The proposed rule adds A -> X before the first X -> A.
    tm = all_t(lambda x: arr(arr(o, x), arr(x, o), o))
    vm = all_t(lambda x: arr(arr(i, x), arr(x, i), arr(x, o), o))
    inhabit = gen(lambda x: lam(arr(i, x), lambda w: f.const(arr(x, i),
        lam(arr(x, o), lambda k: call(k, call(w, unit))))))
    refute = lam(tm, lambda z: at(z, o, identity(o), identity(o)))
    for term, ty in [(inhabit, vm), (refute, arr(tm, o))]:
        ensure(not f.free(term), 'unexpected parameter')
        ensure(alpha(f.infer(term, set(), {})) == alpha(ty), 'witness type')
    f.passed('closed inhabitant of marked V and map from marked T to empty')


def test(selection):
    def key(x):
        return arr(x, L) if selection else L

    def D(x):
        return arr(key(x), x)

    def M(x):
        return all_t(lambda z: arr(arr(D(x), z), z, z))

    def some(x, v):
        return gen(lambda z: lam(arr(D(x), z), lambda c: f.const(z, call(c, v))))

    def none(x):
        return gen(lambda z: f.const(arr(D(x), z), identity(z)))

    def pull(a, j, v):
        return lam(a, lambda x: call(v, call(j, x))) if selection else v

    def insert(t):
        match t:
            case ('T', _):
                return t
            case ('arr', a, b):
                return arr(insert(a), insert(b))
            case ('all', x, b):
                return ('all', x, arr(M(('T', x)), insert(b)))
            case _:
                raise ValueError('bad type')

    U = insert(T)

    def K(b):
        return insert(k(b))

    def Q(a):
        return insert(q(a))

    def intro(body):
        return gen(lambda x: lam(M(x), lambda d: body(x, d)))

    def move(a, b, up, down, p):
        # Transport from Q(b) to Q(a), leaving the hidden type unchanged.
        return intro(lambda z, dz: lam(arr(z, a), lambda i: lam(arr(a, z), lambda j:
            lam(K(z), lambda h: call(up, at(p, z, dz,
                lam(z, lambda x: call(down, call(i, x))),
                lam(b, lambda y: call(j, call(up, y))), h))))))

    def pack(w, a, h, b, db, up, down, handler):
        apply = lam(U, lambda t: at(t, b, db, lam(Q(b), lambda p:
            call(down, call(h, move(a, b, up, down, p))))))
        return call(up, at(handler, U, some(U, w), apply))

    encode = lam(D(U), lambda w: intro(lambda a, _: lam(arr(Q(a), a), lambda h:
        call(h, intro(lambda b, db: lam(arr(b, a), lambda i: lam(arr(a, b), lambda j:
            lam(K(b), lambda g: pack(w, a, h, b, db, i, j, g)))))))))

    def read(t, index, r, dr, h, same):
        w = arr(arr(r, r, r), r)

        def pair(a, b):
            return lam(arr(r, r, r), lambda u: call(u, a, b))

        dup = lam(r, lambda x: pair(x, x))
        fst = lam(w, lambda u: call(u, lam(r, lambda x: f.const(r, x))))
        snd = lam(w, lambda u: call(u, lam(r, lambda _: identity(r))))
        # With a callback, the easiest typed substitute for an unknown
        # child is the original input t. Test this guess on a free key.
        choose = intro(lambda x, m: lam(arr(x, r), lambda j:
            at(m, r, lam(D(x), lambda d: call(j, call(d, pull(x, f.const(x, t), index)))),
               at(t, r, dr, h))))
        step = lam(Q(w), lambda p: pair(
            call(fst, at(p, r, dr, dup, fst if same else snd, choose)),
            call(h, move(r, w, fst, dup, p))))
        return call(fst, at(t, w, none(w), step))

    def decoder(same=False):
        return lam(U, lambda t: lam(key(U), lambda index: intro(lambda r, dr:
            lam(arr(Q(r), r), lambda h: read(t, index, r, dr, h, same)))))

    types = {'L'}
    context = {'w': D(U), 'l': key(U), 'z': key(U), 'base': L}
    w, index, z, base = [('v', n) for n in ('w', 'l', 'z', 'base')]

    def typed(v, ty):
        for u in (v, nf(v)):
            ensure(alpha(f.infer(u, types, context)) == alpha(ty), 'typing')

    def check(name, a, b, ty, equal=True):
        typed(a, ty)
        typed(b, ty)
        ensure((alpha(nf(a)) == alpha(nf(b))) == equal, name)
        f.passed(name, 'equal' if equal else 'distinct')

    # Compute the two sides of the proposed storage test with the open
    # split d(e g) = g already applied. No e or d is assumed in the control.
    request = intro(lambda a, _: lam(all_t(lambda x: arr(M(x), arr(x, U), a)),
        lambda s: at(s, U, some(U, w), identity(U))))
    g = all_t(lambda a: arr(all_t(lambda x: arr(arr(x, T), a)), a))
    typed(request, insert(g))

    def use_request(v, dummy):
        return lam(key(U), lambda i: at(v, U, none(U), intro(lambda x, m:
            lam(arr(x, U), lambda j:
                at(m, U, lam(D(x), lambda d: call(j, call(d, pull(x, j, i)))), dummy)))))

    context['t'] = U
    check('after the assumed split equation', use_request(request, ('v', 't')), w, D(U))
    typed(encode, arr(D(U), U))
    typed(decoder(), arr(U, D(U)))
    ensure(f.free(encode) == f.free(decoder()) == {'L'}, 'extra parameters')
    f.passed('only the arbitrary type L is free in both maps')
    t = call(encode, w)
    back = call(decoder(), t)
    check('arbitrary key', call(back, index), call(w, index), U, not selection)
    check('whole open function', back, w, D(U), not selection)
    if selection:
        const = f.const(U, base)
        check('constant callback', call(back, const), call(w, const), U)
        check('actual callback argument', call(back, index), call(w, f.const(U, call(index, t))), U)
    else:
        check('different key', call(back, index), call(w, z), U, False)
        check('wrong projection', call(decoder(True), t), w, D(U), False)


if __name__ == '__main__':
    try:
        mismatched_anchors()
        for mode in (False, True):
            print('callback' if mode else 'reader')
            test(mode)
    except (TimeoutError, RecursionError):
        raise SystemExit('UNKNOWN normalizer limit')
    print('PASS', f.checks, 'checks,', f.steps, 'contractions')
