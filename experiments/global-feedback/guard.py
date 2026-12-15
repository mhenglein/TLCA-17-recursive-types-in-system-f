"""Route A #117. Count short normal forms and test the hidden-domain translation."""
from collections import Counter
import maps
from probe import lift, uses
from reuse import (I, J, O, X, Y, abort, all_t, alpha, arr, at, bool_cases,
                   call, ensure, f, gen, identity, lam, layer, nf, pack, same,
                   specialize, types, variants)


def size(t):
    match t:
        case ('v', _):
            return 1
        case ('at', fn, _):
            return 1 + size(fn)
        case ('app', fn, arg):
            return 1 + size(fn) + size(arg)
        case ('lam', _, _, body) | ('gen', _, body):
            return 1 + size(body)
        case _:
            raise ValueError('not a term')


def ladder(t, n):
    def path(o):
        for _ in range(n):
            o = at(o, O)
        return at(o, t)
    return lam(O, path)


def check(t, q):
    ensure(alpha(f.infer(q, {'X'}, {'j': arr(X, t)})) == alpha(layer(t)), 'typing')
    u = nf(q)
    lengths = [size(nf(specialize(q, O, ladder(t, i)))) for i in (0, 1, 2)]
    lo, hi, last = lengths
    ensure(hi - lo == last - hi == uses(u, J), 'wrong slope')
    ensure((lo < hi <= 9) == same(q, pack(t, X, J)), 'threshold')
    return lo, hi


def reader():
    # The published open reader has two unused arguments before o:O.
    t = maps.T
    enc = gen(lambda x: lam(arr(x, t), lambda j:
        at(maps.E, x, gen(lambda z: f.const(z, lam(O, lambda o: call(j, at(o, x))))))))
    dec = lam(t, lambda w: pack(t, O, at(call(maps.decode(), w), I, gen(identity))))
    for term, ty in ((enc, all_t(lambda x: arr(arr(x, t), t))), (dec, arr(t, layer(t)))):
        ensure(not f.free(term) and alpha(f.infer(term, set(), {})) == alpha(ty), 'closed')
    output = call(dec, at(enc, X, J))
    ensure(same(output, pack(t, O, lam(O, lambda o: call(J, at(o, X))))), 'reader law')
    ensure(check(t, output) == (9, 10), 'reader size')
    moved_t = lift(t, layer)
    e, d = translate(enc, {}), translate(dec, {})
    h = ('v', 's')
    target = at(h, O, lam(O, lambda o: call(J, at(o, X))))
    moved = at(call(d, at(e, X, pack(X, X, identity(X)), J)),
               Y, pack(Y, Y, identity(Y)), observer(moved_t))
    env = {'s': step(moved_t, Y), 'j': arr(X, moved_t)}
    for term in (moved, target, nf(moved)):
        ensure(f.infer(term, {'X', 'Y'}, env) == Y, 'moved programs')
    ensure(same(moved, target), 'bound marker changed reader result')
    ensure(not same(moved, at(h, X, J)), 'unexpected improvement')
    print('PASS translated closed programs retain the bound endpoint')
    print('PASS closed reader programs attain 9,10 and miss the open law')


def lengths():
    outcomes = Counter()
    vacuous = exceptions = 0
    for n in range(2, 8):
        for t in types(n):
            for q in variants(t):
                key = check(t, q)
                outcomes[key] += 1
                if key == (9, 10):
                    expected = pack(t, O, lam(O, lambda x: call(J, at(x, X))))
                    if not same(q, expected):
                        other = pack(t, X, lam(X, lambda x: at(call(J, x), O)))
                        ensure(alpha(t) == alpha(O) and same(q, other), 'unknown size 10')
                        exceptions += 1
            b = all_t(lambda _: X)
            for inst in (O, X, arr(X, t)):
                w = pack(t, b, lam(b, lambda x: call(J, at(x, inst))))
                ensure(check(t, w) == (9, 10), 'vacuous binder size')
                vacuous += 1
    ensure(check(I, pack(I, O, ladder(I, 1))) == (9, 9), 'constant')
    trees = Counter(check(f.Bool, q) for q in bool_cases())
    ensure(exceptions == 1, 'missing uninhabited control')
    print('PASS', sum(outcomes.values()), 'variants,', outcomes[8, 9], 'at 8,9,',
          outcomes[9, 10], 'at 9,10 and', vacuous, 'extra vacuous cases')
    print('PASS', sum(trees.values()), 'Boolean trees,', trees[8, 9], 'at 8,9')


def intro(t, leaf):
    if t[0] == 'T':
        return leaf(t)
    if t[0] == 'all':
        return 'gen', t[1], intro(t[2], leaf)
    return f.const(t[1], intro(t[2], leaf))


def step(t, y):
    return all_t(lambda z: arr(arr(z, t), y))


def tag(t, env):
    if t[0] == 'T':
        return env[t[1]]
    u = lift(t, layer)
    v = u
    while v[0] != 'T':
        v = v[2]
    if v[1] not in f.free(t):
        return pack(u, O, lam(O, lambda o: intro(u, lambda z: at(o, z))))
    return gen(lambda y: lam(step(u, y), lambda h:
        at(env[v[1]], y, gen(lambda z: lam(arr(z, v), lambda i:
            at(h, z, lam(z, lambda a: intro(u, lambda _: call(i, a)))))))))


def translate(term, env):
    def go(t):
        return translate(t, env)
    match term:
        case ('v', _):
            return term
        case ('lam', name, a, b):
            return 'lam', name, lift(a, layer), go(b)
        case ('gen', name, b):
            return 'gen', name, lam(layer(('T', name)), lambda m:
                translate(b, env | {name: m}))
        case ('app', fn, arg):
            return call(go(fn), go(arg))
        case ('at', fn, a):
            return at(go(fn), lift(a, layer), tag(a, env))
        case _:
            raise ValueError('not a term')


def substitution():
    mx, my = ('v', 'mx'), ('v', 'my')
    scope = {'X': mx, 'Y': my}
    count = 0
    for size_ in range(1, 6):
        for a in types(size_, (X, Y)):
            ma = tag(a, scope)
            ty = f.infer(ma, {'X', 'Y'}, {'mx': layer(X), 'my': layer(Y)})
            ensure(alpha(ty) == alpha(layer(lift(a, layer))), 'marker typing')
            for v in (O, I, Y, arr(Y, O), all_t(lambda z: arr(z, Y))):
                lhs = tag(f.sub(a, 'X', v), scope)
                rhs = f.sub(f.sub(ma, 'X', lift(v, layer)), 'mx', tag(v, scope))
                ensure(same(lhs, rhs), 'marker substitution')
                count += 1
    # Replacing the bound branch by the single abort at u breaks substitution.
    u = arr(Y, lift(O, layer))
    wrong = pack(u, O, abort(u))
    ensure(not same(wrong, tag(arr(Y, O), scope)), 'unexpanded abort control')
    print('PASS', count, 'marker substitutions and one failed default')


def observer(t):
    s = ('v', 's')
    return gen(lambda w: lam(layer(w), lambda m: lam(arr(w, t), lambda j:
        at(m, Y, gen(lambda z: lam(arr(z, w), lambda i:
            at(s, z, lam(z, lambda a: call(j, call(i, a))))))))))


def recovery():
    # Conditional on the displayed open answer. Translate the actual RHS,
    # specialize m_X, m_Y and the handler, then compare with s[X] j.
    s = ('v', 's')
    t = ('T', 'U')
    scope = {'X': pack(X, X, identity(X)), 'Y': pack(Y, Y, identity(Y))}
    ctx = {'s': step(t, Y), 'j': arr(X, t)}
    names = {'X', 'Y', 'U'}
    capture = observer(t)
    vac = all_t(lambda _: X)
    tel = all_t(lambda a: arr(a, X))

    def test(b, use, success=True):
        original = at(s, b, lam(b, lambda x: call(J, use(x))))
        ensure(f.infer(original, names, ctx) == Y, 'original answer')
        actual = f.sub(translate(original, scope), 's', capture)
        ensure(f.infer(actual, names, ctx) == Y, 'translated answer')
        ensure(same(actual, at(s, X, J)) == success, 'hidden domain')
        return nf(actual)
    for a in (O, X, Y, arr(X, Y)):
        test(vac, lambda x: at(x, a))
    test(arr(I, X), lambda x: call(x, gen(identity)))
    test(tel, lambda x: at(x, I, gen(identity)))
    # A use of Y in the argument, with the same terminal X.
    test(tel, lambda x: at(x, Y, at(s, X, J)))
    miss = test(O, lambda x: at(x, X), False)
    ensure(same(miss, at(s, O, lam(O, lambda x: call(J, at(x, X))))), 'bound head')
    print('PASS 7 lifted answers and the unchanged reader failure')


if __name__ == '__main__':
    reader()
    lengths()
    substitution()
    recovery()
    print('PASS', f.steps, 'cached contractions')
