"""Try to falsify the fixed-body padding calculation in issue 117.

Run with python3.12 -B experiments/global-feedback/recovery.py.
The only assumed reduction is one marked Mendler step.
"""
from itertools import product

from one_map import handler
from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam, lift, nf


def g(a):
    return all_t(lambda y: arr(all_t(lambda z: arr(arr(z, a), y)), y))


def equations():
    # U stands for the marked closed carrier, not a source type variable.
    u, d, y, ptype = [('T', n) for n in ('U', 'D', 'Y', 'P')]
    b = arr(d, f.O, ptype)
    default, value, rec, ctor, step, q = [
        ('v', n) for n in ('default', 'value', 'R', 'C', 'step', 'q')]

    def marked(ty):
        return lift(ty, lambda _: b)

    env = {'default': b, 'value': b, 'q': g(u), 'step': handler(u, y, g), 't': u,
           'R': marked(all_t(lambda a: arr(handler(u, a, g), u, a))),
           'C': arr(marked(g(u)), u)}

    def typed(t, ty):
        ensure(alpha(f.infer(t, {'U', 'D', 'Y', 'P'}, env)) == alpha(ty), 'type mismatch')

    def compare(name, lhs, rhs, ty, same=True):
        for t in (lhs, rhs, nf(lhs), nf(rhs)):
            typed(t, ty)
        ensure((alpha(nf(lhs)) == alpha(nf(rhs))) == same, name)
        f.passed(name)

    def contract(t):
        # Check the head and retain the original result marker in the call.
        match f.head(t):
            case ('app', ('app', ('app', ('at', r, a), m), k), arg) if r == rec:
                match f.head(arg):
                    case ('app', c, p) if c == ctor:
                        typed(t, a)
                        z = at(k, u, default, identity(u), at(rec, a, m, k), p)
                        typed(z, a)
                        return z
        raise ValueError('missing marked redex')

    def put(v, p):
        return gen(lambda a: f.const(b, lam(all_t(lambda z: arr(b, arr(z, u), a)),
            lambda s: at(p, a, gen(lambda z: lam(arr(z, u), lambda j: at(s, z, v, j)))))))

    def forget(x, p):
        return gen(lambda a: lam(all_t(lambda z: arr(arr(z, x), a)), lambda s:
            at(p, a, default, gen(lambda z: f.const(b, at(s, z))))))

    def adapt(k):
        return gen(lambda x: f.const(b, lam(arr(x, u), lambda i: lam(arr(x, y), lambda r:
            lam(marked(g(x)), lambda p: at(k, x, i, r, forget(x, p)))))))

    compare('discard the marker on a free layer', forget(u, put(value, q)), q, g(u))
    run = at(rec, y, default, adapt(step))
    typed(run, arr(u, y))
    rhs = at(step, u, identity(u), run, q)
    for label, v in (('default', default), ('free', value)):
        lhs = call(run, call(ctor, put(v, q)))
        compare(label + ' field with the premise withheld', lhs, rhs, y, False)
        compare(label + ' field with one premise', contract(lhs), rhs, y)

    leaf = gen(lambda a: lam(all_t(lambda z: arr(arr(z, u), a)),
        lambda s: at(s, f.O, lam(f.O, lambda o: at(o, u)))))
    typed(leaf, g(u))
    read = gen(lambda x: f.const(b, f.const(arr(x, u), f.const(arr(x, b),
        lam(marked(g(x)), lambda p: at(p, b, default, gen(lambda z:
            lam(b, lambda v: f.const(arr(z, x), v)))))))))
    project = at(rec, b, default, read)
    typed(project, arr(u, b))

    def tag(layer):
        return at(layer, b, gen(lambda z: lam(arr(z, u), lambda j: lam(d, lambda a:
            lam(f.O, lambda o: call(project, call(j, at(o, z)), a, o))))))

    def new(layer):
        return call(ctor, put(tag(layer), layer))

    compare('recover a free field', contract(call(project, call(ctor, put(value, leaf)))),
            value, b)
    compare('a computed field preserves the open law', contract(call(run, new(q))), rhs, y)
    t = ('v', 't')
    node = gen(lambda a: lam(all_t(lambda z: arr(arr(z, u), a)),
        lambda s: at(s, u, f.const(u, t))))
    compare('one projection persists across an actual constructor',
            contract(call(project, new(node))), call(project, t), b)
    compare('a constant marker fails persistence',
            contract(call(project, call(ctor, put(default, node)))), call(project, t), b, False)


def signed():
    # Independently test simultaneous monotonicity of N. A zero-bit mask lo
    # forbids positives. A missing positive for hi only shortens the prefix.
    def level(x, y, lo, hi):
        if lo & (hi | x | y):
            return 3
        matched = lo | (x & y & hi)
        return next((i for i in range(2) if not matched & (1 << i)), 2)

    cases = list(product(range(4), repeat=4))
    pairs = 0
    for a in cases:
        x, y, lo, hi = a
        ensure((level(*a) == 2) == (lo == 3 - hi and x == y == hi), 'signed equality')
        for b in cases:
            if all(i & j == i for i, j in zip(a, b)):
                ensure(level(*a) <= level(*b), 'decreasing report')
                pairs += 1
    f.passed(pairs, 'ordered pairs of two inputs and two signed bit masks')


def controls():
    # Direct finite check for collapse. Distinct labelled unary trees
    # can have the same unlabelled fold, even with exact child recovery.
    def run(t, k):
        _, child = t
        return k(child, None if child is None else run(child, k))

    level = [(False, None), (True, None)]
    pairs = 0
    for _ in range(5):
        for x, y in product(level, repeat=2):
            if x != y:
                ensure(run(x, lambda _, r: (r,)) == run(y, lambda _, r: (r,)), 'fold')
                for t in (x, y):
                    ensure(run((False, t), lambda child, _: child) == t, 'lost child')
                pairs += 1
        level = list(product((False, True), level))
    f.passed(pairs, 'distinct pairs with equal folds and recoverable children')

    # Enumerate maps by their output bits. Check fixed points directly.
    cube = range(8)
    increasing = [row for row in product(range(2), repeat=8)
                  if all(row[x] <= row[y] for x, y in product(cube, repeat=2) if x & y == x)]
    for rows in product(increasing, repeat=3):
        ensure(any(all(row[x] == (x >> i) & 1 for i, row in enumerate(rows))
                   for x in cube), 'monotone map without a fixed point')
    ensure(len(increasing) == 20, 'incomplete enumeration')
    f.passed(len(increasing)**3, 'monotone self-maps of the three-bit cube')
    ensure(all((x ^ 1) != x for x in cube), 'negative control')
    f.passed('a bit flip evades the test without monotonicity')


if __name__ == '__main__':
    equations()
    signed()
    controls()
