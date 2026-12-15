"""Route A #117. Compare three tests by direct graph evaluation and System F conversion."""
from functools import cache
from itertools import count, product

from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam, nf

O = f.O
I = all_t(lambda a: arr(a, a))
iid = gen(identity)
U = all_t(lambda z: arr(I, z))
X, Y = ('T', 'X'), ('T', 'Y')
J, S = ('v', 'j'), ('v', 's')


def layer(t):
    return all_t(lambda y: arr(all_t(lambda x: arr(arr(x, t), y)), y))


def pack(t, x, j):
    return gen(lambda y: lam(all_t(lambda z: arr(arr(z, t), y)), lambda s: at(s, x, j)))


def abort(t):
    return lam(O, lambda o: at(o, t))


# Exact fragment of the numerical graph model. None is bottom as a value
# or the empty demand in a token. All other demands are singletons.
G = 'ground'


def parts(t):
    return (None, G) if t == G else t


@cache
def entails(a, b):
    if a == b or a == G:
        return True
    u, x = parts(a)
    v, y = parts(b)
    return (u is None or (v is not None and entails(v, u))) and entails(x, y)


def has(value, t):
    if value is None:
        return False
    if callable(value):
        u, v = parts(t)
        return has(value(u), v)
    return entails(value, t)


def apply(value, x):
    if value is None:
        return None
    if callable(value):
        return value(x)
    dom, cod = parts(value)
    return cod if dom is None or has(x, dom) else None


def evaluate(t, env):
    # Evaluate the original expression without calling either syntactic normalizer.
    op = t[0]
    if op == 'v':
        return env[t[1]]
    if op in ('gen', 'lam'):
        return lambda x: evaluate(t[-1], env | {t[1]: x})
    arg = t[2]
    if op == 'app':
        x = evaluate(arg, env)
    else:
        ensure(op == 'at', 'bad application')
        x = env[arg[1]] if arg[0] == 'T' else None
    return apply(evaluate(t[1], env), x)


@cache
def key(n):
    return (None, key(n-1)) if n else (G, G)


def marker(n):
    return G, (None, key(n))


def token(typ, supply):
    if typ[0] == 'T':
        return marker(next(supply))
    if typ[0] == 'all':
        return key(next(supply)), token(typ[2], supply)
    return token(typ[1], supply), token(typ[2], supply)


def observe(t, q, keys=None):
    b, y, answer = key(0), key(1), marker(2)
    j = token(arr(X, t), keys if keys is not None else count(3))
    s = (b, (j, answer))
    ensure(apply(j, None) is None, 'reader not strict')
    result = apply(apply(evaluate(q, {'X': b, 'j': j}), y), s)
    return has(result, answer)


def same(a, b):
    return alpha(nf(a)) == alpha(nf(b))


def specialize(q, a, j):
    return f.sub(f.sub(q, 'X', a), 'j', j)


def compare(t, q):
    goal = layer(t)
    ensure(alpha(f.infer(q, {'X'}, {'j': arr(X, t)})) == alpha(goal), 'open typing')
    direct = observe(t, q)
    ref = pack(t, X, J)
    valid = same(q, ref)
    x0, x1 = abort(t), lam(O, lambda o: at(at(o, O), t))
    x2 = lam(U, lambda u: at(u, t, iid))
    first, second = pack(t, O, x0), pack(t, O, x1)
    closed0 = specialize(q, O, x0)
    closed1 = specialize(q, O, x1)
    other = specialize(q, U, x2)
    for closed in closed0, closed1, other:
        ensure(not f.free(closed), 'expected closed term')
        ensure(alpha(f.infer(closed, set(), {})) == alpha(goal), 'instance typing')
    zero, one = same(closed0, first), same(closed1, second)
    ensure(zero == (valid or same(q, first)), 'first probe dichotomy')
    ensure((zero and not same(closed1, first)) == valid, 'separation')
    ensure((zero and same(other, pack(t, U, x2))) == valid, 'different domain')
    ensure((zero and one) == valid == direct, 'tests disagree')
    return valid, zero, one


def eta(t, h):
    if t[0] == 'T':
        return h
    if t[0] == 'arr':
        return lam(t[1], lambda a: eta(t[2], call(h, eta(t[1], a))))
    return gen(lambda z: eta(f.sub(t[2], t[1], z), at(h, z)))


def types(n, env=()):
    if n == 1:
        yield from env
    else:
        v = ('T', len(env) - 100)
        for body in types(n-1, env + (v,)):
            yield 'all', v[1], body
        for size in range(1, n-1):
            for a, b in product(types(size, env), types(n-size-1, env)):
                yield arr(a, b)


def variants(t):
    # Direct and eta-expanded identities, constant outputs, label changes,
    # and extra impredicative calls at the result type.
    yield pack(t, X, J)
    yield pack(t, X, lam(X, lambda x: eta(t, call(J, x))))
    yield pack(t, O, abort(t))
    yield pack(t, O, lam(O, lambda o: at(at(o, O), t)))
    yield pack(t, U, lam(U, lambda u: at(u, t, iid)))
    yield pack(t, O, lam(O, lambda o: call(J, at(o, X))))
    yield pack(t, arr(I, X), lam(arr(I, X), lambda h: call(J, call(h, iid))))
    if t[0] == 'all' and t[2][0] == 'T':
        yield pack(t, X, lam(X, lambda x: at(call(J, x), t)))
        yield pack(t, X, lam(X, lambda x: call(J, at(call(J, x), X))))
    if t[0] == 'all' and t[1] not in f.free(t[2]):
        yield pack(t, X, lam(X, lambda x: gen(lambda _: at(call(J, x), O))))


def bool_cases():
    # At Bool test every binary tree of depth <= 3 in two free inputs.
    def trees(depth):
        if depth == 0:
            return [0, 1]
        prev = trees(depth-1)
        return [0, 1, *product(prev, repeat=2)]

    def run(tree, op, pair):
        if isinstance(tree, int):
            return pair[tree]
        return call(op, *(run(child, op, pair) for child in tree))

    for tree in trees(3):
        j = lam(X, lambda x: gen(lambda a: lam(a, lambda l: lam(a, lambda r:
            run(tree, at(call(J, x), a), (l, r))))))
        yield pack(f.Bool, X, j)


def closed_controls():
    t = layer(I)
    seed = pack(I, O, f.const(O, iid))
    read = lam(t, lambda v: at(v, I, gen(lambda x: f.const(arr(x, I), iid))))
    put = lam(I, lambda z: pack(I, O, f.const(O, z)))
    c = gen(lambda x: lam(arr(x, t), lambda j: pack(I, x,
        lam(x, lambda a: call(read, call(j, a))))))
    step = gen(lambda x: lam(arr(x, I),
        lambda p: pack(t, x, lam(x, lambda a: call(put, call(p, a))))))
    d = lam(t, lambda v: at(v, layer(t), step))
    fake = f.const(t, pack(t, O, abort(t)))
    ensure(alpha(f.infer(c, set(), {})) == alpha(all_t(lambda x: arr(arr(x, t), t))), 'c')
    for dec in fake, d:
        ensure(alpha(f.infer(dec, set(), {})) == alpha(arr(t, layer(t))), 'd')
    q = call(d, at(c, X, J))
    other = call(fake, at(c, X, J))
    ensure(compare(t, q) == (False, False, False), 'rebuild')
    ensure(compare(t, other) == (False, True, False), 'constant')
    arg = f.const(O, seed)
    target = pack(t, O, arg)
    ensure(same(specialize(q, O, arg), target), 'constant map through a leaf')
    ensure(not same(specialize(other, O, arg), target), 'constant decoder')
    print('PASS closed programs, opposite failures on abort and a constant map out of O')


def attacks():
    # Mistake 1: allow two binders to share their head colour.
    swap = lam(X, lambda x: gen(lambda a: lam(a, lambda l: lam(a, lambda r:
        at(call(J, x), a, r, l)))))
    swapped = pack(f.Bool, X, swap)
    ensure(compare(f.Bool, swapped) == (False, False, False), 'false swap')
    ensure(observe(f.Bool, swapped, iter([3, 4, 5, 5, 7])), 'shared head control')

    # Mistake 2: give the same tag to two different type arguments.
    vacuous = all_t(lambda a: all_t(lambda b: I))
    dup = lam(X, lambda x: gen(lambda a: gen(lambda b: at(at(call(J, x), a), a))))
    wrong = pack(vacuous, X, dup)
    ensure(compare(vacuous, wrong) == (False, False, False), 'duplicate type')
    ensure(observe(vacuous, wrong, iter([3, 4, 4, 6, 7, 8])), 'shared tag control')

    # Use the real s inside a fresh impredicative call.
    nested = ('gen', 'Y', ('lam', 's', all_t(lambda z: arr(arr(z, O), Y)),
        at(S, X, lam(X, lambda x: at(call(J, x), arr(Y, O), at(S, X, J))))))
    ensure(compare(O, nested) == (False, False, False), 'nested instantiation')

    # Check M after applying too few, exactly enough, or too many arguments.
    for n in range(10):
        k, value = marker(0), marker(0)
        for _ in range(n):
            value = (key(1), value)
        for m in range(n+3):
            ensure(has(value, k) == (m == n), 'arity')
            value = apply(value, key(1))
    print('PASS head and tag aliases fool weaker tests, nested calls, 75 arity cases')


def cycles():
    # A table closed only from parent to children may accept a pure cycle.
    counts = []
    for n in (1, 2, 3):
        sets = range(1 << n)
        bad = 0
        for edges in product([None, *sets], repeat=n):
            def step(s):
                return sum(1 << i for i, e in enumerate(edges) if e is not None and e | s == s)
            least, post, pre = 0, 0, (1 << n)-1
            for _ in range(n):
                least = step(least)
            for s in sets:
                if step(s) | s == step(s):
                    post |= s
                if step(s) | s == s:
                    pre &= s
            ensure(pre == least, 'induction table')
            bad += bool(post & 1 and not least & 1)
        counts.append(bad)
    print('PASS false positives from local tables at 1, 2, 3 vertices', counts)


if __name__ == '__main__':
    cycles()
    closed_controls()
    attacks()
    total = hits = carriers = 0
    for size in range(2, 8):
        for t in types(size):
            carriers += 1
            for q in variants(t):
                hits += compare(t, q)[0]
                total += 1
    print('PASS', carriers, 'types,', hits, 'hits in', total, 'cases')
    results = [compare(f.Bool, q)[0] for q in bool_cases()]
    ensure(sum(results) == 1, 'expected precisely application to the two inputs')
    print('PASS', len(results), 'Boolean trees, one hit,', f.steps, 'cached contractions')
