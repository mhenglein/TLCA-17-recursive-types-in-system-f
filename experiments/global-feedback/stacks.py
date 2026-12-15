"""Route A #117. Test one decoder against many hidden predicates."""
from itertools import product

from cancellation import (I, J, O, S, X, Y, abstract, all_t, arguments, arr,
                          at, call, checked, ensure, f, gen, lam, layer, lift, nf,
                          pair, pair_type, rebuild, same, w)
from markers import signs
from private import B, bind
from routing import spine

N = all_t(lambda r: arr(arr(r, r), r, r))
zero = gen(lambda r: f.const(arr(r, r), f.identity(r)))
succ = lam(N, lambda m: gen(lambda r: bind([arr(r, r), r],
           lambda g, v: call(g, at(m, r, g, v)))))
P = 'T', 'P'
b, h, t, l = [('v', key) for key in ('bottom', 'put', 'next', 'read')]


def loop(n, op, x):
    for _ in range(n):
        x = call(op, x)
    return x


def predicate(row):
    # Iterate a finite automaton with an absorbing final state on Church N.
    selector = all_t(lambda r: arr(*([r] * (len(row) + 1)), r))
    start = gen(lambda r: bind([r] * (len(row) + 1), lambda x, *rest: x))
    step = lam(selector, lambda a: gen(lambda r: bind([r] * (len(row) + 1),
               lambda _, *rest: at(a, r, *rest, rest[-1]))))
    choices = [f.true if bit else f.false for bit in row] + [f.false]
    return checked(lam(N, lambda m: at(at(m, selector, step, start), B, *choices)),
                   arr(N, B))


def fields(x, p, u):
    return [arr(x, p), arr(p, p), arr(p, u)]


def handler(u, r):
    return all_t(lambda x: all_t(lambda p: arr(*fields(x, p, u), r)))


def family(u):
    return all_t(lambda r: arr(handler(u, r), r))


def send(g, x, p, a, step, k):
    return at(at(g, x), p, a, step, k)


def packet(u, x, p, a, step, k):
    return gen(lambda r: lam(handler(u, r), lambda g: send(g, x, p, a, step, k)))


def receive(u, fn):
    return gen(lambda x: gen(lambda p: bind(fields(x, p, u),
               lambda *args: fn(x, p, *args))))


def read_at(u, n, variant='ordinary'):
    def decode(v, r, g):
        def base(x, p, a, step, k):
            def value(z):
                state = loop(n, step, call(a, z))
                if variant == 'neutral':
                    state = loop(n, step, at(b, p))

                if variant == 'nested':
                    # Use k itself to manufacture a neutral of type P.
                    result, ty = call(k, state), u
                    while ty[0] == 'arr':
                        result, ty = call(result, at(b, ty[1])), ty[2]
                    after_bit = f.sub(ty[2], ty[1], p)[2]
                    ensure(after_bit[0] == 'arr' and after_bit[2] == p, 'test type')
                    state = loop(n, step, at(result, p, f.true, at(b, after_bit[1])))
                if variant == 'higher':
                    iterator = loop(n, succ, zero)
                    state = at(iterator, p, step, call(a, z))
                if variant == 'reopen':
                    state = at(v, p, receive(u, lambda *_: state))
                return call(k, state)
            return at(g, x, lam(x, value))
        return at(v, r, receive(u, base))
    return lam(family(u), lambda v: gen(lambda r:
               lam(all_t(lambda x: arr(arr(x, u), r)), lambda g: decode(v, r, g))))


def state(x):
    return pair_type(x, N)


def initial(x):
    return lam(x, lambda z: pair(x, N, z, zero))


def advance(x):
    return lam(state(x), lambda q: gen(lambda r: lam(arr(x, N, r), lambda g:
               at(q, r, bind([x, N], lambda z, v: call(g, z, call(succ, v)))))))


def first(q, x):
    return at(q, x, lam(x, lambda z: f.const(N, z)))


def gated(u, pred, x, j):
    path, binders = arguments(u)
    i = next(i for i, (op, _) in enumerate(path) if op == 'at') + 1
    ensure(path[i][0] == 'app' and f.alpha(binders[i][2]) == f.alpha(B), 'no Bool')

    def body(q):
        bit = path[i][1]
        choice = at(q, B, bind([x, N], lambda _, m: at(call(pred, m), B, bit, f.true)))
        head = rebuild(call(j, first(q, x)), path[:i])
        return abstract(binders[:i+1], call(head, choice))
    return lam(state(x), body)


def encoder(u, pred):
    def send_map(r, g, src):
        return at(src, r, gen(lambda x: lam(arr(x, u), lambda j:
                  send(g, x, state(x), initial(x), advance(x), gated(u, pred, x, j)))))
    return lam(layer(u), lambda src: gen(lambda r: lam(handler(u, r),
               lambda g: send_map(r, g, src))))


def selected(u, decoder):
    # The test contains no predicate. P is opaque, even when re-opened.
    observed = gen(lambda z: lam(arr(z, u), lambda g: call(g, at(b, z))))
    args, binds = arguments(u)
    prog = at(call(decoder, packet(u, X, P, h, t, l)), u, observed)
    checked(prog, u, [X, P], {b: O, h: arr(X, P), t: arr(P, P), l: arr(P, u)})
    raw = nf(rebuild(prog, args))
    checked(abstract(binds, raw), u, [X, P],
            {b: O, h: arr(X, P), t: arr(P, P), l: arr(P, u)})
    root, ops = spine(raw)
    if root != l:
        return None
    q = ops[0][1]
    i = 0
    while q[:2] == ('app', t):
        q = q[2]
        i += 1
    return i if q[:2] == ('app', h) else None


def mark_split():
    # Specialize the star of F(Z) at Z itself, not at another marked type.
    def extra(_):
        return B

    target = lift(family(X), extra)
    embed = lam(family(X), lambda v: gen(lambda r: f.const(B,
        lam(lift(handler(X, r), extra), lambda g:
            at(v, r, receive(X, lambda z, p, a, op, k:
                at(at(g, z, f.true), p, f.true, a, op, k)))))))
    back = lam(target, lambda v: gen(lambda r: lam(handler(X, r), lambda g:
        at(v, r, f.true, gen(lambda z: f.const(B, gen(lambda p: f.const(B,
            bind(fields(z, p, X), lambda *xs: send(g, z, p, *xs))))))))))
    checked(embed, arr(family(X), target), [X])
    checked(back, arr(target, family(X)), [X])
    free = call(back, call(embed, w))
    checked(free, family(X), [X], {w: family(X)})
    ensure(same(free, w), 'marked callback lost a free package')


def test_programs(u):
    ensure(1 in signs(u) and signs(arr(X, state(X))) == {0}, 'sign check')
    changed = first(call(advance(X), w), X)
    checked(changed, X, [X], {w: state(X)})
    ensure(same(changed, first(w, X)), 'first projection on a free pair')
    ds = []
    for variant, n in product(['ordinary', 'higher', 'reopen', 'neutral', 'nested'], range(4)):
        d = read_at(u, n, variant)
        checked(d, arr(family(u), layer(u)), [], {b: O} if variant in ('neutral', 'nested') else None)
        key = selected(u, d)
        ensure(key == (None if variant in ('neutral', 'nested') else n), 'abstract path')
        ds.append((d, key, variant))

    wins = full = trials = 0
    for row in product([False, True], repeat=4):
        pred = predicate(row)
        for n, bit in enumerate((*row, False, False)):
            ensure(same(call(pred, loop(n, succ, zero)), f.true if bit else f.false),
                   'predicate at numeral')
        e = checked(encoder(u, pred), arr(layer(u), family(u)))
        packet_j = packet(u, X, state(X), initial(X), advance(X), gated(u, pred, X, J))
        ctx = {J: arr(X, u), S: all_t(lambda z: arr(arr(z, u), Y)), b: O}
        for d, key, variant in ds:
            f.steps = 0
            expected = key is not None and row[key]
            free = call(d, call(e, w))
            opened = at(call(d, packet_j), Y, S)
            checked(free, layer(u), [], {w: layer(u), b: O})
            checked(opened, Y, [X, Y], ctx)
            # A second read at a free package cannot reduce away.
            ok = same(free, w)
            ensure(ok == (expected and variant != 'reopen'), 'free package')
            full += int(ok)
            ensure(same(opened, at(S, X, J)) == expected, 'fresh type and map')
            wins += int(expected)
            trials += 1
    return wins, full, trials


def profile():
    # All subsets of the displayed finite states. Use absorbing overflow.
    # First components 0,1 are x0,x1. 2 denotes one floor value.
    states = [(x, n) for x in range(3) for n in range(3)]
    old, new = [{0, 2}, {1, 2}], [{0, 2}, {1, 2}, {2}]
    count = 0
    for mask in product([False, True], repeat=len(states)):
        r = {z for z, bit in zip(states, mask) if bit}
        step = all((x, min(n + 1, 2)) in r for x, n in r)
        output = all(x == 2 for x, n in r)
        for menu in [old, new]:
            initial_ok = any(all((x, 0) in r for x in c) for c in menu)
            joint = initial_ok and step and output
            ensure(joint == (menu == new and r == {(2, i) for i in range(3)}),
                   'private assignment')
            count += 1
    return count


if __name__ == '__main__':
    mark_split()
    print('Marker insertion and removal on an open F(X) package')
    for u in [family(I), arr(I, family(I))]:
        wins, full, total = test_programs(lift(u, lambda _: B))
        print(f'{total} tests. Open map passed {wins}, free package passed {full}')
    print('Finite state/menu checks:', profile())
