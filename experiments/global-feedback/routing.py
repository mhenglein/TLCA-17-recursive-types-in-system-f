"""Route A #117. Isolate one dynamic call in open System F examples."""
import maps
from guard import step
from probe import uses
from reuse import (I, J, O, S, X, Y, abort, all_t, alpha, arr, at, call,
                   ensure, f, gen, iid, lam, nf, observe, same, types)


def spine(q):
    args = []
    while q[0] in ('at', 'app'):
        op, q, a = q
        args.append((op, a))
    return q, args[::-1]


def rebuild(q, args):
    for op, a in args:
        q = op, q, a
    return q


def subst(q, env):
    for (_, k), w in env.items():
        q = f.sub(q, k, w)
    return q


def split(q, old, fresh):
    if q == old:
        name = 'v', next(f.ids)
        fresh.append(name)
        return name
    op = q[0]
    if op == 'v':
        return q
    if op in ('gen', 'lam'):
        return (*q[:-1], split(q[-1], old, fresh))
    return (op, split(q[1], old, fresh),
            split(q[2], old, fresh) if op == 'app' else q[2])


def positive(b, sign=True):
    if b[0] == 'T':
        return b == Y and sign
    if b[0] == 'all':
        return b[1] != 'Y' and positive(b[2], sign)
    return positive(b[1], not sign) or positive(b[2], sign)


def test(v, q):
    expected = at(S, X, J)
    env = {'j': arr(X, v), 's': step(v, Y)}
    ensure(f.infer(q, {'X', 'Y'}, env) == Y, 'answer typing')
    wrapped = 'gen', 'Y', ('lam', 's', step(v, Y), q)
    exact = same(q, expected)
    ensure(exact == observe(v, wrapped), 'normal form and graph disagree')
    return exact


def isolate(v, fields, body):
    """body:Y has free s and field variables. Use fresh pairs only at heads."""
    env = {'s': step(v, Y)}
    for t, enc in fields.items():
        a = f.infer(enc, set(), {})
        ensure(not f.free(enc) and a[0] == 'all' and a[2][0] == 'arr', 'encoder')
        d = a[2][2]
        ensure(not f.free(d) and alpha(a) == alpha(all_t(lambda z: arr(arr(z, v), d))),
               'field type')
        env[t[1]] = d
    ensure(f.infer(body, {'Y'}, env) == Y, 'decoder')
    exact = test(v, subst(body, {t: at(e, X, J) for t, e in fields.items()}))
    calls = {}
    q = body
    while True:
        t, args = spine(f.head(q))
        if t == S:
            break
        ensure(t in fields, 'unknown head')
        x, j = ('T', next(f.ids)), ('v', next(f.ids))
        calls[x] = (t, args, j)
        q = rebuild(at(fields[t], x, j), args)
    w, k = ('T', 'W'), ('v', 'k')
    rest = {u: at(e, w, k) for u, e in fields.items()}
    out = nf(subst(rebuild(S, args), rest))
    ctx = env | {'k': arr(w, v)} | {j[1]: arr(x, v) for x, (_, _, j) in calls.items()}
    ensure(f.infer(out, {'Y', 'W'} | {x[1] for x in calls}, ctx) == Y, 'mixed typing')
    label = args[0][1]
    ensure(exact == (label in calls and out == at(S, label, calls[label][2])),
           'identification')
    if not exact:
        return None

    u, before, _ = calls[label]
    dummy = {t: at(e, O, abort(v)) for t, e in fields.items()}
    for x, (_, _, j) in calls.items():
        if x == label:
            break
        dummy[x], dummy[j] = O, abort(v)
    single = subst(rebuild(('v', 'only'), before), dummy)
    ensure(f.free(single) == {'only', 'Y', 's'} and uses(single, ('v', 'only')) == 1,
           'not a single head call')
    ensure(f.infer(single, {'Y'}, {'only': env[u[1]], 's': step(v, Y)}) == Y,
           'isolated typing')
    arg = at(fields[u], X, J)
    ensure(test(v, f.sub(single, 'only', arg)), 'single call failed')

    # Independently name occurrences before the two sides interact.
    ss, jj = [], []
    colored = split(single, S, ss)
    enc = split(nf(arg), J, jj)
    target = nf(f.sub(colored, 'only', enc))
    h, path = spine(target)
    ensure(h in ss and path == [('at', X), ('app', target[2])] and target[2] in jj,
           'lost an endpoint')
    y = 'v', 'y'
    inactive = gen(lambda z: f.const(arr(z, v), y))
    one = subst(colored, {s: S if s == h else inactive for s in ss})
    enc = subst(enc, {j: J if j == target[2] else ('v', 'other') for j in jj})
    _, stack = spine(one)
    slots = [i for i, (op, a) in enumerate(stack) if op == 'app' and uses(a, S)]
    ensure(len(slots) == 1 and uses(one, S) == uses(enc, J) == 1, 'one slot')
    idx, = slots
    carrier = stack[idx][1]
    b = f.infer(carrier, {'Y'}, env | {'y': Y})
    ensure(positive(b), 'no positive Y')
    stack[idx] = ('app', ('v', 'slot'))
    section = 'gen', 'X', ('lam', 'j', arr(X, v), rebuild(enc, stack))
    gamma = {'y': Y, 'other': arr(X, v), 's': step(v, Y), 'slot': b}
    # With an inhabited V, remove the auxiliary map before abstracting X.
    value = iid if alpha(v) == alpha(I) else f.true if alpha(v) == alpha(f.Bool) else None
    if value:
        section = 'gen', 'X', ('lam', 'j', arr(X, v),
                                f.sub(section[-1][-1], 'other', f.const(X, value)))
        del gamma['other']
        ensure(alpha(f.infer(section, {'Y'}, gamma)) == alpha(step(v, Y)), 'retraction type')
        ensure(same(f.sub(section, 'slot', carrier), S), 'handler retraction')
    check = f.sub(section[-1][-1], 'slot', carrier)
    ensure(f.infer(check, {'X', 'Y'}, gamma | {'j': arr(X, v)}) == Y, 'slot typing')
    ensure(same(check, at(S, X, J)), 'slot identity')
    return u, list(calls).index(label), len(calls), len(ss), len(jj)

L, A, B = (('v', key) for key in ('label', 'first', 'second'))


def trial(v, n, active, bit):
    f.steps = 0  # Keep the normalizer's step bound per independent trial.
    def handler(y):
        return all_t(lambda z: arr(arr(z, v), arr(z, v), y))

    data = gen(lambda x: lam(arr(x, v), lambda j: gen(lambda y:
        lam(handler(y), lambda h: at(h, x, j, j)))))
    fields = {A: data, B: data, L: gen(lambda x: f.const(arr(x, v), maps.tag(x)))}

    def ignore(t, y, out):
        return at(t, y, gen(lambda z: f.const(arr(z, v), f.const(arr(z, v), out))))

    def reply(z, a, b):
        # Some calls occur after the label has been chosen. Further copies
        # remain under the returned function until we normalize its body.
        choose = ignore(active, f.Bool, bit)

        def answer(p):
            return at(S, z, lam(z, lambda x: ignore(B, v, call(p, x))))
        return at(choose, Y, answer(a), answer(b))

    middle = at(active, Y, gen(lambda z: lam(arr(z, v), lambda a:
        lam(arr(z, v), lambda b: reply(z, a, b)))))

    def repeat(gate):
        q = middle
        for _ in range(n):
            q = call(gate, q)
        return q

    # Ordinary term beta duplicates the gate containing the field A.
    gate = lam(Y, lambda y: ignore(A, Y, y))
    q = at(L, Y, gen(lambda _: call(lam(arr(Y, Y), repeat), gate)))
    ensure(isolate(v, fields, q) == (active, n + 1, n + 3, 2, 2), 'wrong call')


def boundary():
    v = arr(O, I)
    tag = gen(lambda x: f.const(arr(x, v), maps.tag(x)))
    b = gen(lambda x: lam(arr(x, v), lambda j: lam(O, lambda o:
        call(j, at(o, x), o))))
    pair = at(L, Y, gen(lambda z: at(S, z, f.const(z, A))))
    ensure(isolate(v, {L: tag, A: b}, pair) is None, 'weakened answer')
    left = subst(pair, {L: at(tag, X, J), A: at(b, X, J)})
    right = at(S, X, f.const(X, at(b, X, J)))
    ensure(same(left, right) and uses(nf(left), J) == 1, 'two fields')
    print('PASS two fields keep X and one j but lose the input')

    v = maps.T
    reader = gen(lambda x: lam(arr(x, v), lambda j: gen(lambda z:
        f.const(z, lam(O, lambda o: call(j, at(o, x)))))))
    rebuilt = at(maps.tag(X), v, gen(lambda w: at(maps.E, w, at(reader, X, J))))
    ensure(alpha(f.infer(rebuilt, {'X'}, {'j': arr(X, v)})) == alpha(v), 'rebuild type')
    ensure(same(rebuilt, at(maps.E, X, at(reader, X, J))), 'rebuild')
    ensure(same(call(maps.root, rebuilt), maps.tag(X)), 'label')
    ensure(same(call(maps.decode(), rebuilt), at(reader, X, J)), 'reader')
    print('PASS ten-node encoder factors through tag and reader')


if __name__ == '__main__':
    boundary()
    total = 0
    for size in range(2, 8):
        for t in types(size):
            trial(t, total % 4, A if total % 2 else B, f.true if total % 3 else f.false)
            total += 1
    print('PASS isolated calls and positive slots for', total, 'closed payload types')
    for v in (I, f.Bool):
        for count in (0, 1, 2, 5, 20):
            for field in (A, B):
                for flag in (f.true, f.false):
                    trial(v, count, field, flag)
    print('PASS 40 handler retractions with up to 23 head calls')
