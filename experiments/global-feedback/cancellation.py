"""Route A #117. Extract the underlying maps and challenge the fresh input."""
from probe import lift
from guard import step
from routing import rebuild, spine, subst
from one_map import pair, pair_type
from reuse import (I, J, O, S, X, Y, abort, alpha, all_t, arr, at, call, ensure,
                   f, gen, iid, lam, layer, nf, observe, pack, same, types)


x, u, v, w = [('v', name) for name in ('x', 'u', 'v', 'w')]


def checked(term, typ, names=(), env=None):
    gamma = {} if env is None else {a[1]: b for a, b in env.items()}
    result = f.infer(term, {a[1] for a in names}, gamma)
    ensure(alpha(result) == alpha(typ), 'wrong type')
    if env is None and not names:
        ensure(not f.free(term), 'not closed')
    return term


def arguments(t):
    stack, binders = [], []
    while t[0] != 'T':
        z = next(f.ids)
        if t[0] == 'all':
            a = 'T', z
            stack.append(('at', a))
            binders.append(('gen', z))
            t = f.sub(t[2], t[1], a)
        else:
            stack.append(('app', ('v', z)))
            binders.append(('lam', z, t[1]))
            t = t[2]
    return stack, binders


def abstract(binders, term):
    for b in reversed(binders):
        term = (*b, term)
    return term


def select(t, fields, ps, r, seed):
    # ps and r are bodies at fresh X,x. Each g names a field of type X→V.
    gs = list(fields)
    for g in gs:
        checked(ps[g], fields[g], [X], {x: X, J: arr(X, t)})
    checked(r, t, [X], {x: X} | {g: arr(X, fields[g]) for g in gs})
    pi, binders = arguments(t)
    q = rebuild(r, pi)
    fn = {g: ('lam', 'x', X, ps[g]) for g in gs}
    ensure(same(subst(r, fn), call(J, x)), 'premise')
    calls = {}
    while True:
        h, stack = spine(f.head(q))
        if h not in fields:
            break
        jr = 'v', next(f.ids)
        calls[jr] = h, stack
        q = rebuild(f.sub(fn[h], 'j', jr), stack)
    ensure(h in calls, 'no selected call')
    j0 = 'v', next(f.ids)
    rest = {g: f.sub(fn[g], 'j', j0) for g in gs}
    ensure(same(subst(q, rest), rebuild(call(h, x), pi)), 'mixed answer')
    chosen, args = calls[h]
    args = [(op, subst(a, rest)) for op, a in args]
    (_, b), *sigma = args
    ensure(nf(b) == x, 'selected input changed')
    before = [nf(subst(args[0][1], rest)) for _, args in calls.values()]
    if len(fields) == 1:
        earlier = next(iter(calls))
        ensure(earlier != h and any(earlier[1] in f.free(arg) for _, arg in sigma),
               'first map did not reach the selected stack')
    # Retype the selected P at a new type, leaving the rest of the spine alone.
    z, k, z0 = ('T', 'Z'), ('v', 'k'), ('v', 'z')
    fresh = rebuild(subst(ps[chosen], {X: z, J: k, x: z0}), sigma)
    env = {x: X, k: arr(z, t), z0: z, j0: arr(X, t)}
    env.update({jr: arr(X, t) for jr in calls if jr != h})
    checked(abstract(binders, fresh), t, [X, z], env)
    ensure(same(fresh, rebuild(call(k, z0), pi)), 'fresh argument')
    enc = lam(t, lambda a: subst(ps[chosen], {X: I, J: f.const(I, a), x: iid}))
    chosen_type = fields[chosen]
    if seed is None:
        ensure(len(gs) == 1, 'need a seed')
        seed = subst(r, {X: I, x: iid, chosen: f.const(I, v)})
    dummy = f.const(I, seed)
    replacements = {X: I, x: iid, j0: dummy} | {jr: dummy for jr in calls if jr != h}
    dec = 'lam', 'v', chosen_type, abstract(binders, subst(rebuild(v, sigma), replacements))
    checked(enc, arr(t, chosen_type))
    checked(dec, arr(chosen_type, t))
    ensure(same(call(dec, call(enc, u)), u), 'extraction')
    return chosen, sum(arg != x for arg in before)


def package(fields):
    return all_t(lambda a: arr(all_t(lambda z:
        arr(*(arr(z, field) for field in fields.values()), a)), a))


def lifted(t, fields, ps, r, depth):
    # Check both maps on a variable at the entire existential type.
    def adapt(z, j, k):
        return at(k, z, *(lam(z, lambda a: subst(p, {X: z, J: j, x: a}))
                          for p in ps.values()))

    def receive(z, s, n):
        def collect(items, env):
            if items:
                (key, ty), *rest = items
                return lam(arr(z, ty), lambda a: collect(rest, env | {key: a}))
            out = at(s, z, lam(z, lambda a: subst(r, env | {X: z, x: a})))
            for _ in range(n):
                out = f.const(I, out)
            return out
        return collect(list(fields.items()), {})

    a = package(fields)
    e = lam(layer(t), lambda p: gen(lambda y:
        lam(all_t(lambda z: arr(*(arr(z, field) for field in fields.values()), y)),
            lambda h: at(p, y, gen(lambda z: lam(arr(z, t), lambda j: adapt(z, j, h)))))))

    def decode(p, y, s, n):
        answer = arr(*([I] * n), y)
        return at(p, answer, gen(lambda z: receive(z, s, n)), *([iid] * n))

    def decoder(n):
        return lam(a, lambda p: gen(lambda y: lam(all_t(lambda z: arr(arr(z, t), y)),
            lambda s: decode(p, y, s, n))))

    checked(e, arr(layer(t), a))
    for n in (0, depth):
        d = checked(decoder(n), arr(a, layer(t)))
        term = call(d, call(e, w))
        ensure(same(term, w) == (n == 0), 'free package')
        constructed = f.sub(term, 'w', pack(t, X, J))
        ensure(same(constructed, pack(t, X, J)) and observe(t, constructed), 'package')


def trial(result, two, depth):
    f.steps = 0
    t = arr(I, result)
    data, gate = ('v', 'data'), ('v', 'gate')
    field = pair_type(f.Bool, t)
    fields = {data: field}
    ps = {data: pair(f.Bool, t, f.true, call(J, x))}
    seed = None
    if two:
        fields[gate], ps[gate] = f.Bool, f.true
        seed = f.const(I, iid)
        checked(seed, t)

    def reply(h, wrong):
        other = at(h, X, x)
        def read(arg):
            return call(at(call(data, arg), t, f.const(f.Bool, f.identity(t))), h)

        chosen = other if wrong else x
        if two:
            return at(call(gate, other), result, read(chosen), read(other))

        def choose(bit, old):
            # The first map is still in the final argument when data is called
            # for the second time. The selected handler drops that argument.
            handler = f.const(f.Bool, lam(t, lambda child: f.const(t, call(child, h))))
            current = at(call(data, chosen), arr(t, result), handler, old)
            return at(bit, result, current, read(other))
        return at(call(data, other), result, lam(f.Bool, lambda bit:
            lam(t, lambda old: choose(bit, old))))

    r = lam(I, lambda h: reply(h, False))
    broken = lam(I, lambda h: reply(h, True))
    ensure(select(t, fields, ps, r, seed) == (data, 1), 'nonvariable first input')
    moves = {g: ('lam', 'x', X, p) for g, p in ps.items()}
    checked(subst(broken, moves), t, [X], {J: arr(X, t), x: X})
    ensure(not same(subst(broken, moves), call(J, x)), 'wrong input survived')
    lifted(t, fields, ps, r, depth)


def depth(a):
    if a[0] == 'T':
        return 0
    if a[0] == 'all':
        return 1 + depth(a[2])
    return max(depth(a[1]), depth(a[2]))


def marker(a):
    return arr(arr(arr(I, a), arr(a, I), a), a, a)


def default(a):
    return f.const(marker(a)[1], f.identity(a))


def smaller(body):
    # Test p,q without assuming the disputed retraction D^m ≤ W.
    f.steps = 0
    a0 = 'T', 'A'
    marked = lift(body, marker)

    def inst(b, a):
        return f.sub(b, 'A', a)

    def field(a):
        return inst(marked, a)

    base = all_t(lambda a: arr(all_t(lambda z:
        arr(arr(z, inst(body, a)), arr(z, a), a)), a))
    t, small = lift(base, marker), field(I)
    ensure(depth(small) < depth(base), 'depth')

    def move(b, z, src, dst, up, down):
        if b[0] == 'T':
            return call(up, z) if b == a0 else z
        if b[0] == 'all':
            return gen(lambda l: move(f.sub(b[2], b[1], l), at(z, l), src, dst, up, down))
        return lam(inst(b[1], dst), lambda p:
            move(b[2], call(z, move(b[1], p, dst, src, down, up)), src, dst, up, down))

    def write_at(a, m, k):
        seed = at(k, O, default(O), abort(field(a)), abort(a))
        def request(up, down):
            reader = lam(X, lambda x1: move(marked, call(J, x1), I, a, up, down))
            return at(k, X, default(X), reader, f.const(X, seed))
        return call(m, lam(arr(I, a), lambda up:
            lam(arr(a, I), lambda down: request(up, down))), seed)

    p = gen(lambda a: lam(marker(a), lambda m:
        lam(all_t(lambda z: arr(marker(z), arr(z, field(a)), arr(z, a), a)),
            lambda k: write_at(a, m, k))))
    checked(p, t, [X], {J: arr(X, small)})

    a = pair_type(I, Y)
    up = lam(I, lambda z: pair(I, Y, z, at(S, O, abort(small))))
    down = lam(a, lambda r: at(r, I, lam(I, lambda z: f.const(Y, z))))
    extra = lam(marker(a)[1], lambda h: f.const(a, call(h, up, down)))

    def receive(z, g):
        back = lam(z, lambda x1: move(marked, call(g, x1), a, I, down, up))
        return pair(I, Y, iid, at(S, z, back))
    k = gen(lambda z: f.const(marker(z), lam(arr(z, field(a)), lambda g:
        f.const(arr(z, a), receive(z, g)))))
    out = at(at(p, a, extra, k), Y, f.const(I, f.identity(Y)))
    checked(out, Y, [X, Y], {J: arr(X, small), S: step(small, Y)})
    ensure(same(out, at(S, X, J)), 'transport did not cancel')


def mixed(t):
    # Depend on the answer at both polarities, independent of the hidden type.
    def field(a):
        return pair_type(arr(a, a), t)

    def k(a):
        return all_t(lambda z: arr(arr(z, field(a)), a))

    def store(a, handler):
        return gen(lambda z: lam(arr(z, t), lambda j:
            at(handler, z, lam(z, lambda p:
                pair(arr(a, a), t, f.identity(a), call(j, p))))))

    def read(y, s, padded):
        a = arr(I, y) if padded else y

        def reply(z, g):
            out = at(s, z, lam(z, lambda p:
                at(call(g, p), t, f.const(arr(a, a), f.identity(t)))))
            return f.const(I, out) if padded else out
        answer = at(coded, a, gen(lambda z: lam(arr(z, field(a)), lambda g: reply(z, g))))
        return call(answer, iid) if padded else answer

    package_type = all_t(lambda a: arr(k(a), a))
    enc = lam(layer(t), lambda p: gen(lambda a:
        lam(k(a), lambda h: at(p, a, store(a, h)))))
    checked(enc, arr(layer(t), package_type))
    coded = call(enc, w)
    for padded in (False, True):
        restored = gen(lambda y: lam(all_t(lambda z: arr(arr(z, t), y)),
            lambda s: read(y, s, padded)))
        checked(restored, layer(t), [], {w: layer(t)})
        ensure(same(restored, w) == (not padded), 'mixed answer type')
        opened = f.sub(restored, 'w', pack(t, X, J))
        ensure(same(opened, pack(t, X, J)) and observe(t, opened), 'mixed package')


def fixed():
    t = pair_type(O, I)
    a = lam(arr(O, I), lambda j: lam(O, lambda o: pair(O, I, o, call(j, o))))
    b = lam(arr(O, t), lambda g: lam(O, lambda o: at(call(g, o), I, f.const(O, f.identity(I)))))
    checked(a, arr(arr(O, I), O, t))
    checked(b, arr(arr(O, t), O, I))
    ensure(same(call(b, call(a, J)), J), 'fixed input')
    print('PASS fixed input O makes a noncancellable pair')


if __name__ == '__main__':
    fixed()
    cases = 0
    for size in range(1, 7):
        for body in types(size, (('T', 'A'),)):
            smaller(body)
            cases += 1
    print('PASS', cases, 'strict depth drops and transported one-map equalities')
    for payload in (O, I, f.Bool, layer(O)):
        mixed(payload)
    print('PASS 4 answer-dependent fields with both polarities')
    total = 0
    for size in range(2, 8):
        for d in types(size):
            trial(d, False, total % 4 + 1)
            total += 1
    print('PASS', total, 'single fields with an earlier map in the selected call')
    for n in (1, 2, 4, 8, 16):
        trial(I, True, n)
    print('PASS 5 shared pairs of fields with answer padding up to 16')
    print('PASS all extracted maps, wrong-input controls and package distinctions')
