"""Route A #117. A private representation and arbitrary auxiliary assumptions."""
from callbacks import (C, zero, merge, select, choice, empty, layer, B, P, O, I, X,
                       f, checked, bind, all_t, arr, gen, lam, at, call, same,
                       ensure, existential, w)
from reuse import types, alpha
from routing import subst


def slot(a):
    return arr(C, a)


def star(a):
    if a[0] == 'T':
        return a
    if a[0] == 'arr':
        return arr(slot(star(a[1])), star(a[2]))
    x = 'T', a[1]
    return 'all', a[1], arr(x, layer(slot(x)), star(a[2]))


def defaults(a, scope):
    if a[0] == 'T':
        return scope[a]
    q = star(a)
    if a[0] == 'arr':
        point = f.const(slot(star(a[1])), defaults(a[2], scope)[0])
    else:
        x = 'T', a[1]
        point = 'gen', x[1], bind([x, layer(slot(x))], lambda p, m:
                                  defaults(a[2], scope | {x: (p, m)})[0])
    return point, empty(slot(q))


def compile_at(t, c, scope):
    def here(term):
        return compile_at(term, c, scope)
    if t[0] == 'v':
        return call(t, c)
    if t[0] == 'lam':
        return 'lam', t[1], slot(star(t[2])), here(t[3])
    if t[0] == 'app':
        return call(here(t[1]), lam(C, lambda b: compile_at(t[2], b, scope)))
    if t[0] == 'gen':
        x = 'T', t[1]
        return 'gen', x[1], bind([x, layer(slot(x))], lambda p, m:
              compile_at(t[2], c, scope | {x: (p, m)}))
    ensure(t[0] == 'at', 'syntax')
    return at(here(t[1]), star(t[2]), *defaults(t[2], scope))


def substitution():
    p, m, k, c = [('v', n) for n in ('p', 'm', 'k', 'c')]
    kinds = {p: X, m: layer(slot(X)), c: C}
    scope = {X: (p, m)}
    # Include a variable and compound operands with free and bound names.
    operands = [X, O, I, arr(I, X), all_t(lambda t: arr(X, t, X))]
    n = 0
    for size in range(1, 7):
        for a in types(size, (P,)):
            for t in operands:
                raw = f.sub(a, 'P', t)
                ensure(alpha(star(raw)) == alpha(f.sub(star(a), 'P', star(t))), 'type')
                left = defaults(a, {P: defaults(t, scope)})
                right = defaults(raw, scope)
                for l, r, ty in zip(left, right, [star(raw), layer(slot(star(raw)))],
                                    strict=True):
                    checked(r, ty, [X], kinds)
                    ensure(same(f.sub(l, 'P', star(t)), r), 'defaults')
                n += 1
    # A neutral k means that both extra arguments have to be forwarded.
    ctx = kinds | {k: slot(star(O))}
    good = compile_at(gen(lambda x: at(k, x)), c, scope)
    bad = gen(lambda x: bind([x, layer(slot(x))], lambda p, _:
              at(call(k, c), x, p, empty(slot(x)))))
    for actual, ok in [(good, True), (bad, False)]:
        checked(actual, star(O), [X], ctx)
        ensure(same(actual, call(k, c)) == ok, 'type eta')
    for t in operands:
        lhs = at(gen(lambda x: at(k, arr(I, x))), t)
        rhs = at(k, arr(I, t))
        beta = compile_at(lhs, c, scope)
        checked(beta, star(arr(I, t)), [X], ctx)
        ensure(same(beta, compile_at(rhs, c, scope)), 'type beta')
    print(n, 'type substitutions, open type beta and eta, wrong marker rejected')


def drive(h, q, u, r, methods, into, env):
    # env holds only possibly open PREMISES and the auxiliary b:O.
    n, m = len(methods), len(into)
    hq = f.sub(h, 'P', q)
    for t, a in [*[(t, arr(u, q)) for t in into], *[(t, hq) for t in methods],
                 (r, all_t(lambda p: arr(*[f.sub(h, 'P', p)]*n, *[p]*m, u)))]:
        checked(t, a, [], env)
    v, d = star(u), star(q)
    aux = 'v', 'b'
    gamma = {t: slot(star(a)) for t, a in env.items() if t != aux}
    replace = {aux: f.const(C, defaults(O, {})[0])}

    def run(t, c):
        return subst(compile_at(t, c, {}), replace)
    data = merge(star(hq), [lam(C, lambda b: run(t, b)) for t in methods])
    def inputs(x):
        return merge(d, [lam(C, lambda b: call(run(i, b), f.const(C, x))) for i in into])
    enc = lam(v, inputs)
    def field(p):
        return slot(f.sub(star(h), 'P', p))
    def read(p, pt, ks):
        selected = [select(ks, n, i) for i in range(n)]
        return lam(slot(p), lambda z: at(run(r, zero), p, pt, empty(slot(p)),
                   *selected, *(select(z, m, j) for j in range(m))))
    checked(data, field(d), [], gamma)
    checked(enc, arr(v, slot(d)), [], gamma)
    extra = defaults(q, {})[0]
    composed = call(read(d, extra, data), call(enc, w))
    checked(composed, v, [], gamma | {w: v})
    src = at(r, q, *methods, *(call(i, w) for i in into))
    exact = f.sub(run(src, zero), 'w', f.const(C, w))
    ensure(same(composed, exact), 'law at all indices')
    return field, read, data, enc, composed, gamma


def controls():
    # A reader at an external payload, with an uninhabited private state.
    # It uses a genuine auxiliary assumption both as an input and at a
    # wrong branch. The translated compilers must remove it completely.
    b = 'v', 'b'
    q, u = arr(I, O), O
    h = all_t(lambda a: arr(arr(arr(P, P, O), a), arr(O, a), a))
    def give(tag):
        return gen(lambda a: bind([arr(arr(q, q, O), a), arr(O, a)],
                   lambda l, r: call(l, bind([q, q], lambda y, z:
                       call(y, at(call(z, at(b, I)), I))))
                   if tag else call(r, b)))
    def recover(p, k, v, z):
        return at(k, O, lam(arr(p, p, O), lambda f: call(f, v, z)), f.const(O, b))
    r = gen(lambda p: bind([f.sub(h, 'P', p), p, p], lambda *xs: recover(p, *xs)))
    into = [lam(u, lambda x: f.const(I, x)), f.const(u, f.const(I, b))]
    for tag, row, ok in [(True, into, True), (False, into, False), (True, into[::-1], False)]:
        source = at(r, q, give(tag), *(call(i, w) for i in row))
        ensure(same(source, w) == ok, 'source control')
        *_, eq, gamma = drive(h, q, u, r, [give(tag)], row, {b: O})
        ensure(not gamma and not (f.free(eq) - {'w'}), 'unclosed context')
        ensure(same(eq, w) == ok, 'translated control')
    # Distinguish an arbitrary function of the index from a frozen value.
    y = 'v', 'y'
    check = lam(slot(X), lambda x: lam(C, lambda c: call(x, c)))
    bad = lam(slot(X), lambda x: f.const(C, call(x, zero)))
    for fn, ok in [(check, True), (bad, False)]:
        checked(fn, arr(slot(X), slot(X)), [X])
        ensure(same(call(fn, y), y) == ok, 'index dependency')
    print('Empty types, wrong branch, swapped inputs and frozen index')


def action(p, q, fn, t):
    return gen(lambda a: lam(all_t(lambda z: arr(arr(z, q), a)), lambda k:
           at(t, a, gen(lambda z: lam(arr(z, p), lambda j:
              at(k, z, lam(z, lambda x: call(fn, call(j, x)))))))))


def split(h, q, u, r, methods, inputs, env):
    v, d, target = star(u), star(q), star(existential(h))
    field, read, data, enc, composite, ctx = drive(h, q, u, r, methods, inputs, env)
    def handler(a):
        return all_t(lambda p: arr(p, layer(slot(p)), field(p), a))
    def encode(t, a):
        return bind([a, layer(slot(a)), slot(handler(a))], lambda _, m, k:
              at(call(k, zero), d, defaults(q, {})[0], action(v, slot(d), enc, t), data))
    def decode(t):
        k = gen(lambda p: bind([p, layer(slot(p)), field(p)], lambda x, m, ks:
                action(slot(p), v, read(p, x, ks), m)))
        return at(t, layer(v), empty(v), empty(slot(layer(v))), f.const(C, k))
    e = checked(lam(layer(v), lambda t: gen(lambda a: encode(t, a))),
                arr(layer(v), target), [], ctx)
    d0 = checked(lam(target, decode), arr(target, layer(v)), [], ctx)
    result = call(d0, call(e, w))
    checked(result, layer(v), [], ctx | {w: layer(v)})
    expected = action(v, v, ('lam', 'w', v, composite), w)
    ensure(same(result, expected), 'mapped reader')
    if not ctx:
        ensure(not (f.free(result) - {'w'}) and same(result, w), 'unconditional split')
        return
    ensure(not same(result, w), 'before premise')
    ensure(same(action(v, v, f.identity(v), w), w), 'if premise holds')
    print('Conditional composite,', len(methods), 'operations and', len(inputs),
          'inputs, Q=U is', alpha(q) == alpha(u))


def conditional(h, q, n, m):
    u = existential(h)
    r = 'v', 'reader'
    inputs = [('v', 'input'+str(a)) for a in range(m)]
    methods = [('v', 'op'+str(a)) for a in range(n)]
    env = {r: all_t(lambda p: arr(*[f.sub(h, 'P', p)]*n, *[p]*m, u))}
    env.update({i: arr(u, q) for i in inputs})
    env.update({t: f.sub(h, 'P', q) for t in methods})
    split(h, q, u, r, methods, inputs, env)


def separate():
    # Local preimage example. No assumption that G(O) reaches O.
    b, x, y, k, l, p, q = [('v', a) for a in ('b', 'x', 'y', 'k', 'l', 'p', 'q')]
    z = 'T', 'Z'
    term = call(k, at(call(l, q), P, p))
    checked(term, O, [P, z], {k: arr(P, O), l: arr(z, I), p: P, q: z})
    actual = arr(I, O)
    h = lam(actual, lambda g: call(g, at(b, I)))
    def aux(t):
        return gen(lambda a: lam(a, lambda v: call(f.const(O, v), t)))
    concrete = subst(term, {P: actual, z: I, k: h, p: f.const(I, x), l: f.identity(I)})
    for replacement, ok in [(aux(x), True), (aux(y), True),
                            (aux(at(b, O)), True), (at(b, I), False)]:
        trial = f.sub(concrete, 'q', replacement)
        checked(trial, O, [], {x: O, y: O, b: O})
        ensure(same(trial, x) == ok, 'separate copies inside inputs')
    r = gen(lambda a: bind([arr(a, O), a], lambda g, v:
            call(g, at(call(f.identity(I), aux(at(b, O))), a, v))))
    split(arr(P, O), actual, O, r, [h], [lam(O, lambda t: f.const(I, t))], {b: O})
    print('Two pairs, transformed private input and incorrect whole-input replacement')


def bounded_chain(n):
    b = 'v', 'b'
    source = [O]
    for _ in range(n+1):
        source.append(layer(source[-1]))
    q = source[n]
    def lift(a, z, g):
        return lam(layer(a), lambda x: action(a, z, g, x))
    def fields(p):
        return [arr(p, O), arr(p, layer(p))]
    h = all_t(lambda a: arr(arr(*fields(P), a), a))
    pad = lam(O, lambda v: gen(lambda a: lam(all_t(lambda z: arr(arr(z, O), a)),
                    lambda k: at(k, I, f.const(I, v)))))
    drop = lam(layer(O), lambda u: at(u, O, gen(lambda z: lam(arr(z, O), lambda j:
               call(j, at(b, z))))))
    base = f.identity(O)
    for a, z in zip(source, source[1:]):
        checked(drop, arr(z, a), [], {b: O})
        checked(pad, arr(a, z))
        ensure(same(call(drop, call(pad, w)), w), 'open padding')
        if a == q:
            break
        base = lam(z, lambda x: call(base, call(drop, x)))
        drop, pad = lift(z, a, drop), lift(a, z, pad)
    offer = gen(lambda a: lam(arr(*fields(q), a), lambda k: call(k, base, pad)))
    def get(p, start, step):
        read = start
        for a in source[:n]:
            read = lam(p, lambda v: action(p, a, read, call(step, v)))
        return read
    r = gen(lambda p: lam(f.sub(h, 'P', p), lambda tab: at(tab, arr(p, q),
            bind(fields(p), lambda start, step: get(p, start, step)))))
    ensure(same(at(r, q, offer, w), w), 'actual reader')
    split(h, q, q, r, [offer], [f.identity(q)], {b: O})
    print('G^'+str(n)+'(O) reader and free G split into one fixed translated type')


if __name__ == '__main__':
    substitution()
    controls()
    separate()
    for j, (h, q) in enumerate([(arr(P, I), layer(I)), (choice(P), O),
                               (layer(arr(P, P)), arr(O, B))], 1):
        f.steps = 0
        conditional(h, q, j, j % 3 + 1)
    for n in range(5):
        f.steps = 0
        bounded_chain(n)
