"""Route A #117. Extract one numeric choice program from a typed decoder."""
from cancellation import pair_type
from routing import subst
from stacks import (B, I, N, O, P, X, all_t, arguments, arr, at, b, bind, call,
                    checked, encoder, ensure, f, family, gen, h, l, lam, layer,
                    lift, loop, packet, pair, predicate, rebuild, receive, same,
                    fields, handler, selected, send, succ, t, w, zero)


def marker(a):
    return arr(N, a)


def inject(a, n, env):
    # Supply n at the final variable, ignoring every ordinary argument.
    if a[0] == 'T':
        return call(env[a[1]], n)
    if a[0] == 'arr':
        return f.const(lift(a[1], marker), inject(a[2], n, env))
    return gen(lambda x: lam(marker(x), lambda v:
               inject(f.sub(a[2], a[1], x), n, env | {x[1]: v})))


def translate(term, env):
    op, k, *args = term
    if op == 'v':
        return term
    if op == 'gen':
        return ('gen', k, lam(marker(('T', k)), lambda v:
                translate(args[0], env | {k: v})))
    if op == 'lam':
        return ('lam', k, lift(args[0], marker), translate(args[1], env))
    fn = translate(k, env)
    if op == 'app':
        return call(fn, translate(args[0], env))
    ensure(op == 'at', 'type operand')
    a = args[0]
    return at(fn, lift(a, marker), lam(N, lambda n: inject(a, n, env)))


def extract(u, d):
    # Compile before supplying a numeral, without normalizing d.
    i = 'v', 'index'
    path, binders = arguments(u)
    observer = gen(lambda z: lam(arr(z, u), lambda g: call(g, at(b, z))))
    raw = rebuild(at(call(d, i, packet(u, X, P, h, t, l)), u, observer), path)
    names = [X, P] + [('T', q[1]) for q in binders if q[0] == 'gen']
    args = {('v', q[1]): q[2] for q in binders if q[0] == 'lam'}
    ctx = {b: O, i: N, h: arr(X, P), t: arr(P, P), l: arr(P, u)} | args
    variables = {x[1] for x in names}
    r = f.infer(raw, variables, {x[1]: a for x, a in ctx.items()})
    ensure(r in names[2:], 'probe must end at a fresh atom')
    tags = {x[1]: ('v', next(f.ids)) for x in names}
    code = translate(raw, tags)
    marked = {x: lift(a, marker) for x, a in ctx.items()}
    checked(code, r, names, marked | {tags[x[1]]: marker(x) for x in names})
    prepared = subst(code, {k: inject(a, zero, tags) for k, a in args.items()})
    closed = subst(prepared, {x: N for x in names} |
                   {v: f.identity(N) for v in tags.values()} |
                   {h: f.const(N, zero), t: succ, b: inject(O, zero, {}),
                    l: lam(N, lambda m: inject(u, m, {}))})
    return checked(lam(N, lambda n: subst(closed, {
        i: gen(lambda a: f.const(marker(a), at(n, a)))})), arr(N, N))


def maps(u, test, choose, mode):
    gu, fu = layer(u), family(u)
    src, dst = pair_type(N, gu), pair_type(N, fu)

    def encode(i, w0):
        return pair(N, fu, i, call(encoder(u, call(test, i)), w0))

    def decode(i, v):
        def read(s, x, p, put, step, k):
            def result(z):
                q = at(call(choose, i), p, step, call(put, z))
                if mode == 'reopen':
                    q = at(v, p, receive(u, lambda *_: q))
                return call(k, q)
            return at(s, x, lam(x, result))

        def intro(fn):
            return gen(lambda y: lam(all_t(lambda a: arr(arr(a, u), y)),
                       lambda g: fn(y, g)))

        if mode == 'detour':
            decoded = at(v, gu, receive(u, lambda *args:
                         intro(lambda _, g: read(g, *args))))
        else:
            decoded = intro(lambda y, g:
                            at(v, y, receive(u, lambda *args: read(g, *args))))
        return pair(N, gu, i, decoded)

    e = lam(src, lambda a: at(a, dst, bind([N, gu], encode)))
    out = lam(dst, lambda a: at(a, src, bind([N, fu], decode)))
    d = bind([N, fu], lambda i, v: at(call(out, pair(N, fu, i, v)), gu,
             f.const(N, f.identity(gu))))
    return (checked(e, arr(src, dst)), checked(out, arr(dst, src)),
            checked(d, arr(N, fu, gu)))


def marked_family():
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
    return embed, back


def check_markers():
    # Remove Boolean markers from H even on a free package at free X.
    def star(a):
        return lift(a, lambda _: B)

    def pair_handler(r):
        return arr(N, family(X), r)

    def put(v):
        return gen(lambda y: f.const(B, lam(star(pair_handler(y)), lambda g:
                   at(v, y, bind([N, family(X)], lambda n, q:
                      call(g, gen(lambda a: f.const(B, at(n, a))),
                           call(embed_f, q)))))))

    def take(v):
        return gen(lambda y: lam(pair_handler(y), lambda g:
                   at(v, y, f.true, bind([star(N), star(family(X))], lambda n, q:
                      call(g, gen(lambda a: at(n, a, f.true)), call(back_f, q))))))

    embed_f, back_f = marked_family()
    source = pair_type(N, family(X))
    checked(put(w), star(source), [X], {w: source})
    term = take(put(w))
    checked(term, source, [X], {w: source})
    ensure(same(term, w), 'lost an open H(X) package')


def trial(u):
    # Row i accepts m exactly when i < 4 and m = i+1.
    def test_row(i, m):
        tests = [call(predicate([k == j+1 for k in range(5)]), m) for j in range(4)]
        # A separate finite table selects row i, default false.
        ans = f.false
        for j, val in enumerate(tests):
            row = predicate([k == j for k in range(4)])
            ans = at(call(row, i), B, val, ans)
        return ans

    test = checked(bind([N, N], test_row), arr(N, N, B))
    counts = [0, 0, 0]
    for choose, offset in [(succ, 1), (f.identity(N), 0), (f.const(N, zero), None)]:
        for mode in ('direct', 'reopen', 'detour'):
            f.steps = 0
            e, out, d = maps(u, test, choose, mode)
            selector = extract(u, d)
            for j in range(5):
                f.steps = 0
                i = loop(j, succ, zero)
                m = 0 if offset is None else j+offset
                value = call(selector, i)
                ensure(selected(u, call(d, i)) == m, 'normal form')
                ensure(same(value, loop(m, succ, zero)), 'compiled selection')
                ensure(same(call(test, i, value), f.true) == (j < 4 and m == j+1),
                       'accepted numeric choice')
                slot = pair(N, layer(u), i, w)
                back = call(out, call(e, slot))
                checked(back, pair_type(N, layer(u)), [], {w: layer(u)})
                ok = same(back, slot)
                # Eliminating a free package at G instead of the current
                # answer leaves a neutral detour. The count still reads back.
                ensure(ok == (mode == 'direct' and j < 4 and m == j+1), 'free result')
                counts[0] += 1
                counts[1] += int(j < 4 and m == j+1)
                counts[2] += int(ok)
    print('Choices, accepted, exact slots:', *counts)


if __name__ == '__main__':
    check_markers()
    print('Boolean markers removed from free H(X)')
    for typ in [all_t(lambda x: arr(B, x, x)), arr(I, lift(family(I), lambda _: B)),
                all_t(lambda x: arr(B, all_t(lambda y: arr(arr(y, x), y, x))))]:
        trial(typ)
