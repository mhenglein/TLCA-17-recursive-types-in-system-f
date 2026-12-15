"""Route A #117. Can a decoder combine fields which separately lose j?"""
from itertools import product

from cancellation import (I, J, X, Y, abstract, all_t, arguments, arr, at, call,
                          checked, ensure, f, gen, iid, lam, nf, rebuild, same,
                          subst, types)
from private import bind, layer, w
from probe import lift, mark
from routing import spine

P, Q, R = [('T', name) for name in ('P', 'Q', "X'")]
g = 'v', 'g'


def signs(t, a, pos=True):
    if t[0] == 'T':
        return {pos} if t == a else set()
    if t[0] == 'all':
        return set() if t[1] == a[1] else signs(t[2], a, pos)
    return signs(t[1], a, not pos) | signs(t[2], a, pos)


def reach(fields, private, a, positive=False):
    """A private leaf is shared by every field mentioning its binder."""
    edges = set()
    for i, t in enumerate(fields):
        if positive in signs(t, a):
            edges.add((a, i))
        for p, m in private.items():
            for outer, inner in product(signs(t, p), signs(m, a)):
                edge = i, (p, inner)
                edges.add(edge if (outer == inner) != positive else edge[::-1])
    reached = {a}
    while True:
        more = {v for u, v in edges if u in reached} - reached
        if not more:
            return reached
        reached.update(more)


def recolor(t, colors, pos=True):
    if t == X:
        return colors[pos]
    if t[0] == 'T':
        return t
    if t[0] == 'all':
        return 'all', t[1], recolor(t[2], colors, pos)
    return arr(recolor(t[1], colors, not pos), recolor(t[2], colors, pos))


def cast(a, b):
    """Build a System F term a -> b from g:X' -> X, or fail."""
    if a == b:
        return f.identity(a)
    if (a, b) == (R, X):
        return g
    if a[0] == b[0] == 'arr':
        u, v = cast(b[1], a[1]), cast(a[2], b[2])
        return lam(a, lambda h: lam(b[1], lambda x: call(v, call(h, call(u, x)))))
    if a[0] == b[0] == 'all':
        return lam(a, lambda h: gen(lambda z: call(
            cast(f.sub(a[2], a[1], z), f.sub(b[2], b[1], z)), at(h, z))))
    raise ValueError('cannot cast')


def allowed(a, b):
    # Independent structural test of the one-way order on concrete types.
    if a == b or (a, b) == (R, X):
        return True
    if a[0] == b[0] == 'arr':
        return allowed(b[1], a[1]) and allowed(a[2], b[2])
    return a[0] == b[0] == 'all' and a[1] == b[1] and allowed(a[2], b[2])


def cuts(fields, m, positive):
    """Independently enumerate both colors per supplier and per private leaf."""
    actual = [f.sub(t, 'P', m) for t in fields]
    possible = set()

    def variants(t):
        if t == X:
            yield from [X, R]
        elif t[0] == 'T':
            yield t
        elif t[0] == 'all':
            for body in variants(t[2]):
                yield ('all', t[1], body)
        else:
            for left, right in product(variants(t[1]), variants(t[2])):
                yield arr(left, right)

    public = R if positive else X
    for hybrid, colors in product(variants(m), product((X, R), repeat=len(fields))):
        if all(allowed(f.sub(u, 'X', c), subst(t, {X: public, P: hybrid}))
               for c, u, t in zip(colors, actual, fields, strict=True)):
            possible.update(i for i, c in enumerate(colors) if c != public)
    return possible


def check_casts(fields, m):
    for positive in (False, True):
        manual = cuts(fields, m, positive)
        hit = reach(fields, {P: m}, X, positive)
        ensure(manual == set(range(len(fields))) - hit, 'missed cut')
    hit = reach(fields, {P: m}, X)
    hybrid = recolor(m, [X if (P, s) in hit else R for s in (False, True)])
    for i, t in enumerate(fields):
        f.steps = 0
        u = f.sub(t, 'P', m)
        a = u if i in hit else f.sub(u, 'X', R)
        b = f.sub(t, 'P', hybrid)
        term = checked(cast(a, b), arr(a, b), [X, R], {g: arr(R, X)})
        ensure(same(subst(term, {R: X, g: f.identity(X)}), f.identity(u)), 'cast at id')
    return hybrid

B, btag = ('T', 'B'), ('v', 'marker')


def augment(t):
    return lift(t, lambda _: B)


def possible_sources(target, fields, private, atoms):
    valid = set(range(len(fields)))
    for a in [*atoms, B]:
        for polarity in signs(augment(target), a):
            valid &= reach(list(map(augment, fields)),
                           {p: augment(m) for p, m in private.items()}, a, polarity)
    return valid


def marked(t, names):
    return mark(t, lambda _: gen(lambda _: btag),
                {a[1]: btag for a in names}, lambda _: B)


def recover(atoms, u, fields, private, values, body, default, expected):
    """Check open recovery, label the surviving j, extract its decoder."""
    f.steps = 0
    jtype = arr(*atoms, u)
    xs = [('v', 'v' + str(i)) for i in range(len(fields))]
    names = [*atoms, *private]
    checked(body, jtype, names, dict(zip(xs, fields, strict=True)))
    actual = [subst(t, private) for t in fields]
    js = [('v', 'j' + str(i)) for i in range(len(fields))]
    for t, value in zip(actual, values, strict=True):
        checked(value, t, atoms, {J: jtype})
    labeled = {x: f.sub(v, 'j', z) for x, v, z in zip(xs, values, js, strict=True)}
    mixed = subst(subst(body, private), labeled)
    checked(mixed, jtype, atoms, {z: jtype for z in js})
    original = subst(mixed, {z: J for z in js})
    ensure(same(original, J) == (expected is not None), 'open equation')
    if expected is None:
        return
    i = expected
    ensure(nf(mixed) == js[i], 'wrong source')
    ensure(i in possible_sources(jtype, fields, private, atoms), 'missing directed path')
    marked_body = subst(marked(body, names), {p: augment(m) for p, m in private.items()})
    result = subst(marked_body, {x: marked(v, atoms) for x, v in labeled.items()})
    checked(result, augment(jtype), [*atoms, B],
            {z: augment(jtype) for z in js} | {btag: B})
    ensure(nf(result) == js[i], 'marker changed the selected field')
    checked(default, u)
    blank = bind(atoms, lambda *_: default)
    others = {x: f.sub(v, 'j', blank) for x, v in zip(xs, values, strict=True)}
    del others[xs[i]]
    read = subst(subst(body, private), others)
    checked(read, jtype, atoms, {xs[i]: actual[i]})
    ensure(same(f.sub(read, xs[i][1], values[i]), J), 'single field')
    # Extract the single stack with the selected field still opaque.
    pi, binders = arguments(jtype)
    head, args = spine(f.head(rebuild(read, pi)))
    ensure(head == xs[i] and all('j' not in f.free(a) for _, a in args), 'stack')
    dec = abstract(binders, rebuild(values[i], args))
    ensure(same(dec, J), 'stack recovery')


def decoy():
    t = arr(X, I)
    pi, _ = arguments(t)
    goal = rebuild(J, pi)
    # All raw stacks would wrongly reject identity. Its supplied J fails.
    ensure(same(rebuild(call(f.identity(t), J), pi), goal), 'raw stack control')
    # A test operand might mention j without returning it.
    twice = lam(X, lambda x: gen(lambda r: lam(r, lambda y:
                at(call(J, x), r, at(call(J, x), r, y)))))
    checked(twice, t, [X], {J: t})
    ensure(not same(rebuild(twice, pi), goal), 'twice collapsed')
    holder = f.const(t, J)
    for arg in (twice, f.sub(twice, 'j', f.const(X, iid))):
        ensure(same(rebuild(call(holder, arg), pi), goal), 'default changed head')


def controls():
    a, b, c, d = [('v', 'v' + str(k)) for k in range(4)]
    ident = f.identity
    # Neither of the first two fields sees both names. The third receives both
    # through two different private types. A fourth supplier competes for j.
    h = arr(X, Y, I)
    fields = [arr(X, P), arr(Y, Q), arr(P, Q, I), h]
    body = bind([X, Y], lambda x, y: call(c, call(a, x), call(b, y)))
    vals = [ident(X), ident(Y), J, J]
    recover([X, Y], I, fields, {P: X, Q: Y}, vals, body, iid, 2)
    recover([X, Y], I, fields, {P: X, Q: Y}, vals, d, iid, 3)
    # A private type negative in X. The flow through P reverses.
    fields = [arr(X, P, I), P]
    vals = [lam(X, lambda x: lam(arr(X, I), lambda h: call(h, x))), J]
    recover([X], I, fields, {P: arr(X, I)}, vals, lam(X, lambda x: call(a, x, b)), iid, 1)
    # Mere connections do not imply that the supplied functions work.
    fields = [arr(X, P), P, arr(P, I)]
    vals = [lam(X, lambda x: f.const(X, x)), ident(X),
            lam(arr(X, X), lambda h: iid)]
    recover([X], I, fields, {P: arr(X, X)}, vals,
            lam(X, lambda x: call(c, call(a, x))), iid, None)
    # The third field now takes an X and uses j.
    fields[2] = arr(X, P, I)
    vals[2] = lam(X, lambda x: lam(arr(X, X), lambda h: call(J, call(h, x))))
    recover([X], I, fields, {P: arr(X, X)}, vals,
            lam(X, lambda x: call(c, x, call(a, x))), iid, 2)
    # Losing a coordinate must fail even if the other coordinate is available.
    fields = [arr(X, I), arr(Y, I)]
    vals = [f.const(X, iid), f.const(Y, iid)]
    recover([X, Y], I, fields, {}, vals,
            bind([X, Y], lambda x, y: call(a, x)), iid, None)


def sites(u, body, s, local, abstract_types):
    """Use distinct fresh binders, with s already fully applied."""
    if body == s:
        raise ValueError('expand s first')
    if body[0] == 'v':
        return
    if body[0] == 'gen':
        yield from sites(u, body[2], s, local, [*abstract_types, ('T', body[1])])
    elif body[0] == 'lam':
        yield from sites(u, body[3], s, local | {body[1]: body[2]}, abstract_types)
    elif body[0] == 'app' and body[1][:2] == ('at', s):
        z, q = body[1][2], body[2]
        if z in abstract_types:
            # Overestimate every private operand by allowing both signs
            # of the input and of the quantifier marker simultaneously.
            both = arr(z, layer(I), z)
            private = {p: both for p in abstract_types if p != z}
            fields = [t for v, t in local.items() if v in f.free(q)]
            yield possible_sources(arr(z, u), fields, private, [z])
        yield from sites(u, q, s, local, abstract_types)
    else:
        yield from sites(u, body[1], s, local, abstract_types)
        if body[0] == 'app':
            yield from sites(u, body[2], s, local, abstract_types)


def inspect_site(v, u, dec):
    s = 'v', 's'
    body = nf(at(call(dec, w), Y, s))
    checked(body, Y, [Y], {w: v, s: all_t(lambda z: arr(arr(z, u), Y))})
    return list(sites(u, body, s, {w[1]: v}, []))


def rebuild_package():
    def handler(r):
        return all_t(lambda z: all_t(lambda p: arr(arr(z, p), arr(layer(I), p), r)))

    v = all_t(lambda r: arr(handler(r), r))

    def put(z, p, h, k):
        return gen(lambda r: lam(handler(r), lambda t: at(at(t, z), p, h, k)))

    seed = put(I, I, f.identity(I), f.const(layer(I), iid))
    value = put(X, v, J, f.const(layer(I), seed))
    checked(value, v, [X], {J: arr(X, v)})

    def received(s, z, p, h, k):
        return at(s, z, lam(z, lambda x: put(z, p, f.const(z, call(h, x)), k)))

    def op(s):
        return gen(lambda z: gen(lambda p: bind([arr(z, p), arr(layer(I), p)],
                   lambda h, k: received(s, z, p, h, k))))

    dec = lam(v, lambda t: gen(lambda r: lam(all_t(lambda z: arr(arr(z, v), r)),
              lambda s: at(t, r, op(s)))))
    checked(dec, arr(v, layer(v)))
    ensure(inspect_site(v, v, dec) == [set()], 'disconnected site survived')
    s = 'v', 's'
    result = nf(at(call(dec, value), Y, s))
    ensure(result[1] == at(s, X) and result[2] != J, 'wrong failure')


def relay():
    # The same decoder works with the map in either slot.
    u = all_t(lambda r: arr(all_t(lambda _: r), r))
    seed = gen(lambda r: lam(all_t(lambda _: r), lambda k: at(k, I)))

    def handler(r):
        return all_t(lambda z: all_t(lambda p: arr(arr(z, p), arr(p, u), r)))

    def compose(z, h, k):
        return lam(z, lambda x: call(k, call(h, x)))

    def receive(r, s):
        return gen(lambda z: gen(lambda p: bind([arr(z, p), arr(p, u)],
                   lambda h, k: at(s, z, compose(z, h, k)))))

    v = all_t(lambda r: arr(handler(r), r))
    dec = lam(v, lambda t: gen(lambda r: lam(all_t(lambda z: arr(arr(z, u), r)),
              lambda s: at(t, r, receive(r, s)))))
    checked(dec, arr(v, layer(u)))
    fields = [arr(X, P), arr(P, u)]
    h, k = ('v', 'v0'), ('v', 'v1')
    ensure(inspect_site(v, u, dec) == [{0, 1}], 'missed working site')
    for i in range(2):
        def fill(z, j):
            return (z, f.identity(z), j) if i else (u, j, f.identity(u))

        def send(k0):
            return gen(lambda z: lam(arr(z, u), lambda j: at(at(k0, z), *fill(z, j))))

        enc = lam(layer(u), lambda p: gen(lambda r: lam(handler(r), lambda k0:
                  at(p, r, send(k0)))))
        checked(enc, arr(layer(u), v))
        ensure(same(call(dec, call(enc, w)), w), 'free package')
        m, *values = fill(X, J)
        ensure(possible_sources(arr(X, u), fields, {P: m}, [X]) == {i}, 'ambiguous')
        recover([X], u, fields, {P: m}, values, compose(X, h, k), seed, i)

    # At P=U the first field literally has the target type, yet both
    # fields produce P. No negative P connects the sources.
    blocked = [arr(X, P), arr(u, P)]
    for m in (X, u, arr(X, u, X)):
        ensure(not possible_sources(arr(X, u), blocked, {P: m}, [X]), 'false link')
    recover([X], u, blocked, {P: u}, [J, f.identity(u)],
            f.const(X, seed), seed, None)


def main():
    decoy()
    controls()
    relay()
    rebuild_package()
    ensure(check_casts([arr(X, P), P], arr(X, X)) == arr(R, X), 'hybrid')
    small = [t for n in range(1, 5) for t in types(n, (P, X))]
    witnesses = [X, arr(X, X), arr(X, I), arr(I, X), I,
                 all_t(lambda z: arr(arr(z, X), X, z))]
    total = 0
    for m, a, b in product(witnesses, small, small):
        # The enumerator reuses binder names. Its negative integer names are
        # disjoint from all the free names and the generated witness binders.
        check_casts([a, b], m)
        total += 1
    print('Open relays, marked selections and decoder sites passed')
    print(f'{total} two-field interfaces, both graph directions checked, casts at id passed')


if __name__ == '__main__':
    main()
