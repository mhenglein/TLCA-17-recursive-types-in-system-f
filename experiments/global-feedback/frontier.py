"""Route A #117. Independent tests for the cut and the weight argument."""
from itertools import product

from cancellation import I, O, X, all_t, arr, at, call, checked, ensure, f, gen, lam, same
from private import B, bind
from routing import subst


def mask():
    # One public Boolean is consumed before p. The residual captures it
    # under a private choice. Two further Boolean calls survive the cut.
    c0, c1, c2 = [('T', i) for i in ('C0', 'C1', 'C2')]
    p, w, a, b, q = [('v', i) for i in ('p', 'w', 'a', 'b', 'q')]

    def domain(x, c):
        return all_t(lambda y: arr(c, arr(x, y), x))

    def source(c):
        return all_t(lambda x: arr(domain(x, c), x))

    def public(k):
        return all_t(lambda x: arr(domain(x, c1), *([B]*k), x))

    def convert(x, c, op, z):
        return gen(lambda y: lam(c, lambda m: at(z, y, call(op, m))))

    def residual(x, z, first, second, third):
        selector = at(second, B, third, first)
        read = convert(x, c0, a, z)
        dead = at(first, domain(x, c0), read, read)
        return at(selector, domain(x, c0), read, dead)

    merged = {c0: I, c1: I, c2: I, a: f.identity(I), b: f.identity(I)}
    for k in (1, 3):
        def slots(gs):
            return gs if k == 3 else gs*3

        def body(x, z, *gs):
            first, second, third = slots(gs)
            arg = residual(x, z, first, second, third)
            return at(first, x, at(p, x, arg), at(q, x))

        e = gen(lambda x: bind([domain(x, c1)] + [B]*k, lambda *xs: body(x, *xs)))
        d = lam(public(k), lambda t: gen(lambda x: lam(domain(x, c2), lambda z:
                at(t, x, convert(x, c1, b, z), *([f.true]*k)))))
        checked(e, public(k), [c0, c1], {a: arr(c0, c1), p: source(c0), q: O})
        checked(d, arr(public(k), source(c2)), [c1, c2], {b: arr(c1, c2)})
        full = subst(call(d, e), merged)
        checked(full, source(I), [], {p: source(I), q: O})
        ensure(same(full, p), 'failed before masking')

        z = convert(X, c1, b, w)
        # q[B] stands for an opaque replacement. Substitution for q remains free.
        inputs = slots([at(q, B)] + [f.true]*(k-1))
        term = subst(residual(X, z, *inputs), merged)
        checked(term, domain(X, I), [X], {w: domain(X, I), q: O})
        ensure(same(term, w) == (k == 3), 'shared and separate references')
        # Masking the whole computation would also erase its required head.
        broken = subst(at(inputs[0], X, at(p, X, term), at(q, X)), merged)
        checked(broken, X, [X], {w: domain(X, I), p: source(I), q: O})
        ensure(not same(broken, at(p, X, w)), 'jump interpreted as bottom')
    print('Separate side typings and merged identity. Only the separated residual survives.')


def parts(nodes, faces):
    groups = [{i} for i in nodes]
    for face in faces:
        touched = [g for g in groups if g & face]
        if touched:
            groups = [g for g in groups if g not in touched] + [set.union(*touched)]
    return groups


def extension():
    # Three old choices. Two unentered domains, which may have no free
    # variable at all. Split the three later transfers arbitrarily between
    # them and allow arbitrary internal links and permissible old links.
    count = separated = 0
    old = set(range(3))
    new = (3, 4, 5)
    subsets = [{j for j in old if bits >> j & 1} for bits in range(8)]
    for early, g, h in product([set(), {0, 1}, old], subsets, subsets):
        gates = (g, h)
        prefix = [early, *gates]
        before = parts(old, prefix)
        for route in product(range(2), repeat=3):
            assign = dict(zip(new, route))
            for attach in product(range(3), repeat=3):
                extra = []
                for v, slot in zip(new, attach):
                    above = gates[assign[v]]
                    if slot == 1 and above:
                        extra.append({v, min(above)})
                    if slot == 2:
                        extra.append({v} | {w for w in new if assign[w] == assign[v]})
                after = parts(range(6), prefix + extra)
                for c in before:
                    region = {v for v in new if gates[assign[v]] & c}
                    for a in after:
                        ensure(not a & c or a & old == c, 'merged old components')
                        ensure(not a & region or a & set(new) <= region, 'lost signed mass')
                        if a & c:
                            ensure(a - old <= region, 'outside attachment')
                    # This stronger claim is false. A positive total may
                    # come entirely from a new, detached component.
                    if (sum(1 if j != 4 else -1 for j in region) > 0 and
                            all(not (a & c and a & region) for a in after)):
                        separated += 1
                    count += 1
    ensure(separated, 'no detached witness')
    print('Component tests and cases needing detached components:', count, separated)


def word():
    # Sample chains, allowing only consecutive repetition of target groups.
    # The actual last node of each block must be compared strictly.
    good = bad = 0
    for n in range(1, 6):
        for flags in product([False, True], repeat=n-1):
            for source in product([1, 2], repeat=n):
                for weights in product([1, 2, 3], repeat=1+sum(not k for k in flags)):
                    j = 0
                    if weights[0] < source[0]:
                        continue
                    strict = True
                    for i, repeat in enumerate(flags, 1):
                        j += int(not repeat)
                        if weights[j] < source[i]:
                            break
                        if repeat and weights[j] == source[i]:
                            strict = False
                    else:
                        result = source[::-1] <= weights[::-1]
                        if strict:
                            ensure(result, 'strict repeated group')
                            good += 1
                        else:
                            bad += int(not result)
    ensure(bad, 'control did not need strictness')
    print('Legal words and failures without strictness:', good, bad)


def profile(t):
    # For each free name, the maximum height it can reach by one edge.
    # Compute this and the best reversed word without enumerating chains.
    local, children = set(), []
    while t[0] != 'T':
        if t[0] == 'all':
            local.add(t[1])
        else:
            d = t[1]
            children.append((f.free(d), *profile(d)))
        t = t[2]
    groups = parts(local, [names & local for names, _, _ in children])
    links = {}
    for _, incoming, _ in children:
        for k, h in incoming.items():
            links[k] = max(h, links.get(k, 0))
    ext = {k: h for k, h in links.items() if k not in local}
    word = max((w for _, _, w in children), default=())
    for group in groups:
        height = 1 + max(links.get(k, 0) for k in group)
        word = max(word, (height,))
        for names, _, w in children:
            if names & group:
                # Each prefix drops some outer groups, a legal subchain.
                # A smaller non-prefix still loses at the first difference.
                for stop in range(len(w) + 1):
                    word = max(word, w[:stop] + (height,))
                for k in names - local:
                    ext[k] = max(height, ext.get(k, 0))
    return ext, word


def small(n, env=()):
    if n == 1:
        for x in env:
            yield ('T', x)
        return
    # Sizes strictly decrease, so no two binders in scope have equal names.
    for body in small(n-1, (*env, n)):
        yield ('all', n, body)
    for j in range(1, n-1):
        for d in small(j, env):
            for v in small(n-1-j, env):
                yield arr(d, v)


def types():
    def z(t):
        return all_t(lambda a: arr(arr(t, a), a))

    def reader(t):
        return all_t(lambda a: arr(a, t))

    # The best inner chain (2,1) loses to its prefix (2) after appending 2.
    def fork(x):
        return all_t(lambda y: arr(arr(x, y), y))

    outer = all_t(lambda x: arr(fork(x), x))
    for depth in range(1, 7):
        inner = z(outer)
        outer = all_t(lambda g: arr(fork(g), arr(inner, g), g))
        ensure(profile(inner) == ({}, (2,)*depth + (1,)), 'inner chain')
        ensure(profile(outer) == ({}, (2,)*(depth+1)), 'skip inner ancestor')

    total = 0
    for n in range(2, 11):
        for t in small(n):
            before = profile(t)[1]
            ensure(profile(z(t)) == ({}, before+(1,)), 'continuation')
            ensure(profile(reader(t)) == ({}, before), 'reader control')
            total += 1
    ensure(total == 10180, 'type generator')
    # C028 with F=Z. A single iterator must dominate every finite layer.
    for seed in (I, z(I), all_t(lambda x: arr(all_t(lambda y: arr(arr(x, y), y)), x))):
        it = all_t(lambda x: arr(arr(seed, x), arr(z(x), x), x))
        limit = profile(it)[1]
        layer = seed
        for _ in range(17):
            ensure(profile(layer)[1] <= limit, 'finite layer')
            layer = z(layer)
    print('Continuation and reader checks on closed types:', total, 'C028 controls:', 51)


if __name__ == '__main__':
    mask()
    extension()
    word()
    types()
