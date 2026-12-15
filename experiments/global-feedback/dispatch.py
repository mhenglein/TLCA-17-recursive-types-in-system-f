"""Test answer changes and the menu construction in global-dispatch.md (#117)."""
from itertools import product
from probe import all_t, alpha, arr, at, call, ensure, f, gen, identity, lam
from compatibility import handler, restrict


def finite():
    # Use all functions on two values, even nonmonotone ones.
    # h_B(f,g) = g(f(0)). The last two args can be ignored.
    values = range(2)
    domains = ({0}, {0, 1})
    maps = list(product(values, repeat=2))

    def sends(m, dom, cod):
        return all(m[x] in cod for x in dom)

    def comp(m, n):
        return tuple(m[n[x]] for x in values)

    def test(allowed, only_typed):
        totals = possible = solutions = 0
        for u, m, n in product(domains, maps, maps):
            totals += 1
            if not all(sends(m, a, u) and sends(n, u, a) for a in allowed):
                continue
            possible += 1
            forced = {}
            for i, r in product(maps, repeat=2):
                if only_typed and not any(sends(i, b, a) and sends(r, a, b)
                                          for a, b in product(allowed, domains)):
                    continue
                key = (comp(m, i), comp(r, n))
                forced.setdefault(key, set()).add(r[i[0]])
            # Independently compute *all* possible return values at each
            # argument pair, intersecting the tests at the result type.
            for p, q in product(maps, repeat=2):
                legal = set(values)
                for b in domains:
                    if sends(p, b, u) and sends(q, u, b):
                        legal &= b
                outputs = forced.get((p, q), set())
                if len(outputs) > 1 or not outputs <= legal:
                    break
            else:
                solutions += 1
        return totals, possible, solutions

    normal = test(domains, False)
    controls = [test([a], False) for a in domains] + [test(domains, True)]
    ensure(normal[1] and not normal[2], 'unexpected universal dispatch')
    ensure(controls[0][2] and controls[1][2], 'single answer should allow dispatch')
    ensure(not controls[2][2], 'typed-only dispatch')
    print('PASS total / typed / admitting dispatch:', normal, 'controls:', controls)


def changing_menu():
    # Four signed subsets of a two-point set. Group by membership of 0.
    # Special codes below never overlap the row encodings.
    def candidate(mask):
        return {'bottom', 'marker', 'other'} | {(x, (mask >> x) & 1) for x in range(2)}

    predicates = range(4)
    choices = [candidate(mask) for mask in predicates]
    selectors = [set(enumerate(s)) for s in product(range(2), repeat=4)]
    double = [q | {(i, 0), (i, 1)} for q in selectors for i in range(4)]
    cases = broken = 0
    for subfamily in range(16):
        present = [q for p, q in enumerate(choices) if subfamily & (1 << p)]
        # Test H. The marker must belong to X and the identity must send
        # X into B. At total B even the forbidden record passes. At tiny
        # B the call producing the gate cannot supply the marker.
        tiny = {'bottom'}
        total = set.union(*choices) | {'forbidden'}
        source = present + [tiny, total]
        tests = choices + [tiny, total]
        legal_bad = [any('marker' in x and x <= b for x in source) for b in tests]
        k_passes = [{'marker', 'other'} <= b and
                    (not legal_bad[n] or 'forbidden' in b) for n, b in enumerate(tests)]
        gate = ['marker' not in b or 'forbidden' in b or legal_bad[n]
                for n, b in enumerate(tests)]
        ensure(gate == [not ok for ok in k_passes[:4]] + [True, True], 'two H tests')
        ensure(not legal_bad[4] and all(tiny <= b for b in tests), 'gate and marker controls')
        u_passes = [all(gate[p] for p in range(6) if p >= 4 or p % 2 == i) for i in range(2)]
        l_passes = [not bit for bit in u_passes]
        ensure(k_passes[:4] == [b not in present for b in choices], 'signed comparison')
        ensure(any(l_passes) == (subfamily != 15), 'omission control')
        # Two rows per group. Allow the true bits to change arbitrarily.
        for bits in product(range(2), repeat=4):
            good = {(n, b) for n in range(4) for b in range(2)
                    if b == bits[n] or l_passes[n // 2]}
            single = [q for q in selectors if q <= good]
            both = [q for q in double if q <= good]
            ensure(len(single) == 4 ** sum(l_passes), 'single choice count')
            ensure(bool(both) == (subfamily != 15), 'one forced pair')
            for q in single + both:
                for n in range(4):
                    if not l_passes[n // 2]:
                        ensure((n, 1 - bits[n]) not in q, 'lost a required bit')
            wrong = {(n, bits[n]) for n in range(4) if l_passes[n // 2]}
            broken += (not any(q <= wrong for q in selectors)
                       or any(q <= wrong for q in double) != bool(both))
            cases += 1
    ensure(broken, 'undetected conjunction')
    print('PASS', cases, 'profiles,', broken, 'failures with conjunction')


def rectangles():
    # All Boolean relations on a 3 by 3 table of old and new choices.
    # A conjunction of separate tests must be a rectangle.
    axis = range(3)
    cells = list(product(axis, repeat=2))
    separate = lost = 0
    for mask in range(512):
        allowed = {c for i, c in enumerate(cells) if mask >> i & 1}
        left = {x for x, _ in allowed}
        right = {y for _, y in allowed}
        rectangular = allowed == set(product(left, right))
        separate += rectangular
        if len(left) == 3 and not any(all((x, y) in allowed for x in axis) for y in axis):
            ensure(not rectangular, 'lost common positive choice')
            lost += 1
    ensure(separate and lost, 'rectangle controls')
    print('PASS 512 relations,', separate, 'rectangles,', lost, 'without a common column')


def shape(t, sign=0):
    # Collect the signs at occurrences and the free variables in each
    # immediate domain. Locally nameless binders get unique path names.
    signs, places, arguments = {}, {}, []

    def visit(u, level, path, names):
        if u[0] == 'T':
            key = names[u[1]]
            signs[key].add(level % 2)
            return {key}
        if u[0] == 'all':
            signs[path] = set()
            places[path] = level
            return visit(u[2], level, path + 'q', {**names, u[1]: path}) - {path}
        arg = visit(u[1], level + 1, path + 'l', names)
        arguments.append((level, arg))
        return arg | visit(u[2], level, path + 'r', names)

    visit(t, 0, '', {})
    return any(level % 2 == sign
               and any(places[x] == level and len(signs[x]) == 2 for x in ids)
               and any(places[x] % 2 != sign and len(signs[x]) == 2 for x in ids)
               for level, ids in arguments)


def shape_examples():
    # Two genuinely mixed binders in nested spines, no common domain.
    unlinked = arr(all_t(lambda b: arr(arr(b, b), all_t(lambda x: arr(x, x)), b)), O)
    # Inside (x->b)->x both occurrences of x have the same sign.
    polarity = arr(all_t(lambda b: arr(all_t(lambda x: arr(arr(x, b), x)), b)), O)
    # X -> B uses both, but one variable is fixed by an extremum.
    fixed_x = arr(all_t(lambda b: arr(arr(b, b),
                  all_t(lambda x: arr(arr(x, b), x)), b)), O)
    fixed_b = arr(all_t(lambda b: arr(all_t(lambda x: arr(arr(x, b), x, x)), b)), O)
    both = arr(all_t(lambda b: arr(arr(b, b),
               all_t(lambda x: arr(arr(x, b), x, x)), b)), O)
    ensure(not any(map(shape, (unlinked, polarity, fixed_x, fixed_b))), 'spurious joint use')
    ensure(shape(both), 'two mixed variables in one argument')
    # The control from C108 satisfies the earlier separate binder tests.
    v = all_t(lambda b: arr(arr(b, O), arr(O, b), arr(arr(b, b), b), O, O))
    old = all_t(lambda a: arr(arr(a, a), arr(v, v), a))
    ensure(not shape(old, 1), 'incorrectly linked the C108 control')
    ensure(shape(L) and not shape(U) and shape(U, 1), 'order of the pair')
    ensure(shape(W) and shape(W, 1), 'rejected the control')
    print('PASS mixed signs, disjoint scopes, C108 example and both orders')


def package(d):
    return all_t(lambda y: arr(all_t(lambda x: arr(arr(x, d), y)), y))


O = f.O
U = all_t(lambda b: arr(all_t(lambda x: arr(arr(x, O), arr(x, b),
    all_t(lambda z: arr(z, x)), b)), b))
L = arr(U, O)
M = all_t(lambda y: arr(arr(U, y), arr(L, y), y, y))
F = package(package(L))
D = arr(O, F)


def second(a):
    return all_t(lambda x: arr(M, arr(x, D), a))


W = all_t(lambda a: arr(arr(D, a), second(a), a))


def step(y):
    return all_t(lambda x: arr(M, arr(x, W), arr(x, y), y))


def over(x, p, u):
    return lam(x, lambda v: call(u, call(p, v)))


def branch_check():
    e = lam(D, lambda d: gen(lambda a: lam(arr(D, a), lambda first:
        f.const(second(a), call(first, d)))))
    empty = lam(O, lambda o: at(o, F))
    discard = gen(lambda x: f.const(M, f.const(arr(x, D), empty)))
    read = lam(W, lambda w: at(w, D, identity(D), discard))

    def encode(x, m, j):
        return gen(lambda a: f.const(arr(D, a), lam(second(a), lambda k:
            at(k, x, m, over(x, j, read)))))

    m0 = gen(lambda y: f.const(arr(U, y), f.const(arr(L, y), identity(y))))

    def recurse(y, g):
        base = f.const(D, at(g, O, m0, lam(O, lambda o: at(o, W)), lam(O, lambda o: at(o, y))))
        k = gen(lambda x: lam(M, lambda m: lam(arr(x, D), lambda p:
            at(g, x, m, over(x, p, e), over(x, p, base)))))
        return lam(W, lambda t: at(t, y, base, k))

    def close(body, d):
        return gen(lambda x: lam(M, lambda m: lam(arr(x, d), lambda p:
            gen(lambda y: lam(step(y), lambda g: body(x, m, p, y, g))))))

    def program(x, m, j, y, g):
        return call(recurse(y, g), encode(x, m, j))

    def required(x, m, j, y, g):
        return at(g, x, m, j, over(x, j, recurse(y, g)))

    def pack(body):
        return lambda x, m, p, y, g: body(x, m, over(x, p, e), y, g)

    def law(d):
        return all_t(lambda x: arr(M, arr(x, d), all_t(lambda y: arr(step(y), y))))

    f.check('leaf retraction', lam(D, lambda d: call(read, call(e, d))), identity(D), arr(D, D))
    f.check('open branch on leaf maps', close(pack(program), D), close(pack(required), D), law(D))
    f.check('unrestricted branch', close(program, W), close(required, W), law(W), False)
    print('PASS', f.steps, 'total contractions')


def family(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), handler(b)))


T = all_t(lambda a: arr(family(a), a))


def pull(a, h, b, i, r):
    return gen(lambda d: lam(arr(d, b), lambda u: lam(arr(b, d), lambda w:
        at(h, d, lam(d, lambda x: call(i, call(u, x))),
           lam(a, lambda x: call(w, call(r, x)))))))


def store(a, h, t):
    return gen(lambda b: lam(arr(b, a), lambda i: lam(arr(a, b), lambda r:
        at(t, b, pull(a, h, b, i, r)))))


def encode(x, j):
    return gen(lambda a: lam(family(a), lambda h:
        at(at(h, a, identity(a), identity(a)), x,
           lam(x, lambda z: store(a, h, call(j, z))))))


def terms():
    c = gen(lambda x: lam(arr(x, T), lambda j: encode(x, j)))
    ensure(not f.free(c) and alpha(f.infer(c, set(), {})) ==
           alpha(all_t(lambda x: arr(arr(x, T), T))), 'encoder type')

    def close(body):
        return gen(lambda a: lam(family(a), lambda h: body(a, h)))

    f.check('pull identity', close(lambda a, h: pull(a, h, a, identity(a), identity(a))),
            close(lambda a, h: h), all_t(lambda a: arr(family(a), family(a))))
    f.check('read at source', close(lambda a, h: lam(T, lambda v:
        at(store(a, h, v), a, identity(a), identity(a)))),
        close(lambda a, h: lam(T, lambda v: at(v, a, h))),
        all_t(lambda a: arr(family(a), T, a)))

    # Erasing the later changes by specializing at the root can reconstruct
    # the root result but does not reconstruct a free family.
    def rebase(a, h):
        root = at(h, a, identity(a), identity(a))
        return gen(lambda b: lam(arr(b, a), lambda i: lam(arr(a, b), lambda r:
            restrict(a, b, i, r, root))))

    f.check('arbitrary family', close(rebase), close(lambda a, h: h),
            all_t(lambda a: arr(family(a), family(a))), False)
    f.check('only at root', close(lambda a, h:
        at(rebase(a, h), a, identity(a), identity(a))), close(lambda a, h:
        at(h, a, identity(a), identity(a))), all_t(lambda a: arr(family(a), handler(a))))
    print('PASS', f.steps, 'contractions')


if __name__ == '__main__':
    finite()
    terms()
    rectangles()
    shape_examples()
    changing_menu()
    branch_check()
