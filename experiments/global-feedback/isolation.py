"""Adversarial controls for notes/global-isolation.md. Python 3.12, no packages."""
from itertools import permutations, product

from one_map import handler, pair, pair_type
from probe import P, all_t, alpha, arr, at, call, ensure, f, gen, identity, lam, nf


def powerset(items):
    return [frozenset(x for x, flag in zip(items, row) if flag)
            for row in product((0, 1), repeat=len(items))]


def reports():
    # Three bits. Each report slot offers none, zero, one or both.
    # Reaching the end models unbounded stages, with the remaining bits zero.
    values = range(8)
    hits = set()
    conflicts = missed = 0
    for report in product(range(4), repeat=3):
        for x, y in product(values, repeat=2):
            excess = any(bit & 1 and ((x | y) >> i & 1) for i, bit in enumerate(report))
            ready = all(bit and (bit & 1 or (x & y) >> i & 1) for i, bit in enumerate(report))
            rejected = ready and not excess and 3 not in report
            expected = all(bit == 1 << (x >> i & 1) == 1 << (y >> i & 1)
                           for i, bit in enumerate(report))
            ensure(rejected == expected, 'incorrect report')
            if rejected:
                hits.add((x, y))
            conflicts += bool(ready and not excess and 3 in report)
            missed += bool(ready and excess and 3 not in report and x != y)
    ensure(hits == {(x, x) for x in values} and conflicts and missed, 'diagonal')
    print('PASS 4096 reports,', conflicts, 'conflicting and', missed, 'unequal controls')


def logic():
    values = (0, 1, 2, 3)
    sets = [s | {0} for s in powerset(values[1:])]
    # A tagged atom consumes a non-bottom graph. Restricting the only
    # free label to one choice or dropping the tag loses predicates.
    def images(menu, tagged):
        return {tuple((x + tagged) in s for x in range(3)) for s in menu}

    ensure(len(images(sets, 1)) == 8 and len(images(sets, 0)) == 4
           and len(images(sets[:1], 1)) == 1, 'predicate range')
    count = 0
    for a, b, x, y in product(sets, sets, values, values):
        result = all((u, v) != (x, y) for u in a for v in b)
        ensure(result == (not (x in a and y in b)), 'NAND')
        count += 1
    print('PASS', count, 'NAND checks and 8 tagged predicates')


def tables():
    # All matrices in parallel. Bit i of a column is truth at that input
    # for matrix i. A candidate may also contain an irrelevant third value.
    choices = [s | {0} for s in powerset((1, 2))]
    for k in (2, 3, 4):
        n = 1 << k
        full = (1 << (1 << n)) - 1
        cols = []
        for j in range(n):
            stride = 1 << j
            tile = (1 << stride) - 1
            cols.append(full // ((1 << (2 * stride)) - 1) * (tile << stride))

        def test(depth, position, guard):
            if depth == k:
                # The final predicate carries a proposed truth bit.
                # A malformed certificate is harmless under either polarity.
                bit = cols[position]
                verified = 0
                for truth in (False, True):
                    valid = bit if truth else full ^ bit
                    if truth == (k % 2 == 0):
                        verified |= valid if guard else full
                return verified
            out = full
            for candidate in choices:
                v = test(depth + 1, 2 * position + (1 in candidate), guard)
                out &= full ^ v
            return out

        row = cols
        for i in reversed(range(k)):
            row = [x | y if i % 2 else x & y
                   for x, y in zip(row[::2], row[1::2])]
        ensure(test(0, 0, True) == row[0], 'matrix')
        wrong = (test(0, 0, False) ^ row[0]).bit_count()
        ensure(wrong > 0, 'unverified certificate')
        print('PASS', full.bit_length(), 'matrices at depth', k, 'and', wrong, 'control errors')


def policies():
    # One full label, two variable menus with all subsets of {⊥,a,b}.
    choices = [s | {0} for s in powerset((1, 2))]
    menus = powerset(choices)
    worlds = [(frozenset(choices), x, y) for x, y in product(menus, repeat=2)]
    misses = [0, 0, 0]
    for actual in worlds:
        matches = []
        for guess in worlds:
            left = right = True
            for b, q in product(range(3), choices):
                # Compare the whole untagged candidate at the correct label.
                found = any(s == q for s in actual[b])
                left &= not found or q in guess[b]
                right &= found or q not in guess[b]
            if left and right:
                matches.append(guess)
            if actual != guess:
                misses[0] += left
                misses[1] += right
                misses[2] += set().union(*actual) == set().union(*guess)
        ensure(matches == [actual], 'wrong menu family')
        # Two equivalent guesses store menus or their complements.
        # The guard must supply exactly the actual result for every bit.
        for b, q in product((1, 2), choices):
            ok = all((q in guess[b]) != inv for menu in matches
                     for inv, guess in ((False, menu), (True, [set(choices) - s for s in menu])))
            ensure(ok == (q in actual[b]), 'policy parameter')
    ensure(all(misses), 'comparison controls')
    print('PASS', len(worlds)**2, 'policy pairs, false matches with one direction or no label', *misses)


def records():
    # Check the exact witness implication for finite reader replies.
    values = (0, 1, 2, 3)
    candidates = [s | {0} for s in powerset(values[1:])]
    trials = lost_inside = lost_family = lost_tag = 0
    replies = powerset(values)
    for j, q, parents, family in product(candidates, candidates,
                                         permutations(values[1:]), powerset(range(3))):
        answer = {('check', True), ('bottom',)}
        answer.update(('parent', 'T', v) for v in range(3) if v not in family)
        call_at = {z: ('parent', 'T', v) for v, z in enumerate(parents)}
        first = all(('check', x in j) in answer for x in q)
        second = all(call_at.get(x, ('bottom',)) in answer for x in q)
        for v, payload in product(range(3), replies):
            rejected = call_at[parents[v]] not in answer
            witness = rejected and first and second and payload <= q
            needed = (v in family and q <= j
                      and all(parents[i] not in q for i in family) and payload <= q)
            ensure(witness == needed, 'record mismatch')
            lost_inside += bool(rejected and second and payload <= q and not needed)
            lost_family += bool(rejected and first and parents[v] not in q and payload <= q and not needed)
            # With the tag erased an unrelated menu {q} can supply a
            # witness even when the intended menu {j} cannot.
            lost_tag += bool(witness and all(z in j for z in parents))
            trials += 1
    ensure(lost_inside and lost_family and lost_tag, 'record controls')
    print('PASS', trials, 'record checks, errors dropping first map, family or tag',
          lost_inside, lost_family, lost_tag)


def programs(body):
    # D is arbitrary. Only the iterator is closed. Keep phi and psi free.
    d, y = ('T', 'D'), ('T', 'Y')
    phi, psi, p, g = [('v', v) for v in ('phi', 'psi', 'p', 'g')]

    def step(a):
        return all_t(lambda x: arr(arr(x, a, a), arr(x, a), body(x), a))

    def simple(a):
        return all_t(lambda x: arr(arr(x, a), body(x), a))

    t = all_t(lambda a: arr(arr(d, a, a), step(a), a))
    c = lam(body(t), lambda b: gen(lambda a: lam(arr(d, a, a), lambda h:
        lam(step(a), lambda l: at(l, t, lam(t, lambda x: call(h, call(phi, x))),
                                  lam(t, lambda x: at(x, a, h, l)), b)))))
    it = gen(lambda a: lam(simple(a), lambda k: lam(t, lambda x:
        at(x, a, f.const(d, identity(a)), gen(lambda z: f.const(arr(z, a, a), at(k, z)))))))

    def rec(a, k, wrong):
        u, v = arr(t, t), arr(t, a)
        ans = pair_type(u, v)

        def fst(x):
            return at(x, u, lam(u, lambda j: f.const(v, j)))

        def snd(x):
            return at(x, v, f.const(u, identity(v)))

        h = lam(d, lambda e: lam(ans, lambda b:
            pair(u, v, f.const(t, call(psi, e)), snd(b))))

        def run(z, b, r, w, x):
            j = lam(z, lambda i: call(fst(call(b, i, call(r, i))), x))
            s = lam(z, lambda i: call(snd(call(r, i)), x if wrong else call(j, i)))
            return at(k, z, j, s, w)

        l = gen(lambda z: lam(arr(z, ans, ans), lambda b: lam(arr(z, ans), lambda r:
            lam(body(z), lambda w: pair(u, v, identity(t), lam(t, lambda x: run(z, b, r, w, x)))))))
        return lam(t, lambda x: call(snd(at(x, ans, h, l)), x))

    def recursive(wrong):
        return gen(lambda a: lam(handler(t, a, body), lambda k: rec(a, k, wrong)))

    def typed(e, ty, ctx):
        for value in (e, nf(e)):
            ensure(alpha(f.infer(value, {'D', 'Y'}, ctx)) == alpha(ty), 'typing')

    ctx = {'phi': arr(t, d), 'psi': arr(d, t), 'p': body(t)}
    typed(c, arr(body(t), t), {'phi': ctx['phi']})
    typed(it, all_t(lambda a: arr(simple(a), t, a)), {})
    i = at(it, y, g)
    for e in (call(i, call(c, p)), at(g, t, i, p)):
        typed(e, y, ctx | {'g': simple(y)})
    ensure(alpha(nf(call(i, call(c, p)))) == alpha(nf(at(g, t, i, p))), 'iterator')

    def contract(e):
        if e[:2] == ('app', psi) and e[2][:2] == ('app', phi):
            return contract(e[2][2])
        return tuple(contract(x) if isinstance(x, tuple) else x for x in e)

    ctx['g'] = handler(t, y, body)
    for wrong in (False, True):
        r = recursive(wrong)
        typed(r, all_t(lambda a: arr(handler(t, a, body), t, a)), {'psi': ctx['psi']})
        s = at(r, y, g)
        lhs, rhs = call(s, call(c, p)), at(g, t, identity(t), s, p)
        reduced = contract(nf(lhs))
        for e in (lhs, reduced, rhs):
            typed(e, y, ctx)
        ensure(alpha(nf(lhs)) != alpha(nf(rhs)), 'unconditional recursion')
        ensure((alpha(nf(reduced)) == alpha(nf(rhs))) != wrong, 'conditional recursion')


if __name__ == '__main__':
    reports()
    logic()
    tables()
    policies()
    records()
    for body in (P, lambda x: all_t(lambda y: arr(all_t(lambda z: arr(arr(z, x), y)), y)),
                 lambda x: all_t(lambda y: arr(handler(x, y, P), y)), lambda x: x):
        programs(body)
    print('PASS 4 open iterator laws, 4 conditional recursors, 4 wrong defaults rejected')
