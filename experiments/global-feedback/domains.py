"""Check the two domain tests in notes/global-domains.md. No extra packages."""
from itertools import product

import evaluation as old
from evaluation import M, M0, O
from probe import all_t, arr, at, call, ensure, f, gen, lam


def rows():
    # h ranges over two proposed first legs, with two records for each.
    # A row gives h's outputs on *all four* records. Output 0 passes J.
    # P outputs 0 on D, N outputs 0 outside D. We allow even nonmonotone
    # tables here. The finite rows are an interface, not a graph model.
    records = range(4)
    values = range(3)
    choices = list(product((0, 1), (2, 3)))
    tables = list(product(values, repeat=4))
    cases = local = omitted = 0
    for bits in (1, 3, 5, 7):
        domain = {v for v in values if bits >> v & 1}
        second = [p for p in product(range(2), repeat=3) if all(p[v] == 0 for v in domain)]
        for h, k in product(tables, repeat=2):
            bad_h = int(h[0] in domain)
            bad_k = int(k[2] in domain)
            j = (bad_h, 1 - bad_h, bad_k, 1 - bad_k)
            passing = [q for q in choices if all(j[x] == 0 for x in q)]
            ensure(len(passing) == 1, 'unique witness')
            cases += 1
            for u in (h, k):
                eligible = [q for q in choices if all(u[x] in domain for x in q)]
                if not eligible:
                    continue
                for p in second:
                    composite = tuple(p[u[x]] for x in records)
                    ensure(composite != j, 'unexpected factor')
                    local += passing[0] in eligible and all(composite[x] == j[x] for x in passing[0])
            # Omitting k's index leaves only the first two inputs.
            if k[0] in domain or k[1] in domain:
                omitted += any((p[k[0]], p[k[1]]) == j[:2] for p in second)
    ensure(local and omitted, 'ineffective controls')
    print('PASS', cases, 'tables,', local, 'local equalities,', omitted, 'omitted-row escapes')


def reports():
    # A report gives a header and the characteristic function of a
    # predicate on two inputs. Try every possible truth assignment to
    # the eight reports. Project the accepted reports to their answers.
    reports = list(product(range(2), product(range(2), repeat=2)))
    cases = missing_header = one_sign = missing_row = 0
    for truth in product(range(2), repeat=len(reports)):
        for correct, (header, actual) in enumerate(reports):
            full, no_header, positive, partial = set(), set(), set(), set()
            for value, (claimed, rows) in zip(truth, reports):
                passes = [actual[i] if bit else 1 - actual[i] for i, bit in enumerate(rows)]
                if all(passes):
                    no_header.add(value)
                if claimed != header:
                    continue
                if all(passes):
                    full.add(value)
                if all(p for p, bit in zip(passes, rows) if bit):
                    positive.add(value)
                if passes[0]:
                    partial.add(value)
            ensure(full == {truth[correct]}, 'report changed truth')
            missing_header += no_header != full
            one_sign += positive != full
            missing_row += partial != full
            cases += 1
    ensure(min(missing_header, one_sign, missing_row) > 0, 'report controls')
    print('PASS', cases, 'reports, errors without header / negative test / last row:',
          missing_header, one_sign, missing_row)


def witnesses():
    # One truth value for each (answer bit, point, predicate witness).
    # Compare direct existential quantification with the set of answers
    # certified by whole tables. Check where the promise of total,
    # disjoint answers matters. Omitting the last witness loses coverage.
    bits, points, predicates = range(2), range(2), range(4)
    indices = list(product(bits, points, predicates))
    total = overlap = uncovered = missed = 0
    for truth in product(bits, repeat=len(indices)):
        table = dict(zip(indices, truth))
        accepted = {(a, x) for a, x, w in indices if table[a, x, w]}
        answers = [{a for a in bits if any(table[a, x, w] for w in predicates)}
                   for x in points]
        ensure(accepted == {(a, x) for x in points for a in answers[x]}, 'witness mismatch')
        overlap += any(len(a) == 2 for a in answers)
        uncovered += any(not a for a in answers)
        if all(len(a) == 1 for a in answers):
            total += 1
            missed += accepted != {(a, x) for a, x, w in indices if w < 3 and table[a, x, w]}
    ensure(total == (2 * 15) ** 2 and missed and overlap and uncovered, 'witness controls')
    print('PASS 65536 witness tables,', total, 'complementary pairs,', missed, 'truncation errors')


def fixed_point():
    # Try all four choices of each unary truth table. At a graph fixed
    # point x = u(x0), the first input goes into D iff the index bit is 1.
    maps = list(product(range(2), repeat=2))
    contradictions = []
    for left, right in product(maps, repeat=2):
        possible = []
        for x, other in maps:
            good = left[x], right[x]
            if not any(good):
                possible.append('outside the promise')
            elif (x or other) and x <= good[0] and other <= good[1]:
                possible.append('consistent')
        if not possible:
            contradictions.append((left, right))
    ensure(contradictions == [((1, 0), (0, 1))], 'fixed-point polarity')
    print('PASS 16 pairs of truth tables, one diagonal', contradictions[0])


def carrier(d):
    def algebra(a):
        return all_t(lambda x: arr(M, arr(x, d), arr(d, a), a))

    def handler(a):
        return all_t(lambda b: arr(arr(b, a), arr(a, b), b, algebra(a), a))

    return all_t(lambda a: arr(arr(handler(a), a), a))


def retype(t, d):
    # O is the old reader domain. Preserve the optional marker M.
    # Use only on the store, read and I terms, before introducing the seed.
    if t == M:
        return t
    if t == O:
        return d
    if not isinstance(t, tuple):
        return t
    return tuple(retype(x, d) for x in t)


def step(t, y):
    return all_t(lambda x: arr(M, arr(x, t), arr(x, y), y))


def recursor(d, wrong):
    t = carrier(d)
    read = retype(old.D, d)

    def loop(y, g):
        a = arr(t, y)
        start = f.const(t, at(g, O, M0, lam(O, lambda o: at(o, t)), lam(O, lambda o: at(o, y))))

        def branch(x, m, u, s, v):
            j = lam(x, lambda z: call(read, v, call(u, z)))
            k = lam(x, lambda z: call(s, call(u, z), v if wrong else call(j, z)))
            return at(g, x, m, j, k)

        k = gen(lambda x: lam(M, lambda m: lam(arr(x, d), lambda u:
            lam(arr(d, a), lambda s: lam(t, lambda v: branch(x, m, u, s, v))))))
        # Keep O in the seed. Change only the reader domain of the iterator.
        run = retype(gen(lambda b: lam(b, lambda v: lam(old.algebra(b),
            lambda h: old.run(b, v, h)))), d)
        return lam(t, lambda v: call(at(run, a, start, k), v, v))
    return gen(lambda y: lam(step(t, y), lambda g: loop(y, g)))


def syntax():
    def args(d, t, result):
        return all_t(lambda x: arr(M, arr(x, d), arr(d, t), result(t)))

    def bind(body):
        def at_d(d):
            t = carrier(d)
            return gen(lambda x: lam(M, lambda m: lam(arr(x, d), lambda u:
                lam(arr(d, t), lambda p: body(d, t, x, m, u, p)))))
        return gen(at_d)

    def store(d, x, m, u, p):
        return at(retype(old.E, d), x, m, u, p)

    f.check('open D reader', bind(lambda d, t, x, m, u, p:
        call(retype(old.D, d), store(d, x, m, u, p))),
        bind(lambda d, t, x, m, u, p: p),
        all_t(lambda d: args(d, carrier(d), lambda t: arr(d, t))))
    for wrong in (False, True):
        def actual(d, t, x, m, u, p):
            return gen(lambda y: lam(step(t, y), lambda g:
                at(recursor(d, wrong), y, g, store(d, x, m, u, p))))

        def required(d, t, x, m, u, p):
            j = lam(x, lambda z: call(p, call(u, z)))
            return gen(lambda y: lam(step(t, y), lambda g: at(g, x, m, j,
                lam(x, lambda z: at(recursor(d, wrong), y, g, call(j, z))))))

        f.check('parent reused' if wrong else 'open D recursion', bind(actual), bind(required),
                all_t(lambda d: args(d, carrier(d), lambda t: all_t(lambda y: arr(step(t, y), y)))),
                not wrong)
    print('PASS', f.steps, 'contractions')


if __name__ == "__main__":
    fixed_point()
    rows()
    reports()
    witnesses()
    syntax()
