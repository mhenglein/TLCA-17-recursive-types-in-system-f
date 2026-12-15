"""Tests for notes/global-relative.md. Python 3.11+, no packages."""
from cps import Z, lift
from dependence import F, choices, depth, exhaustive, small
from spines import H, O, P, all_t, alpha, arr, at, call, compare, const, ensure, f, gen, identity, lam


def relative(builder):
    # Bind X at its own spine. Reversing every descendant sign restores U's signs.
    graph = choices(all_t(lambda x: arr(builder(x), x)))
    live = {0: -1}
    sub = []
    for i, (sign, parents, arity) in enumerate(graph[1:], 1):
        if parents.intersection(live):
            live[i] = len(sub)
            sub.append((-sign, {live[j] for j in parents if j in live and j}, arity))
    return sub


def ranks(builder):
    graph = relative(builder)
    lengths = {}
    for i, (sign, parents, _) in enumerate(graph):
        for initial in (1, -1):
            options = [1] if sign == initial else [0]
            for j in parents:
                if lengths[j, initial]:
                    options.append(lengths[j, initial] + int(sign != graph[j][0]))
            lengths[i, initial] = max(options)
    pair = tuple(max([0] + [lengths[i, s] for i in range(len(graph))]) for s in (1, -1))
    a, b = pair
    ensure(exhaustive(graph, 1) == max(a, b + bool(b)), "relative Pi cost")
    ensure(exhaustive(graph, -1) == max(b, a + bool(a)), "relative Sigma cost")
    return pair


def tests():
    detached = F(6, O)
    examples = [
        (P, (0, 0)),
        (H, (2, 1)),
        (lambda x: arr(H(x), x), (1, 2)),
        (lambda x: arr(detached, H(x)), (2, 1)),
        (lambda x: arr(detached, x), (0, 0)),
        (lambda x: all_t(lambda y: arr(y, x)), (0, 0)),
        (lambda x: all_t(lambda y: arr(arr(y, x), y)), (1, 0)),
    ]
    for fun, result in examples:
        ensure(ranks(fun) == result, result)
    for n in range(2, 9):
        ensure(ranks(lambda x: F(n, x)) == (n, n - 1), "forwarding the row")
    print("attached, detached and signed examples", len(examples) + 7)
    x = ("T", "X")
    count = 0
    for size in range(1, 9):
        for t in small(size, (x,)):
            rp = ranks(lambda new: f.sub(t, x[1], new))
            ensure(all(r <= d for r, d in zip(rp, depth(t))), "absolute upper bound")
            if x[1] not in f.free(t):
                ensure(rp == (0, 0), "unrelated")
            count += 1
    print("relative prefix tests", count)


def replay():
    # The identity split Z(O) into itself. Its exposed call is p[Q] k.
    # Translate O to S, and use the dictionary branch and ordinary branch.
    b, p, f0 = (("v", s) for s in ("b", "p", "f"))
    y = ("T", "Y")

    def M(a):
        return arr(Z(a), a)

    def default(a):
        return lam(Z(a), lambda q: at(q, a, identity(a)))

    s = all_t(lambda a: arr(M(a), a))
    env = {"p": Z(s), "b": O, "f": arr(s, y)}
    target = at(p, y, f0)
    enc = gen(lambda a: lam(M(a), lambda d: lam(arr(s, a), lambda t:
        call(d, lift(s, a, t, p)))))
    compare("open answer with default", at(enc, y, default(y), f0), target, y, env, {"Y"})

    def layer(t):
        return all_t(lambda a: arr(arr(Z(t), a), arr(s, a), a))

    def left(t):
        return lam(Z(t), lambda q: gen(lambda a: lam(arr(Z(t), a), lambda h:
            const(arr(s, a), call(h, q)))))

    def right(t):
        return lam(s, lambda x: gen(lambda a: const(arr(Z(t), a),
            lam(arr(s, a), lambda g: call(g, x)))))

    def execute(depth_bound):
        t = O
        down = const(layer(t), b)
        evaluate = const(t, at(b, y))
        for _ in range(depth_bound):
            bigger = layer(t)
            next_down = lam(layer(bigger), lambda q: at(q, bigger,
                lam(Z(bigger), lambda w: call(left(t), lift(bigger, t, down, w))),
                right(t)))
            next_eval = lam(bigger, lambda q: at(q, y, lam(Z(t), lambda w:
                call(default(y), lift(t, y, evaluate, w))), f0))
            t, down, evaluate = bigger, next_down, next_eval
        stored = at(enc, t, lam(Z(t), lambda q: call(down, call(left(t), q))),
                    lam(s, lambda x: call(down, call(right(t), x))))
        ensure("Y" not in f.free(stored) and "f" not in f.free(stored), "private answer")
        return call(evaluate, stored)

    term = execute(1)
    ensure(alpha(f.infer(term, {"Y"}, env)) == alpha(y), "short typing")
    ensure(alpha(f.nf(term)) != alpha(f.nf(target)), "one branch not enough")
    f.passed("one branch", "distinct open forms")
    compare("two branches with free p", execute(2), target, y, env, {"Y"})


if __name__ == "__main__":
    tests()
    replay()
    print("checks", f.checks, "cached contractions", f.steps)
