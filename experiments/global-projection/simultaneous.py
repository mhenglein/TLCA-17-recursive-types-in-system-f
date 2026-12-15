"""A growing sequence of active type choices at one fixed public slot."""
from composition import Visits
from cps import Z, changed, lift
from deep import rule
from specialization import I, b, pure, unit
from spines import (O, all_t, alpha, arr, at, call, compare, const, ensure, f,
                    gen, lam, readers)


def callback(a, r):
    return all_t(lambda q: arr(arr(a, q), arr(q, a), r))


M = all_t(lambda a: all_t(lambda r: arr(callback(a, r), r)))


def handler(r):
    return all_t(lambda x: arr(M, arr(x, Z(x)), x, r))


N = all_t(lambda r: arr(handler(r), r))
W = Z(N)
p, h = (("v", name) for name in ("p", "h"))


def pack(x, m, a, y):
    return gen(lambda r: lam(handler(r), lambda k: at(k, x, m, a, y)))


def service(drop=False):
    return gen(lambda a: gen(lambda r: lam(callback(a, r), lambda k:
        at(k, arr(I, a), lam(a, lambda x: const(I, at(b, a) if drop else x)),
           lam(arr(I, a), lambda v: call(v, unit))))))


def observe(x, m, a, v):
    def body(put, get):
        step = lam(x, lambda w: call(a, call(get, call(put, w))))
        return lift(x, N, lam(x, lambda y: pack(x, m, step, y)), call(step, v))
    return at(at(m, x), W, gen(lambda q: lam(arr(x, q), lambda u:
        lam(arr(q, x), lambda l: body(u, l)))))


d = lam(N, lambda u: at(u, W, gen(lambda x: lam(M, lambda m:
    lam(arr(x, Z(x)), lambda a: lam(x, lambda v: observe(x, m, a, v)))))))


def send(v, drop=False):
    return pack(W, service(drop), lam(W, lambda y: lift(N, W, d, y)), v)


def enc(n, ts, u, drop=False):
    if n == 0:
        return u
    a = ts[n-1]
    return send(lift(a, N, lam(a, lambda y: enc(n-1, ts, y)), u), drop)


def dec(n, ts, u):
    if n == 0:
        return u
    return lift(N, ts[n-1], lam(N, lambda y: dec(n-1, ts, y)), call(d, u))


def rebuilt(n, ts, u, k):
    if n == 0:
        for _ in range(k):
            u = send(call(d, u))
        return u
    a = ts[n-1]
    return lift(a, a, lam(a, lambda v: rebuilt(n-1, ts, v, k)), u)


def test(n):
    ts = [N]
    for _ in range(n):
        ts.append(Z(ts[-1]))
    term = enc(n, ts, p)
    body = dec(n, ts, h)
    env = {"p": ts[-1]}
    if n <= 4:
        actual = f.sub(body, "h", term)
        compare("rebuild " + str(n), actual, rebuilt(n, ts, p, n), ts[-1], env)
        changed("open failure " + str(n), actual, p, ts[-1], env, set())
        bad = f.sub(body, "h", enc(n, ts, p, True))
        changed("drop state " + str(n), bad, actual, ts[-1], env | {"b": O}, set())
    ensure(alpha(f.infer(body, set(), {"h": N})) == alpha(ts[-1]), "observer")
    ensure(alpha(f.infer(term, set(), env)) == alpha(N), "supplier")
    v = Visits()
    v.expose(v.start(body, N, term), ts[-1], p, stop=2*n)
    events = [(i, t, w) for i, (a, t, w) in enumerate(v.assignments)
              if a == (0, 0, 0)]
    ensure([t for _, t, _ in events] == list(range(0, 2*n, 2)), v.assignments)
    for i, t, w in events:
        ensure(alpha(w) == alpha(arr(I, W)), w)
        ds = [(c, b) for c, j, b, _ in v.moves if j == i]
        want = [(k, b) for k in range(t, 2*n, 2) for b in (2, 1)]
        ensure(ds == want, (i, t, ds, want))
    print("layers", n, "type choices", len(events), "steps", v.steps)


# A delayed first choice. Test just the assignments observed at both
# distances, so the check does not rely on any mismatch at Boolean slots.
def delayed(n):
    boolean = f.Bool
    root = lambda r: all_t(lambda x: arr(boolean, M, arr(x, Z(x)), x, r))
    v = all_t(lambda r: arr(root(r), r))
    w = Z(v)
    m0 = gen(lambda a: gen(lambda r: lam(callback(a, r), lambda k:
        at(k, a, f.identity(a), f.identity(a)))))

    def packet(x, flag, m, a, y):
        return gen(lambda r: lam(root(r), lambda k: at(k, x, flag, m, a, y)))

    def view(x, flag, m, a, y):
        def take(step):
            return lift(x, v, lam(x, lambda u: packet(x, f.true, m, step, u)),
                        call(step, y))
        branch = gen(lambda q: lam(arr(x, q), lambda u: lam(arr(q, x), lambda l:
            take(lam(x, lambda t: call(a, call(l, call(u, t))))))))
        return at(flag, w, at(at(m, x), w, branch), take(a))

    obs = lam(v, lambda y: at(y, w, gen(lambda x: lam(boolean, lambda c:
        lam(M, lambda m: lam(arr(x, Z(x)), lambda a: lam(x, lambda s:
            view(x, c, m, a, s))))))))
    ts = [v]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def inject(i, arg):
        if not i:
            return arg
        t = ts[i-1]
        code = lift(t, v, lam(t, lambda x: inject(i-1, x)), arg)
        return packet(w, f.false, m0, lam(w, lambda a: lift(v, w, obs, a)), code)

    def pull(i, arg):
        if not i:
            return arg
        return lift(v, ts[i-1], lam(v, lambda x: pull(i-1, x)), call(obs, arg))

    tx, req = inject(n, p), pull(n, h)
    ensure(alpha(f.infer(tx, set(), {"p": ts[-1]})) == alpha(v), "delayed input")
    ensure(alpha(f.infer(req, set(), {"h": v})) == alpha(ts[-1]), "delayed output")
    vis = Visits()
    vis.expose(vis.start(req, v, tx), ts[-1], p, stop=2*n)
    mixed = {}
    for j, (a, birth, actual) in enumerate(vis.assignments):
        ds = [(clock, depth) for clock, i, depth, _ in vis.moves if j == i and depth]
        if len({depth % 2 for _, depth in ds}) < 2:
            continue
        kind = {(0,): "X", (0, 1): "A", (0, 1, 0): "Q"}[a]
        ensure(actual == w and birth % 2 == 0, "ordinary assignment")
        mixed[j] = kind + str(birth//2)

    for i in range(n):
        events = [mixed[j] + ("-" if depth % 2 else "+")
                  for clock, j, depth, _ in vis.moves if j in mixed and clock == 2*i]
        expected = ["X0+"]
        for k in range(1, i+1):
            expected.extend([f"A{k}+", f"Q{k}+", f"Q{k}-", f"A{k}-"])
        expected.append("X0-")
        ensure(events == expected, (events, expected))
        if i < 3:
            print("delayed", 2*i, events)
    print("delayed choices", len(mixed), "steps", vis.steps)


def nested(n):
    # Change the hidden state type on each repackaging.
    m0 = gen(lambda a: gen(lambda r: lam(callback(a, r), lambda k:
        at(k, a, f.identity(a), f.identity(a)))))

    def view(x, m, a, v):
        def again(y):
            def move(q, put, get):
                step = lam(q, lambda t: lift(x, q, put, call(a, call(get, t))))
                return pure(N, pack(q, m, step, call(put, y)))
            cb = gen(lambda q: lam(arr(x, q), lambda u:
                lam(arr(q, x), lambda l: move(q, u, l))))
            return at(at(at(m, x), W, cb), N, f.identity(N))
        return lift(x, N, lam(x, again), call(a, v))

    read = lam(N, lambda y: at(y, W, gen(lambda x: lam(M, lambda m:
        lam(arr(x, Z(x)), lambda a: lam(x, lambda s: view(x, m, a, s)))))))
    ts = [N]
    for _ in range(n):
        ts.append(Z(ts[-1]))

    def named_w(name):
        return ("all", name, f.sub(W[2], W[1], ("T", name)))

    def inject(i, arg):
        if not i:
            return arg
        t = ts[i-1]
        code = lift(t, N, lam(t, lambda x: inject(i-1, x)), arg)
        # Alpha variants distinguish the literal state choice at each layer.
        return pack(named_w(-(n-i+1)), m0, lam(W, lambda a: lift(N, W, read, a)), code)

    def send0(arg):
        return pack(W, m0, lam(W, lambda a: lift(N, W, read, a)), arg)

    def pull(i, arg):
        if not i:
            return arg
        return lift(N, ts[i-1], lam(N, lambda x: pull(i-1, x)), call(read, arg))

    tx, req = inject(n, p), pull(n, h)
    ensure(alpha(f.infer(tx, set(), {"p": ts[-1]})) == alpha(N), "nested input")
    ensure(alpha(f.infer(req, set(), {"h": N})) == alpha(ts[-1]), "nested output")
    if n < 5:
        actual = f.sub(req, "h", tx)
        expect = mapped(n, n, ts, p, lambda t: send0(call(read, t)))
        compare("nested rebuild " + str(n), actual, expect, ts[-1], {"p": ts[-1]})
        changed("nested leaf " + str(n), actual, p, ts[-1], {"p": ts[-1]}, set())
    vis = Visits()
    vis.expose(vis.start(req, N, tx), ts[-1], p, stop=2*n)
    labels = {}
    for j, (a, birth, w) in enumerate(vis.assignments):
        title = {(): "B", (0,): "X", (0, 0, 0): "Q", (0, 1): "L"}.get(a)
        if a == (0, 0):
            title = "R" if labels.get(j-1, "")[:1] == "A" else "A"
        ensure(title and birth % 2 == 0 and
               (w[0] == "T" if title == "L" else alpha(w) == alpha(W)), (a, birth, j))
        if title in "XAQ":
            ensure(w == named_w(-1), ("lost origin", title, birth, j))
        labels[j] = title + str(birth//2)
    ensure(len(labels) == len(set(labels.values())), "distinct births")
    ensure(len({w for j, (_, _, w) in enumerate(vis.assignments)
                if labels[j][0] == "L"}) == n, "fresh result names")
    words = [[labels[j]+("-" if d % 2 else "+")
              for t, j, d, _ in vis.moves if t == clock] for clock in range(2*n)]
    def image(letter):
        kind, t, sign = letter[0], int(letter[1:-1]), letter[-1]
        return {"B": "R", "X": "Q"}.get(kind, kind) + str(t+1) + sign

    for i in range(n):
        outer = "R" + str(i) if i else "B0"
        states = ["X0"] + [a+str(t) for t in range(1, i+1) for a in "AQ"]
        head = "L" + str(i)
        expect = [outer+"+", outer+"-", head+"+"]
        expect.extend(s+"+" for s in states)
        expect.extend(s+"-" for s in reversed(states))
        ensure(words[2*i] == expect and words[2*i+1] == [head+"-"], i)
    for old, new in zip(words, words[2:]):
        rest = iter(new)
        ensure(all(image(letter) in rest for letter in old), (old, new))
    print("nested", n, "steps", vis.steps)


def mapped(n, k, ts, u, action):
    if not n:
        for _ in range(k):
            u = action(u)
        return u
    a = ts[n-1]
    return lift(a, a, lam(a, lambda x: mapped(n-1, k, ts, x, action)), u)


if __name__ == "__main__":
    ensure(not rule(N) and not rule(arr(N, O)), "sign boundaries")
    for n in (1, 2, 3, 4, 7, 12, 20):
        test(n)
    delayed(12)
    for n in (1, 2, 3, 4, 9, 16):
        nested(n)
    for joint in (True, False):
        readers(joint)
    print("checks", f.checks, "cached contractions", f.steps)
