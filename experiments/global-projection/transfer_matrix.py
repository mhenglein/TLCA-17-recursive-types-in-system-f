"""Visit counts, nesting and a false numerical witness. Python 3.11+."""
from collections import Counter

from composition import repeated
from cps import Z
from dependence import choices, distinct, small
from spines import O, all_t, arr, at, call, compare, ensure, f, gen, identity, lam, readers
from successive import iterator


def heights(t):
    depth = []
    for _, parents, _ in choices(t):
        depth.append(1 + max((depth[i] for i in parents), default=0))

    def nested(s):
        local, children = set(), []
        while s[0] != "T":
            op, a, s = s
            if op == "all":
                local.add(a)
            else:
                children.append(a)
        # On any descending branch there can be only one relevant
        # local group at a time, the one owning the next domain.
        return max([int(s[1] in local)] + [
            nested(u) + bool(local & f.free(u)) for u in children])

    return max(depth, default=0), nested(distinct(t))


def types():
    total = weak = height1 = 0
    for n in range(2, 11):
        for t in small(n):
            h, q = heights(t)
            ensure(1 <= h <= q and heights(Z(t)) == (h, q+1), (h, q, t))
            total += 1
            height1 += h == 1
            weak += h == 1 and q >= 2
    print("closed, height one, height one with nesting", total, height1, weak)


def countertest():
    u = all_t(lambda a: arr(arr(O, a), arr(Z(a), a), a))
    z, zz = Z(O), Z(Z(O))
    ensure(heights(zz) == (1, 3) and heights(u) == (2, 2), "C028")
    # Encode two layers and resolve two calls with the same algebra.
    from cps import lift
    from specialization import pure
    p = ("v", "p")
    def encode(a, leaf, step):
        m = lam(z, lambda y: call(step, lift(O, a, leaf, y)))
        return call(step, lift(z, a, m, p))

    code = gen(lambda a: lam(arr(O, a), lambda l:
        lam(arr(Z(a), a), lambda k: encode(a, l, k))))
    base = lam(O, lambda x: pure(z, pure(O, x)))
    unit = lam(z, lambda y: at(y, O, identity(O)))
    down = lam(zz, lambda y: lift(z, O, unit, y))
    step = lam(Z(zz), lambda x: lift(zz, z, down, x))
    compare("height two absorbs three", at(code, zz, base, step), p, zz, {"p": zz})


def count(word, keys, signs):
    out = Counter()
    for a in word:
        out[keys[a]] += signs[a]
    return out


def apply(row, matrix):
    out = Counter()
    for a, n in row.items():
        for b, m in matrix[a].items():
            out[b] += n*m
    return out


def artificial():
    # A word substitution without any suggested implementing terms.
    k = all_t(lambda y: arr(all_t(lambda w: arr(arr(arr(w, w), y), y)), y))
    s = all_t(lambda a: arr(all_t(lambda x: arr(arr(arr(x, x), a), k, a)), a))
    labels = iter("rdabcyzuvw")
    depth, terminal, sign, bind = {}, {}, {}, {}

    def visit(t, i):
        a = next(labels)
        depth[a] = i
        children = []
        while t[0] != "T":
            op, b, t = t
            if op == "all":
                bind[b] = a
            else:
                children.append(b)
        x = terminal[a] = bind[t[1]]
        sign[a] = (-1)**(i-depth[x])
        for u in children:
            visit(u, i+1)

    visit(s, 0)
    ensure(heights(s) == (2, 3), "artificial heights")
    sigma = dict(zip("rdabcyzuvw", ("y", "z", "u", "v", "w", "abcdy", "z", "u", "v", "w")))
    slots = dict(zip("rdyz", "yzyz"))
    m = {x: Counter(y) for x, y in slots.items()}
    q = {a: Counter("rd" if a == "y" else "") for a in sigma}
    unit = dict.fromkeys(sigma, 1)
    for a, word in sigma.items():
        ensure(all((depth[b]-depth[a]-i) % 2 == 0 for i, b in enumerate(word)), "sides")
        p = slots[terminal[a]]
        ensure(count(word, terminal, sign) == Counter({p: sign[a]}), "NJ")
        ensure(count(word, terminal, unit) == Counter(p) + q[a] + q[a], "NB")
    ensure(all((depth[x]-depth[y]) % 2 == 0 for x, y in slots.items()), "slot signs")

    for initial in ("rdy", "z"):
        word = initial
        projected = count(initial, terminal, unit)
        lifted = Counter()
        for n in range(65):
            # Compute (2) by propagating all pairs from earlier stages.
            actual = count(word, terminal, unit)
            ensure(actual == projected and actual >= lifted, ("powers", n))
            old = min(2, n) if initial == "rdy" else 0
            ensure(word.count("b") == word.count("c") == old, ("old slot", n))
            ensure(word.count("v") == word.count("w") == (max(0, 2*n-3) if initial == "rdy" else 0), "new slots")
            pairs = apply(Counter(word), q)
            projected = apply(projected, m) + pairs + pairs
            lifted = apply(lifted, m) + Counter({"d": 2*word.count("y")})
            word = "".join(sigma[a] for a in word)
    # The only proposed transfer of the exterior r is at y.  Its
    # own assigned domain does not contain the later y at the same depth.
    ensure(slots["r"] == slots["y"] == "y" and not f.free(k), "blocked column")
    print("abstract rows", len(sigma), "both parities through epoch 64")


if __name__ == "__main__":
    artificial()
    types()
    countertest()
    iterator(4)
    repeated()
    for joint in (True, False):
        body, _, t, _, _ = readers(joint)
        print("carrier and payload", heights(t), heights(body(t)))
    print("open checks", f.checks, "cached contractions", f.steps)
