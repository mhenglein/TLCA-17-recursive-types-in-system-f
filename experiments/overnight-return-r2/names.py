"""Use ordinary System F names to read the two counts in (46)-(47)."""
from dataclasses import dataclass

import activations as a
import obstruction as o
from activations import (G, H, I, all_t, arr, at, atom, call, check, compose, const,
                         ensure, free, gen, identity, lam, mapped, nf, pack, sf, two)
from method import nodes
from parents import result
from paths import same, ty

# The keys below are positions, including distinct copies of a shared AST.


@dataclass(frozen=True)
class Binder:
    p: tuple
    q: tuple

    def shell(self, x):
        return all_t(lambda r: arr(arr(x, self.p, r), self.q, r))


@dataclass(frozen=True)
class Leaf:
    binder: Binder
    positive: bool
    label: tuple

    def apply(self, x, term):
        b = self.binder
        if self.positive:
            read = lam(x, lambda t: const(b.p, t))
            return at(term, x, read, self.label)
        return gen(lambda r: lam(arr(x, b.p, r), lambda h:
            const(b.q, call(h, term, self.label))))


def register(t, src, dst, a0=(), b0=(), env=None, sign=True):
    """Identify original positions in t and in the copy inside its padding."""
    if env is None:
        env = {}
    if t[0] == "all":
        b = Binder(atom(), atom())
        src[a0] = dst[b0] = b
        register(t[2], src, dst, a0 + (2,), b0 + (2,),
                 {**env, t[1]: (b, sign)}, sign)
    elif t[0] == "arr":
        for side in (1, 2):
            register(t[side], src, dst, a0 + (side,), b0 + (side,), env,
                     sign if side == 2 else not sign)
    else:
        b, origin = env[t[1]]
        positive = (origin == sign)
        src[a0] = dst[b0 + (2,)] = Leaf(b, positive, free(b.q if positive else b.p))


def mark(t, term, labels, addr=(), env=None, sign=True):
    """Selective action on a complete written type. Unmarked words are empty."""
    if env is None:
        env = {}
    if not labels:
        return term
    # Identity on a subtree with no changes. Unchanged bound variables can
    # also be skipped since a nonempty binder labels every one of its leaves.
    if not any(pos[:len(addr)] == addr for pos in labels):
        return term
    if t[0] == "all":
        b = labels.get(addr)

        def body(x):
            y = b.shell(x) if b else x
            return mark(t[2], at(term, y), labels, addr + (2,),
                        {**env, t[1]: (x, y, b, sign)}, sign)
        return gen(body)
    if t[0] == "arr":
        domain = t[1]
        for key, (x, y, _, origin) in env.items():
            domain = sf.sub(domain, key, x if origin == sign else y)
        return lam(domain, lambda u:
            mark(t[2], call(term, mark(t[1], u, labels, addr + (1,), env, not sign)),
                 labels, addr + (2,), env, sign))
    x, _, b, origin = env[t[1]]
    ell = labels[addr]
    ensure(b == ell.binder and ell.positive == (origin == sign), "binding and sign")
    return ell.apply(x, term)


def observe_distinct(term, labels):
    out = sf.free(nf(term))
    bs = [v for v in labels.values() if isinstance(v, Binder)]
    ls = [v for v in labels.values() if isinstance(v, Leaf)]
    ensure(len(set(bs)) == len(bs), "independent binder labels")
    ensure(len(set(ls)) == len(ls), "independent leaf labels")
    ensure(all(b.p[1] in out and b.q[1] in out for b in bs), "binder marks survive")
    ensure(all(ell.label[1] in out for ell in ls), "term marks survive")
    return len(bs), len(ls)


def cross():
    b = Binder(atom(), atom())
    x = atom()
    t, z = free(x), free(b.shell(x))
    down1, down2 = (Leaf(b, True, free(b.q)) for _ in range(2))
    up1, up2 = (Leaf(b, False, free(b.p)) for _ in range(2))
    for source in (up1, up2):
        for dest in (down1, down2):
            check("cross cancellation", x, dest.apply(x, source.apply(x, t)), t)
    check("reverse", b.shell(x), up1.apply(x, down1.apply(x, z)), z, False)
    check("two inputs", b.shell(x), up1.apply(x, t), up2.apply(x, t), False)
    check("two outputs", x, down1.apply(x, z), down2.apply(x, z), False)


def exercise(v):
    u = o.inner(I)
    b = atom()
    k = const(u, a.unit)
    z, op, back = (sf.sub(t, b[1], I) for t in o.wrapping(v, u, b, k))
    c0 = all_t(lambda r: arr(o.handler(I, r), G(z)))
    e0 = lam(G(v), lambda term: gen(lambda r:
        const(o.handler(I, r), mapped(v, z, op, term))))
    h0 = gen(lambda p: const(o.method(I, p), const(G(p), a.unit)))
    d0 = lam(c0, lambda term: mapped(z, v, back, at(term, I, h0)))
    o.p.closed(e0, arr(G(v), c0))
    o.p.closed(d0, arr(c0, G(v)))
    packet = free(G(v))
    check("packet boundary", G(v), call(d0, call(e0, packet)), packet)

    src, dst = {}, {}
    hidden = (2, 2, 2, 1)
    root = hidden + (2, 1, 2, 2, 1, 1)
    register(v, src, dst, b0=root)
    hidden_binder = Binder(atom(), atom())
    leaf = Leaf(hidden_binder, True, free(hidden_binder.q))
    dst[hidden] = hidden_binder
    dst[hidden + (2, 1, 1)] = leaf

    x = atom()
    j = free(arr(x, v))
    term = pack(v, x, j)
    x0 = hidden_binder.shell(x)
    j0 = lam(x0, lambda xi: mark(v, call(j, leaf.apply(x, xi)), src))
    tagged = pack(v, x0, j0)
    marked = mark(c0, call(e0, term), dst)
    check("one action at the full boundary", c0, marked, call(e0, tagged))
    check("read all names", G(v), call(d0, marked), tagged)
    # Independently mark the G(v) value, without either external result leaf.
    through = {key[2:]: symbol for key, symbol in dst.items() if key[:len(root)] != root}
    through.update({(2, 1, 2, 1, 2) + key: symbol for key, symbol in src.items()})
    check("composed action", G(v), mark(G(v), term, through), tagged)
    check("arbitrary value", G(v), call(d0, mark(c0, call(e0, packet), dst)),
          mark(G(v), packet, through))
    y = atom()
    s = free(H(v, y))
    bs, ls = observe_distinct(at(call(d0, marked), y, s), dst)
    ensure(2 * (ls + 2) - 1 + (bs + 1) == nodes(G(v)) == nodes(v) + 8, "sharp bound")
    print("PASS active binders", bs, "leaves", ls, "nodes", nodes(v), nodes(G(v)))

    # The second hypothesis in the size test genuinely allows a weaker law.
    retag = lam(G(v), lambda p: at(p, G(v), gen(lambda r:
        lam(arr(r, v), lambda f: pack(v, r, f)))))
    weak = compose(c0, retag, d0)
    check("identity on all fresh tags", G(v), call(weak, call(e0, term)), term)
    check("tag-only marked action", G(v), call(weak, marked), tagged)
    check("no identity at free packet", G(v), call(weak, call(e0, packet)), packet, False)


if __name__ == "__main__":
    cross()
    exercise(all_t(lambda r: arr(all_t(lambda _: arr(r, r)), r, r)))
    exercise(result(o.inner(I)))
    print(a.checked, "comparisons,", sf.steps, "cached contractions")
