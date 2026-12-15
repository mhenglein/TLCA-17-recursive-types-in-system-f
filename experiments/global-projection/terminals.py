"""Check forward and reverse detours on open terms, and walk partitions."""
from itertools import product
from affine import pairing
from attachments import move
from composition import Visits
from cps import layers, lift, Z
from pass_width import binds, inputs, inst
from spines import (all_t, alpha, arr, call, compare, ensure, f, gen,
                    identity, lam, readers)

z, h = ("v", "z"), ("v", "h")


def partition(walk):
    n = max(walk)
    path, pairs, stack = [], [], []
    for j, (a, b) in enumerate(zip(walk, walk[1:])):
        if b > a:
            stack.append(j)
        elif stack:
            pairs.append((stack.pop(), j))
        else:
            path.append(j)
    path += stack
    ensure([walk[j] for j in path]+[walk[-1]] ==
           (list(range(n+1)) if walk[0] == 0 else list(range(n, -1, -1))), walk)
    for j, k in pairs:
        ensure(walk[j] == walk[k+1] == min(walk[j:k+2]), (j, k))
        ensure(walk[j+1] == walk[k], (j, k))
        ensure(all(i < j or i > k for i in path), "no retained in pair")
    ensure(len(path)+2*len(pairs) == len(walk)-1, "coverage")
    return path, pairs


def walks():
    count = 0
    for n in (1, 3, 5):
        for length in range(n, 14, 2):
            for signs in product((1,-1), repeat=length):
                a = [0]
                for sign in signs:
                    a.append(a[-1]+sign)
                if min(a) < 0 or max(a) > n or a[-1] != n:
                    continue
                path, pairs = partition(a)
                back, rev = partition(a[::-1])
                ensure([length-1-j for j in path[::-1]] == back, "reverse")
                ensure(set((length-1-k, length-1-j) for j,k in pairs) == set(rev), "reverse pairs")
                count += 2
    print("walks", count)


def chain(fs, arg):
    for u in fs[::-1]:
        arg = call(u, arg)
    return arg


def check(forward, m, split):
    # R,S,T are the root, callback result (forward only), and delayed input.
    nb = 3 if forward else 2

    def outer(xs):
        return xs if split else xs*nb

    def inside(xs):
        if split:
            return xs[:nb], xs[nb:]
        return outer(xs), xs*m

    def source(xs):
        return arr(arr(xs[2], xs[1]) if forward else xs[1], xs[0])

    def domains(xs, extra):
        if forward:
            row = (xs[1],)+extra+(xs[2],)
        else:
            row = (xs[1],)+extra
        return [arr(q, p) for p, q in zip(row, row[1:])] + ([] if forward else [row[-1]])

    def send(xs, extra):
        return inputs(domains(xs, extra), lambda fs: call(inst(z, xs if split else xs[:1]),
            lam(xs[2], lambda x: chain(fs, x)) if forward else chain(fs[:-1], fs[-1])))

    def read(xs):
        args = (xs[-1],)*m if split else ()
        return lam(source(xs)[1], lambda y:
            call(inst(h, (xs if split else xs[:1])+args),
                 *((y,) if forward else ()), *(identity(xs[-1]) for _ in range(m)),
                 *(() if forward else (y,))))

    a, c = (nb, nb+m) if split else (1,1)
    u = binds(all_t, a, lambda xs: source(outer(xs)))
    v = binds(all_t, c, lambda xs: arr(*domains(*inside(xs)), xs[0]))
    e = binds(gen, c, lambda xs: send(*inside(xs)))
    d = binds(gen, a, lambda xs: read(outer(xs)))
    name = ("forward" if forward else "reverse")+str(m)+(" colored" if split else " original")
    ensure(alpha(f.infer(e, set(), {"z":u})) == alpha(v), "sender")
    ensure(alpha(f.infer(d, set(), {"h":v})) == alpha(u), "receiver")
    compare(name, f.sub(d, "h", e), z, u, {"z":u})
    vis = Visits()
    vis.expose(vis.start(d, v, e), u, z)
    last = [(j,k,q) for t,j,k,q in vis.moves if t == nb-1]
    walk = [int(not forward)]
    for _,k,_ in last:
        walk.append(walk[-1]+(-1)**k)
    path, pairs = partition(walk)
    ensure(len(pairs) == m and path == [2*m if forward else 0], name)
    if split:
        ensure(last[path[0]][0] == nb-1, "principal color")
        ensure(all(last[j][0] == last[k][0] == nb+i for i,(j,k) in enumerate(pairs)), "extras")
        if forward and m:
            before = [q for t,_,_,q in vis.moves if t == 1]
            ensure(before == [(0,)] and last[0][2] == (0,0) and last[-1][2] == (m,0), "separation")
            ensure(last[0][0] != nb-1, "earlier gate carries only an extra")
    if m == 1:
        up = lam(u, lambda w: f.sub(e, "z", w))
        down = lam(v, lambda w: f.sub(d, "h", w))
        compare(name+" under Z", lift(v, u, down, lift(u, v, up, z)), z, Z(u), {"z": Z(u)})


if __name__ == "__main__":
    walks()
    for forward, m, split in product((True,False), (0,1,2,8), (False,True)):
        check(forward, m, split)
    move()
    pairing()
    readers(True)
    readers(False)
    layers()
    print("checks", f.checks, "cached contractions", f.steps)
