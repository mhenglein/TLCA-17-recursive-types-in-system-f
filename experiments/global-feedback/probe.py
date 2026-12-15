"""Adversarial open-term tests for #117. Run with python3 -B from the repo."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'positive_encoding'))
import check as f
from check import all_t, alpha, arr, at, call, ensure, gen, identity, lam, nf


def P(x):
    return all_t(lambda z: arr(z, x))


def K(a):
    return all_t(lambda x: arr(arr(x, a), P(x), a))


def L(a):
    return arr(P(a), arr(K(a), a), a)


def Q(a):
    return all_t(lambda b: arr(arr(b, a), arr(a, b), L(b), a))


N = all_t(lambda a: arr(arr(Q(a), a), a))


def transport(a, b, up, down, q):
    return gen(lambda z: lam(arr(z, a), lambda u: lam(arr(a, z), lambda v:
        lam(L(z), lambda l: call(up, at(q, z, lam(z, lambda x: call(down, call(u, x))),
            lam(b, lambda x: call(v, call(up, x))), l))))))


def package(p, a, h, b, up, down, l):
    read = gen(lambda z: lam(z, lambda x: at(at(p, z, x), b,
        lam(Q(b), lambda q: call(down, call(h, transport(a, b, up, down, q)))))))
    run = lam(K(b), lambda k: at(k, N, lam(N, lambda t: call(down, at(t, a, h))), p))
    return call(up, call(l, read, run))


# Joint.make, Joint.decode, Joint.runI in notes/finite-specialisation.md.
C = lam(P(N), lambda p: gen(lambda a: lam(arr(Q(a), a), lambda h:
    call(h, gen(lambda b: lam(arr(b, a), lambda up: lam(arr(a, b), lambda down:
        lam(L(b), lambda l: package(p, a, h, b, up, down, l)))))))))


def read_field(t, z, x, r, k):
    w = arr(arr(r, r, r), r)

    def pair(u, v):
        return lam(arr(r, r, r), lambda d: call(d, u, v))

    dup = lam(r, lambda y: pair(y, y))
    fst = lam(w, lambda y: call(y, lam(r, lambda u: lam(r, lambda _: u))))
    snd = lam(w, lambda y: call(y, lam(r, lambda _: identity(r))))
    choose = lam(P(r), lambda q: lam(arr(K(r), r), lambda _: at(q, z, x)))
    handler = lam(Q(w), lambda q: pair(call(fst, at(q, r, dup, snd, choose)),
                                        call(k, transport(r, w, fst, dup, q))))
    return call(fst, at(t, w, handler))


D = lam(N, lambda t: gen(lambda z: lam(z, lambda x: gen(lambda r:
    lam(arr(Q(r), r), lambda k: read_field(t, z, x, r, k))))))
I = gen(lambda a: lam(K(a), lambda k: lam(N, lambda t: at(t, a,
    lam(Q(a), lambda q: at(q, a, identity(a), identity(a), lam(P(a), lambda _:
        lam(arr(K(a), a), lambda i: call(i, k)))))))))


def S(y):
    return all_t(lambda x: arr(arr(x, N), arr(x, y), P(x), y))


# A neutral gate at a variable, the polymorphic identity at every C p.
Id = all_t(lambda a: arr(a, a))
gate = at(I, Id, gen(lambda x: lam(arr(x, Id), lambda _: lam(P(x), lambda _:
    gen(identity)))))


def relay(y, g, t):
    # Keep g at a genuinely bound type even after both eta contractions.
    d = call(gate, t)
    adapter = gen(lambda u: lam(arr(u, N), lambda j: at(g, u, at(d, arr(u, N), j))))
    return at(d, S(y), adapter)


def feedback(y, g):
    # A single occurrence of g under the ordinary iterator.
    ans = arr(N, y)
    k = gen(lambda x: lam(arr(x, ans), lambda h: lam(P(x), lambda q:
        lam(N, lambda t: at(relay(y, g, t), N, identity(N), call(h, at(q, P(x), q)), call(D, t))))))
    return at(I, ans, k)


F = gen(lambda y: lam(S(y), lambda g: feedback(y, g)))
R = gen(lambda y: lam(S(y), lambda g: lam(N, lambda t: call(at(F, y, g), t, t))))
advance = lam(N, lambda z: call(C, gen(lambda b: lam(b, lambda _: z))))


def compare(name, left, right, ty, equal=True):
    for term in (left, right):
        for u in (term, nf(term)):
            ensure(alpha(f.infer(u, types, ctx)) == alpha(ty), name + ' typing')
    ensure((alpha(nf(left)) == alpha(nf(right))) == equal, name + ' conversion')
    f.passed(name, 'equal' if equal else 'distinct')


Y = ('T', 'Y')
types = {'Y'}
s, p, k, z, x = [('v', i) for i in ('s', 'p', 'k', 'z', 'x')]
ctx = {'s': S(Y), 'p': P(N), 'k': K(Y), 'z': N, 'x': N}


def uses(term, var):
    if term == var:
        return 1
    return sum(uses(a, var) for a in term[1:] if isinstance(a, tuple))


def bound_use(term, var, bound=()):
    if term[0] == 'at' and term[1] == var:
        return term[2][0] == 'T' and term[2][1] in bound
    if term[0] == 'gen':
        return bound_use(term[2], var, (term[1],) + bound)
    return any(bound_use(a, var, bound) for a in term[1:] if isinstance(a, tuple))


# Translate a type application to an application with an extra witness.
# A variable forwards its witness. A compound uses its site's label.
def unchanged(x):
    return x


def lift(a, field=unchanged):
    if a[0] == 'T':
        return a
    if a[0] == 'arr':
        return arr(lift(a[1], field), lift(a[2], field))
    ensure(a[0] == 'all', 'bad type')
    return ('all', a[1], arr(field(('T', a[1])), lift(a[2], field)))


def mark(t, label, env, field=unchanged):
    def visit(u, scope=env):
        return mark(u, label, scope, field)

    op = t[0]
    if op == 'v':
        return t
    if op == 'lam':
        return ('lam', t[1], lift(t[2], field), visit(t[3]))
    if op == 'app':
        return call(visit(t[1]), visit(t[2]))
    if op == 'gen':
        a = t[1]
        return ('gen', a, lam(field(('T', a)), lambda v: visit(t[2], env | {a: v})))
    ensure(op == 'at', 'bad term')
    a = t[2]
    ty = lift(a, field)
    witness = env[a[1]] if a[0] == 'T' else at(label(a), ty)
    return at(visit(t[1]), ty, witness)


def origins(t, it, r, tail):
    # Mark after normalization. In these two programs the result type Y
    # and open variables stay fixed, including the separate witness for Y.
    hmark, cmark, d = [('v', name) for name in ('fromH', 'fromC', 'd')]
    env = {'Y': d}
    local = {a: lift(b) for a, b in ctx.items()}
    local.update(fromH=f.O, fromC=f.O, d=Y)
    carrier = lift(N)
    value = mark(nf(t), lambda _: cmark, env)

    def expect(a, b, label):
        for u in (a, b):
            for v in (u, nf(u)):
                ensure(alpha(f.infer(v, types, local)) == alpha(Y), label + ' type')
        ensure(alpha(nf(a)) == alpha(nf(b)), label + ' result')
        f.passed(label)

    m = mark(nf(it), lambda _: hmark, env)
    expect(call(m, value), at(k, carrier, at(cmark, carrier), m, p),
           'iterator gets its instance from C and returns itself')
    tagged = mark(nf(r), lambda _: hmark, env)
    out = nf(call(tagged, value))
    residual = mark(nf(tail), lambda _: hmark, env)
    expect(out, at(s, carrier, at(hmark, carrier), identity(carrier), residual, p),
           'relay gets its instance from the observer')

    # Substitute in the translated context. The new variable v has no
    # source counterpart. The resulting call uses the observer's label.
    l = ('v', 'l')
    local['l'] = arr(Y, Y)
    step = gen(lambda u: lam(u, lambda v: lam(arr(u, carrier), lambda _:
        lam(arr(u, Y), lambda b: lam(lift(P(u)), lambda _: call(l, call(b, v)))))))
    ensure(alpha(f.infer(step, types, local)) == alpha(local['s']), 'translated step')
    expect(f.sub(call(tagged, value), 's', step),
           call(l, call(f.sub(residual, 's', step), at(hmark, carrier))),
           'arbitrary translated step receives the original label')

    # Adversarial reductions. The mark depends on the original operand only.
    # An incoming [N] has a different label from a body site [X -> X].
    o, join, sink = [('v', name) for name in ('oracle', 'join', 'sink')]
    local.update(oracle=lift(all_t(lambda _: Y)), join=arr(Y, Y, Y), sink=arr(carrier, Y))

    def source(a):
        return cmark if alpha(a) == alpha(N) else hmark

    exposed = at(o, carrier, at(cmark, carrier))
    expect(mark(at(gen(lambda u: at(o, u)), N), source, env), exposed,
           'variable forwards the incoming label')
    a = arr(carrier, carrier)
    pattern = mark(at(gen(lambda u: at(o, arr(u, u))), N), source, env)
    expect(pattern, at(o, a, at(hmark, a)), 'compound keeps the body label')
    ensure(alpha(nf(pattern)) != alpha(at(o, a, at(cmark, a))), 'marks collapsed')
    duplicate = call(lam(Y, lambda u: call(join, u, u)), at(o, N))
    expect(mark(duplicate, source, env), call(join, exposed, exposed),
           'two outputs share one original label')
    erase = call(lam(Id, lambda i: call(sink, at(i, N, x))), gen(identity))
    expect(mark(erase, source, env), call(sink, x), 'a labelled use can disappear')
    eta = mark(gen(lambda u: at(o, u)), source, env)
    ensure(alpha(f.infer(eta, types, local)) == alpha(local['oracle']), 'eta typing')
    ensure(nf(eta) == o, 'type eta')
    f.passed('type eta removes the extra witness by term eta')


def test():
    for name, term, ty in [('C', C, arr(P(N), N)), ('D', D, arr(N, P(N))),
                           ('I', I, all_t(lambda a: arr(K(a), N, a))),
                           ('F', F, all_t(lambda a: arr(S(a), N, N, a))),
                           ('R', R, all_t(lambda a: arr(S(a), N, a))),
                           ('advance', advance, arr(N, N))]:
        ensure(alpha(f.infer(term, set(), {})) == alpha(ty), name)
    t = call(C, p)
    compare('open recovery', call(D, t), p, P(N))
    it = at(I, Y, k)
    compare('same iterator', call(it, t), at(k, N, it, p), Y)
    compare('gate at constructor', call(gate, t), gen(identity), Id)
    compare('relay after exposure', relay(Y, s, t), s, S(Y))
    compare('relay on a variable', relay(Y, s, x), s, S(Y), False)
    run, r = at(F, Y, s), at(R, Y, s)
    node = lambda h: at(s, N, identity(N), h, p)
    compare('independent fuel', call(run, call(advance, z), t), node(call(run, z)), Y)
    compare('unchanged fuel', call(run, call(advance, z), t),
            node(call(run, call(advance, z))), Y, False)
    tail = call(run, at(p, P(N), p))
    compare('same step source', call(r, t), node(tail), Y)
    child = at(p, P(N), p)
    compare('selected child', call(tail, child), call(r, child), Y)
    compare('fresh input', call(tail, x), call(r, x), Y, False)
    compare('full equation', call(r, t), node(r), Y, False)
    ensure([uses(nf(u), s) for u in (r, call(r, t), tail)] == [1, 2, 1], 'step origins')
    ensure(all(bound_use(nf(u), s) for u in (r, tail)), 'bound step instance')
    f.passed('bound type argument at both source and returned site')
    f.passed('step counts in program, result, returned call = 1, 2, 1')
    origins(t, it, r, tail)


if __name__ == '__main__':
    try:
        test()
    except (TimeoutError, RecursionError):
        status, summary = 'UNKNOWN', 'Normalizer limit reached'
    except ValueError as error:
        status, summary = 'FAIL', str(error)
    else:
        status, summary = 'PASS', 'Controls matched. No unrestricted exclusion inferred.'
    print(json.dumps(dict(status=status, summary=summary, checks=f.checks, contractions=f.steps)))
    sys.exit(int(status == 'FAIL'))
