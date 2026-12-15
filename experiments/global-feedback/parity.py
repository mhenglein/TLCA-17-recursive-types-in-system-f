"""Route A #117. Compare symbolic head evaluation with a fresh replay at each cut."""
from collections import Counter
from contextlib import redirect_stdout
from dataclasses import dataclass
from functools import cache
from io import StringIO

from frontier import I, O, all_t, arr, at, call, ensure, f, gen, lam, parts, profile, small
from probe import C, D, N, P

counts = Counter()


# Programs bind integers. Passes introduce strings. Binder names gain a bit.
# An old atom carries (name, None, region), a new one (name, bit, trace).
def bit(x):
    return x[1] if isinstance(x, tuple) else None


@cache
def code(t, scope=()):
    op, a, *v = t
    if op == 'T':
        if a in scope:
            return 'bound', scope.index(a)
        # The extra transfer history is evidence, not part of a fresh atom.
        return ('T', a[:2]) if bit(a) is not None else t
    if op == 'all':
        return op, bit(a), code(v[0], (a, *scope))
    return op, code(a, scope), code(v[0], scope)


def equal(a, b):
    ensure(code(a) == code(b), 'labeled type mismatch')


def legal(t, a):
    ensure(t[0] == 'all', 'type argument at arrow')
    if a[0] == 'T' and bit(a[1]) is not None:
        ensure(bit(t[1]) == bit(a[1]), 'wrong color for bare operand')


def sub(t, k, a):
    # Weak head substitutions only. All free names of a are fresh for binders.
    # A delayed gate was formed in the earlier, open context.
    op, x, *xs = t
    if op in ('T', 'v'):
        return a if x == k else t
    if op == 'gate':
        return t
    if op in ('all', 'gen', 'lam'):
        return t if x == k else (op, x, *(sub(v, k, a) for v in xs))
    return op, sub(x, k, a), sub(xs[0], k, a)


@dataclass
class Gate:
    written: tuple
    src: tuple
    dst: tuple
    slots: dict
    key: int
    left: int | None = None
    right: int | None = None


def infer(t, env):
    op, x, *args = t
    if op == 'v':
        return env[x]
    if op == 'gen':
        return 'all', x, infer(args[0], env)
    if op == 'lam':
        return arr(args[0], infer(args[1], env | {x: args[0]}))
    if op == 'gate':
        equal(infer(args[0], env), x.src)
        return x.dst
    a = infer(x, env)
    if op == 'at':
        legal(a, args[0])
        return sub(a[2], a[1], args[0])
    ensure(op == 'app' and a[0] == 'arr', 'term application')
    equal(a[1], infer(args[0], env))
    return a[2]


def transfer(choices, a):
    path = []
    while a[0] == 'T' and a[1] in choices:
        path.append(a[1])
        a = choices[a[1]]
    return a, path[::-1]


def demand(g, stack, choices, faces, painted, audit):
    # The whole public spine opens at once. Slots name only *written* choices.
    src, dst, d = g.src, g.dst, g.written
    audit.append(('open', (g.key, g.written, g.slots)))
    ensure(f.free(d) == g.slots.keys(), 'wrong written slots')
    if g.slots:
        ensure(set(g.slots.values()) in faces, 'missing gate at creation')
    slots = g.slots.copy()
    args = []
    while d[0] != 'T':
        op, u = stack.pop()
        ensure(src[0] == dst[0] == d[0], 'written prefix')
        if d[0] == 'all':
            ensure(op == 'at', 'missing type argument')
            legal(dst, u)
            audit.append(('send', u))
            i = 'p' + str(len(choices))
            slots[d[1]] = i
            if painted:
                choices[i] = g.left ^ g.right
                if u[0] == 'T' and bit(u[1]) is not None:
                    v = 'T', (u[1][0], g.left, u[1][2] + (i,))
                    counts['bare transfers'] += 1
                else:
                    v = u
                    counts['shared compounds' if u[0] != 'T' else 'old atoms'] += 1
            else:
                choices[i] = u
                v = 'T', i
            legal(src, v)
            args.append(('at', v))
            src, dst = sub(src[2], src[1], v), sub(dst[2], dst[1], u)
        else:
            ensure(op == 'app', 'missing term argument')
            fixed = {x: slots[x] for x in f.free(d[1])}
            faces.append(set(fixed.values()))
            child = Gate(d[1], dst[1], src[1], fixed, len(faces), g.right, g.left)
            args.append(('app', ('gate', child, u)))
            src, dst = src[2], dst[2]
        d = d[2]
    if len(args) >= 2 and all(k == 'at' for k, _ in args):
        ensure(len(g.slots) <= 1, 'multiple free names without an arrow')
        counts['quantifier only'] += 1
    if painted:
        if src != dst:
            ensure(src[0] == dst[0] == 'T' and src[1][0] == dst[1][0] and
                   bit(src[1]) == g.left and bit(dst[1]) == g.right and not stack,
                   'non-atomic terminal change or waiting elimination')
            counts['atom changes'] += bit(src[1]) != bit(dst[1])
        elif stack:
            counts['private tails'] += 1
    else:
        i = slots[d[1]]
        up = dst == ('T', i)
        equal(src if up else dst, choices[i])
        equal(dst if up else src, ('T', i))
        if up and stack and stack[-1] == ('down', i):
            stack.pop()
            counts['cancellations'] += 1
        else:
            stack.append(('up' if up else 'down', i))
    stack.extend(reversed(args))


def stack_type(t, stack, env, choices):
    ty = infer(t, env)
    # Track consecutive returns with a type and term application outside.
    down = 0
    for pos, (op, a) in enumerate(reversed(stack)):
        if op == 'at' and down and pos+1 < len(stack) and stack[-pos-2][0] == 'app':
            counts['waiting'] = max(counts['waiting'], down)
        down = down+1 if op == 'down' else 0
        if op == 'app':
            ensure(ty[0] == 'arr', 'pending application')
            equal(ty[1], infer(a, env))
            ty = ty[2]
        elif op == 'at':
            legal(ty, a)
            ty = sub(ty[2], ty[1], a)
        elif op == 'up':
            equal(ty, choices[a])
            ty = 'T', a
        elif op == 'down':
            equal(ty, ('T', a))
            ty = choices[a]
    ensure(ty[0] == 'T', 'pass at a non-atom')


def head(t, stack, choices, faces, painted, env, audit):
    for _ in range(20000):
        stack_type(t, stack, env, choices)
        counts['typed steps'] += 1
        op, a, *v = t
        if op == 'v':
            while stack and stack[0][0] in ('up', 'down'):
                stack.pop(0)
            ensure(all(k in ('at', 'app') for k, _ in stack), 'unmatched private tail')
            return a, stack[::-1]
        if op in ('app', 'at'):
            stack.append((op, v[0]))
            t = a
        elif op == 'gate':
            demand(a, stack, choices, faces, painted, audit)
            t = v[0]
        else:
            kind, u = stack.pop()
            ensure((kind, op) in [('app', 'lam'), ('at', 'gen')], 'private beta')
            if op == 'gen':
                legal(('all', a), u)
            t = sub(v[-1], a, u)
    raise TimeoutError('UNKNOWN: pass exceeded 20000 steps')


def decorate(t, env, choices, marked, old, earlier):
    # One color per occurrence region. All old type names expand now.
    ctx = {}

    def go(t, q):
        op, a, *rest = t
        label = None if earlier else q
        if op == 'T':
            if a in choices:
                return go(choices[a], q ^ (a in marked))
            if isinstance(a, str):
                return 'T', (a, None, 0 if a in old else q)
            return 'T', (a, label)
        if op == 'v':
            if a in env:
                ctx[a, q] = go(env[a], q)
                return 'v', (a, q)
            return t
        if op == 'gate':
            flips = set(a.slots.values()) & marked
            ensure(not flips or set(a.slots.values()) - earlier <= marked, 'mixed gate')
            r = q ^ bool(flips)
            left, right = go(a.src, r), go(a.dst, q)
            gate = Gate(a.written, left, right, a.slots, a.key, r, q)
            return op, gate, go(rest[0], r)
        if op in ('gen', 'all'):
            return op, (a, label), go(rest[0], q)
        if op == 'lam':
            return op, a, go(rest[0], q), go(rest[1], q)
        return op, go(a, q), go(rest[0], q)

    return go(t, 0), ctx


def erase(t):
    if t[0] == 'gate':
        return erase(t[2])
    if t[0] == 'T':
        return ('T', t[1][0]) if len(t[1]) == 2 else t
    if t[0] == 'v':
        return t
    if t[0] in ('gen', 'lam', 'all'):
        name = t[1] if t[0] == 'lam' else t[1][0]
        return t[0], name, *(erase(u) for u in t[2:])
    return t[0], erase(t[1]), erase(t[2])


def exterior(t, choices, color=None):
    # Match the original input, including *every* quantified subdomain.
    # A public or private compound cannot supply one of its free positions.
    op, a, *v = t
    if op == 'T':
        if color is not None:
            return 'T', a[0]
        atom, _ = transfer(choices, t)
        ensure(atom[0] == 'T', 'compound in exterior')
        return atom
    if op == 'all':
        ensure(bit(a) == color, 'wrong exterior quantifier')
        return op, a if color is None else a[0], exterior(v[0], choices, color)
    return arr(exterior(a, choices, color), exterior(v[0], choices, color))


def domains(t, depth):
    index = 0
    while t[0] != 'T':
        if t[0] == 'all':
            t = sub(t[2], t[1], ('T', 'e%d.%d' % (depth, index)))
        else:
            yield t[1]
            t = t[2]
        index += 1


def skeleton(term, requests, next_id, born):
    # Independent closure evaluator. Leave annotations unread. Only a bare
    # bound variable can transmit a fresh name of this pass. Every old free
    # name and every compound maps to None. Keep the gate's birth address.
    t, env, pending, log = term, {}, requests[::-1], []
    fresh = {x[0] for k, x in requests if k == 'at'}
    for _ in range(20000):
        op, a, *v = t
        if op == 'v':
            if ('v', a) not in env:
                return a, [z for k, z in pending[::-1] if k == 'at'], log
            t, env = env['v', a]
        elif op in ('gen', 'lam'):
            k, u = pending.pop()
            ensure((op, k) in [('gen', 'at'), ('lam', 'app')], 'skeleton beta')
            if k == 'at' and u is not None:
                ensure(len(u) == 2 and u[0] in fresh, 'unprojected type in closure')
            t, env = v[-1], env | {('T' if op == 'gen' else 'v', a): u}
        elif op == 'app':
            pending.append(('app', (v[0], env)))
            t = a
        elif op == 'at':
            u = v[0]
            pending.append(('at', env.get(u) if u[0] == 'T' else None))
            t = a
        else:
            if op == 'gate':
                key, d, names = a.key, a.written, a.slots
                t, env = v[0], {}
            else:
                ensure(op == 'delayed', 'unknown instruction')
                key, d, names = a
                t, env = v[0]
            log.append(('open', (key, d, names)))
            slots = names.copy()
            args = []
            while d[0] != 'T':
                k, x = pending.pop()
                if d[0] == 'all':
                    ensure(k == 'at', 'skeleton type supply')
                    log.append(('send', x))
                    slots[d[1]] = 'p' + str(next_id)
                    if x is not None:
                        x = x[0], x[1] + (slots[d[1]],)
                    next_id += 1
                else:
                    ensure(k == 'app', 'skeleton term supply')
                    born += 1
                    visible = {v: slots[v] for v in f.free(d[1])}
                    x = ('delayed', (born, d[1], visible), x), {}
                args.append((k, x))
                d = d[2]
            pending.extend(reversed(args))
    raise TimeoutError('UNKNOWN: skeleton exceeded 20000 steps')


def observe(u, choices, painted, fresh):
    if not painted:
        v, path = transfer(choices, u)
        return (v[1], tuple(path)) if v[0] == 'T' and v[1] in fresh else None
    if u[0] == 'T' and u[1][0] in fresh:
        return u[1][0], u[1][2]
    return None


def open_pass(term, env, depth, choices, faces, painted):
    ty = infer(term, env)
    args, requests, audit, fresh = [], [], [], set()
    while ty[0] != 'T':
        k = 'e%d.%d' % (depth, len(args))
        if ty[0] == 'all':
            u = 'T', (k, bit(ty[1]), ()) if painted else k
            fresh.add(k)
            requests.append(('at', (k, ())))
            args.append(('at', u))
            ty = sub(ty[2], ty[1], u)
        else:
            env[k] = ty[1]
            requests.append(('app', (('v', k), {})))
            args.append(('app', ('v', k)))
            ty = ty[2]
    shadow = skeleton(term, requests, len(choices), len(faces))
    n, actual = head(term, args[::-1], choices, faces, painted, env, audit)

    def tag(u):
        return observe(u, choices, painted, fresh)

    log = [(k, tag(u) if k == 'send' else u) for k, u in audit]
    ensure(shadow == (n, [tag(u) for k, u in actual if k == 'at'], log), 'projection mismatch')
    counts['projected passes'] += 1
    counts['demands'] += sum(k == 'open' for k, _ in log)
    ty = env[n]
    paths, children = {}, []
    for (op, x), (kind, a) in zip(args, actual, strict=True):
        ensure(kind == op, 'different neutral argument sort')
        if kind == 'at':
            legal(ty, a)
            if painted:
                ensure(a[0] == 'T' and a[1][0] == x[1][0], 'wrong fresh input')
                paths[x[1][0]] = bit(a[1]) ^ bit(x[1]), list(a[1][2])
            else:
                origin, path = transfer(choices, a)
                ensure(origin == x and len(path) % 2, 'not an odd bare path')
                paths[x[1]] = path
            ty = sub(ty[2], ty[1], a)
        else:
            equal(infer(a, env), ty[1])
            children.append((a, x[1]))
            ty = ty[2]
    return n, paths, children, log


@dataclass
class Trace:
    outside: tuple
    paths: dict
    size: int
    faces: list
    children: list
    log: list


def replay(term, wanted, ctx, depth, bits, faces, base, q, root=0):
    equal(exterior(infer(term, ctx), bits, root), base.outside)
    equal(exterior(ctx[wanted], bits, root ^ q), base.outside)
    ctx, bits, faces = ctx.copy(), bits.copy(), faces.copy()
    n, paths, children, log = open_pass(term, ctx, depth, bits, faces, True)
    ensure(base.log == log, 'different demands')
    ensure(n == wanted and len(bits) == base.size and faces == base.faces, 'different replay')
    for face in faces:
        ensure(len({bits[i] for i in face}) <= 1, 'component changed color')
    ensure(paths.keys() == base.paths.keys(), 'changed universals')
    for x, path in base.paths.items():
        diff, trace = paths[x]
        ensure(trace == path, 'different transfer history')
        ensure(diff == sum(bits[i] for i in path) % 2 == q, 'future path')
        counts['later'] += 1
        counts['long'] += len(path) > 1
    for (a, z), trace in zip(children, base.children, strict=True):
        replay(a, z, ctx, depth+1, bits, faces, trace, q, root ^ q)


def inspect(term, goal, env, choices, faces, paths, starts, outside):
    equal(exterior(infer(term, env), choices), outside)
    equal(exterior(env[goal], choices), outside)
    env, choices, faces = env.copy(), choices.copy(), faces.copy()
    depth = len(starts)
    starts = starts + [(set(choices), set(paths))]
    n, now, children, log = open_pass(term, env, depth, choices, faces, False)
    ensure(n == goal, 'wrong neutral head')
    paths = paths | now
    subtrees = []
    for (child, wanted), domain in zip(children, domains(outside, depth), strict=True):
        trace = inspect(child, wanted, env, choices, faces, paths, starts, domain)
        subtrees.append(trace)
        for earlier, older in starts:
            retained = choices.keys() - earlier
            for group in parts(retained, faces):
                raw, ctx = decorate(child, env, choices, group, older, earlier)
                ty = infer(raw, ctx)
                # Erasing every label on a binder leaves ordinary System F.
                # A direct short normal form checks the contributing occurrence.
                plain, gamma = erase(raw), {k: erase(t) for k, t in ctx.items()}
                types = set(f.free(plain))
                for t in gamma.values():
                    types.update(f.free(t))
                equal(f.infer(plain, types - gamma.keys(), gamma), erase(ty))
                answer = f.nf(plain)
                ensure(answer[0] == 'v' and answer[1][0] == wanted, 'wrong contributing copy')
                q = bit(answer[1])
                equal(erase(ty), erase(ctx[answer[1]]))
                for x in f.free(ty):
                    name, _, _ = x
                    if name not in older:
                        ensure(sum(i in group for i in paths[name]) % 2 == q, 'old path')
                        counts['old'] += 1
                        counts['suffix'] += bool(earlier)
                if not earlier:
                    bits = {i: int(i in group) for i in choices}
                    replay(raw, answer[1], ctx, depth+1, bits, faces, trace, q)
                    counts['cuts'] += 1
    return Trace(outside, now, len(choices), faces, subtrees, log)


def check(name, u, v, enc, dec):
    p = 'v', 'input'
    f.check(name, call(dec, call(enc, p)), p, u, ctx={'input': u, 'o': O})
    ensure(profile(u)[1] <= profile(v)[1], 'type order')
    start = 'gate', Gate(v, v, v, {}, 0), call(enc, p)
    inspect(call(dec, start), 'input', {'input': u, 'o': O}, {}, [], {}, [], u)


def z(t):
    return all_t(lambda a: arr(arr(t, a), a))


def delayed():
    # A method uses the same private polymorphic argument twice.
    def k(a):
        return all_t(lambda y: arr(y, a))

    def m(a):
        return all_t(lambda t: arr(arr(t, t, a), t, a))

    source = all_t(lambda a: arr(k(a), a))
    public = all_t(lambda a: arr(m(a), k(a), a))

    def send(p, a, run, arg):
        def relay(left, right):
            body = gen(lambda y: lam(y, lambda x: at(right, a,
                lam(k(a), lambda r: at(r, y, x)))))
            return at(left, a, f.const(k(a), at(p, a, body)))
        box = gen(lambda r: lam(arr(k(a), r), lambda l: call(l, arg)))
        return at(run, z(k(a)), lam(z(k(a)), lambda x: lam(z(k(a)),
                  lambda y: relay(x, y))), box)

    def decoder(h, a, g):
        run = gen(lambda t: lam(arr(t, t, a), lambda op: lam(t, lambda x: call(op, x, x))))
        return at(h, a, run, g)

    enc = lam(source, lambda p: gen(lambda a: lam(m(a), lambda run:
        lam(k(a), lambda arg: send(p, a, run, arg)))))
    dec = lam(public, lambda h: gen(lambda a: lam(k(a), lambda g: decoder(h, a, g))))
    return ('delayed', source, public, enc, dec)


def multiple():
    source = all_t(lambda a: arr(P(a), a))
    r = lambda a: all_t(lambda z: arr(z, P(a), f.Bool, a))
    target = all_t(lambda a: arr(r(a), a))
    o = 'v', 'o'

    def use(a, run):
        again = gen(lambda w: lam(w, lambda x: at(run, w, x, at(o, P(a)), f.false)))
        return gen(lambda y: lam(y, lambda x: at(run, y, x, again, f.true)))

    def test(a, k):
        return gen(lambda t: lam(t, lambda x: lam(P(a), lambda m:
            lam(f.Bool, lambda b: at(b, a, at(m, t, x), at(k, t, x))))))

    enc = lam(source, lambda p: gen(lambda a: lam(r(a), lambda run: at(p, a, use(a, run)))))
    dec = lam(target, lambda h: gen(lambda a: lam(P(a), lambda k: at(h, a, test(a, k)))))
    return ('three transfers', source, target, enc, dec)


def roots():
    u = z(z(O))
    k = lambda a: all_t(lambda c: arr(arr(c, a), arr(a, c), u, c))
    v = all_t(lambda a: arr(k(a), I, a))
    enc = lam(u, lambda p: gen(lambda a: lam(k(a), lambda op:
        f.const(I, at(op, a, f.identity(a), f.identity(a), p)))))
    i = gen(f.identity)

    def body(h):
        skip = gen(lambda c: f.const(arr(c, I), lam(arr(I, c), lambda t: f.const(u, call(t, i)))))
        unused = at(h, I, skip, i)

        def child(w):
            def use(y, b):
                return gen(lambda d: f.const(arr(d, y), lam(arr(y, d), lambda t:
                    f.const(u, at(w, d, lam(O, lambda x: call(t, call(b, x))))))))
            return gen(lambda y: lam(arr(O, y), lambda b: at(h, y, use(y, b), unused)))

        def change(q):
            return gen(lambda x: lam(arr(z(O), x), lambda k:
                at(q, x, lam(z(O), lambda w: call(k, child(w))))))

        extract = gen(lambda c: f.const(arr(c, u), lam(arr(u, c), lambda t:
            lam(u, lambda q: call(t, change(q))))))
        return at(h, u, extract, i)
    return ('two roots', u, v, enc, lam(v, body))


def hidden():
    # A method is called on a compound referring to both the old A and the
    # new Y. A private application at Y must still work upon return.
    method = lambda a: all_t(lambda t: arr(arr(a, a), t, t))
    source = all_t(lambda a: arr(P(a), a))
    target = all_t(lambda a: arr(method(a), P(a), a))

    def use(a, run, k, y, w):
        box = all_t(lambda r: arr(arr(r, a), arr(y, r), y, a))
        val = gen(lambda r: lam(arr(r, a), lambda j: lam(arr(y, r),
            lambda m: lam(y, lambda x: call(j, call(m, x))))))
        back = at(run, box, f.identity(a), val)
        return at(back, y, lam(y, lambda z: at(k, y, z)), f.identity(y), w)

    enc = lam(source, lambda p: gen(lambda a: lam(method(a), lambda run: lam(P(a),
        lambda k: at(p, a, gen(lambda y: lam(y, lambda w: use(a, run, k, y, w))))))))
    dec = lam(target, lambda h: gen(lambda a: lam(P(a), lambda k:
        at(h, a, gen(lambda t: f.const(arr(a, a), f.identity(t))), k))))
    return ('hidden Y in private compound', source, target, enc, dec)


def detached():
    # T is chosen as Z(P(A)), but no written method domain links T to A.
    m = all_t(lambda t: arr(arr(t, t, t), t, t))
    source = all_t(lambda a: arr(P(a), a))
    target = all_t(lambda a: arr(m, P(a), a))

    def send(p, a, run, k):
        w = z(P(a))
        def relay(left, right):
            body = gen(lambda y: lam(y, lambda x: at(right, a,
                lam(P(a), lambda r: at(r, y, x)))))
            return gen(lambda r: lam(arr(P(a), r), lambda h:
                at(left, r, f.const(P(a), call(h, body)))))
        box = gen(lambda r: lam(arr(P(a), r), lambda v: call(v, k)))
        both = at(run, w, lam(w, lambda x: lam(w, lambda y: relay(x, y))), box)
        return at(both, a, lam(P(a), lambda h: at(p, a, h)))

    enc = lam(source, lambda p: gen(lambda a: lam(m, lambda run:
        lam(P(a), lambda k: send(p, a, run, k)))))
    dup = gen(lambda t: lam(arr(t, t, t), lambda op: lam(t, lambda x: call(op, x, x))))
    dec = lam(target, lambda h: gen(lambda a: lam(P(a), lambda k: at(h, a, dup, k))))
    return ('detached method', source, target, enc, dec)


def nested(n):
    # The original input is held at an opaque type through n+1 methods.
    # Its type and term applications must both survive until it returns.
    @cache
    def method(k):
        if k == 0:
            return I
        return all_t(lambda x: arr(method(k-1), x, x))

    def run(k, f, t, u):
        return at(f, t, value(k-1), u) if k else at(f, t, u)

    @cache
    def value(k):
        if k == 0:
            return gen(f.identity)
        return gen(lambda x: lam(method(k-1), lambda r: lam(x,
            lambda v: run(k-1, r, x, v))))

    target = all_t(lambda a: arr(method(n), a, a))
    enc = lam(I, lambda p: gen(lambda y: lam(method(n), lambda r: lam(y,
        lambda x: at(run(n, r, I, p), y, x)))))
    dec = lam(target, lambda h: gen(lambda y: lam(y, lambda x: at(h, y, value(n), x))))
    return 'nested return', I, target, enc, dec


def private_returns():
    for n in (0, 1, 2, 3, 4, 8, 16, 32):
        before = counts['cancellations']
        check(*nested(n))
        ensure(counts['waiting'] == n+1, 'missing private operations')
        ensure(counts['cancellations'] - before == n+1, 'wrong number of returns')

    # A private identity is waiting behind two opaque names. Interchanging
    # the two return frames must fail even though both expand to I.
    a = 'T', 'Y'
    env = {'f': ('T', 'inner'), 'x': a}
    slots = {'outer': I, 'inner': ('T', 'outer')}
    stack = [('app', ('v', 'x')), ('at', a), ('down', 'outer'), ('down', 'inner')]
    stack_type(('v', 'f'), stack, env, slots)
    try:
        stack_type(('v', 'f'), stack[:2] + stack[2:][::-1], env, slots)
    except ValueError as ex:
        ensure(str(ex) == 'labeled type mismatch', 'wrong error at return')
    else:
        raise AssertionError('accepted swapped returns')


def mixed(cases):
    # Build splits with both directions in one domain, then add a
    # continuation either around the whole arrow or around each endpoint.
    def arrow(left, right):
        _, u, v, e, d = left
        _, w, zt, a, b = right
        enc = lam(arr(u, w), lambda t: lam(v, lambda x: call(a, call(t, call(d, x)))))
        dec = lam(arr(v, zt), lambda t: lam(u, lambda x: call(b, call(t, call(e, x)))))
        return 'arrow', arr(u, w), arr(v, zt), enc, dec

    def box(case):
        _, u, v, e, d = case
        def use(x, y, g):
            return lam(z(x), lambda t: gen(lambda a: lam(arr(y, a), lambda k:
                at(t, a, lam(x, lambda b: call(k, call(g, b)))))))
        return 'boxed', z(u), z(v), use(u, v, e), use(v, u, d)

    for left in cases:
        for right in cases:
            both = arrow(left, right)
            check(*both)
            check(*box(both))
            check(*arrow(box(left), box(right)))

    # X is a bare operand syntactically. Its private argument is a
    # compound, so the forwarded X must produce an inert entry.
    target = all_t(lambda a: all_t(lambda _: a))
    enc = lam(O, lambda p: gen(lambda a: gen(lambda _: at(p, a))))
    for operand in (lambda _: I, lambda y: arr(y, y), lambda y: z(z(y))):
        dec = lam(target, lambda h: gen(lambda y:
            at(gen(lambda x: at(at(h, y), x)), operand(y))))
        check('forwarded compound', O, target, enc, dec)


def small_splits():
    for n in range(2, 9):
        for t in small(n):
            check('small identity', t, t, f.identity(t), f.identity(t))
            e = lam(t, lambda p: gen(lambda x: lam(arr(t, x), lambda h: call(h, p))))
            d = lam(z(t), lambda h: at(h, t, f.identity(t)))
            check('small continuation', t, z(t), e, d)


def reject_unshared():
    # Two erasures agree but the pending type application needs color zero.
    # Relabeling the private quantifier at the receiver breaks the argument.
    def identity_at(b):
        key = 0, b
        return 'all', key, arr(('T', key), ('T', key))

    for name, a, b in [('recolored compound', identity_at(1), identity_at(0)),
                       ('application at an atom', ('T', ('Y', 1, ())), ('T', ('Y', 0, ())))]:
        gate = Gate(('T', 0), a, b, {0: 'p0'}, 0, 1, 0)
        try:
            demand(gate, [('at', ('T', ('Y', 0, ())))], {'p0': 1}, [{'p0'}], True, [])
        except ValueError as ex:
            ensure(str(ex) == 'non-atomic terminal change or waiting elimination', 'wrong rejection')
        else:
            raise AssertionError(name)


if __name__ == '__main__':
    before = f.checks
    v = all_t(lambda x: all_t(lambda y: arr(arr(y, x), P(y), x)))
    for t in (O, I, v, z(z(v))):
        check('identity', t, t, f.identity(t), f.identity(t))
    cases = [detached(), hidden(), multiple(), roots(), delayed()]
    for case in cases:
        check(*case)
    check('Joint', P(N), N, C, D)
    reject_unshared()
    for case in ('long', 'private tails', 'cancellations', 'shared compounds', 'suffix'):
        ensure(counts[case] > 0, 'untested condition ' + case)
    print('Specific controls', counts)
    counts.clear()
    with redirect_stdout(StringIO()):
        small_splits()
    ensure(f.checks - before == 1424, 'unexpected case count')
    ensure(counts['quantifier only'] > 0, 'no quantifier-only gate')
    print('Small splits', counts)
    counts.clear()
    with redirect_stdout(StringIO()):
        mixed(cases)
    ensure(f.checks - before == 1502, 'missing composed case')
    print('Compositions and forwarded compounds', counts)
    counts.clear()
    with redirect_stdout(StringIO()):
        private_returns()
    ensure(f.checks - before == 1510, 'missing nested return')
    print('Nested returns', counts)
    print('Open equations', f.checks - before, 'cached contractions', f.steps)
