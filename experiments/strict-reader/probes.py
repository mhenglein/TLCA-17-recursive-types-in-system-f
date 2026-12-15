"""Symbolic open tests. Run from the repo root with Python 3.12 -B."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'positive_encoding'))
from check import (alpha, all_t, gen, lam, arr, call, at, check, ensure, free,
                   nf, identity, infer, O, Bool, true, sub as substitute)

P = lambda t: all_t(lambda b: arr(b, t))
I = all_t(lambda b: arr(b, b))
S = all_t(lambda a: arr(all_t(lambda x: arr(arr(x,a), P(x), a)), a))
p = ('v', -1)
v = ('v', -2)
# An open identity can include transmissions in both directions.
relay = gen(lambda a: lam(a, lambda x: at(gen(lambda b: identity(b)), a, x)))
check('blue literal, two bare relays', at(relay, S, v), v, S, ctx={-2:S})
check('input eta', gen(lambda b: lam(b, lambda x: at(p,b,x))), p, P(S), ctx={-1:P(S)})
check('fixed type probe loses open input',
      gen(lambda b: lam(b, lambda x: at(p,Bool,true))), p, P(S), False, {-1:P(S)})
# A hidden type can be supplied by a proper pattern despite the identity.
pattern = lambda t: all_t(lambda a: arr(arr(t,a),a))
U = pattern(Bool)
j = gen(lambda b: identity(pattern(b)))
check('proper pattern identity', at(j,Bool), identity(U), arr(U,U))
ensure(alpha(pattern(O)) != alpha(U), 'masking a component must change the instance')
# A single transit need not be impossible. A larger carrier can send I.
K = all_t(lambda a: arr(all_t(lambda x: arr(arr(x,I),x,a)),a))
send = lam(I, lambda y: gen(lambda a: lam(all_t(lambda x: arr(arr(x,I),x,a)),
                                        lambda h: at(h,I,identity(I),y))))
recv = lam(K,lambda n: at(n,I,gen(lambda x: lam(arr(x,I),lambda f:f))))
check('small type through larger gate', call(recv,call(send,v)),v,I,ctx={-2:I})
# Avoid identifying typed trial terms with raw changed-code readings.
bad = gen(lambda x: lam(x,lambda u:u))
try:
    infer(at(bad,I,true),set(),{})
except ValueError as error:
    ensure(str(error)=='domain mismatch', 'unexpected negative control')
else:
    raise AssertionError('ill-typed trial accepted')
# A genuine iterator supplies the hidden carrier and the exact call, but no id.
step = lambda a: all_t(lambda x: arr(arr(x,a),P(x),a))
C = lam(P(S),lambda q:gen(lambda a:lam(step(a),lambda h:
        at(h,S,lam(S,lambda x:at(x,a,h)),q))))
run = gen(lambda a:lam(step(a),lambda h:lam(S,lambda x:at(x,a,h))))
Y = ('T',-3)
s = ('v',-4)
fold = at(run,Y,s)
ctx = {-4:step(Y),-1:P(S)}
def trial(c):
    lhs = call(fold,call(c,p))
    rhs = at(s,S,fold,p)
    for t in [lhs,rhs]:
        ensure(infer(t,{-3},ctx)==Y,'open iterator endpoint')
    return alpha(nf(lhs))==alpha(nf(rhs))
ensure(trial(C) and not free(C) and not free(run), 'iterator control')
print('PASS fresh Y,s,p with red literal and exact call in iterator')
# Type erasure alone would hide a changed operand at the neutral head.
ensure(alpha(nf(at(s,O,fold,p))) != alpha(nf(at(s,S,fold,p))), 'mask invisible')
print('PASS changed raw operand survives at the open head')

# Typed, independent alternative for the first proper match. A type
# variable has one extra term variable, keyed by its distinct binder.
def lift_type(t):
    if t[0] == 'T':
        return t
    if t[0] == 'all':
        return ('all', t[1], arr(('T', t[1]), lift_type(t[2])))
    return arr(lift_type(t[1]), lift_type(t[2]))


bottom = ('v', -5)
seed = ('v', -6)
def instrument(t, carrier, blue, env):
    def rec(u):
        return instrument(u, carrier, blue, env)
    match t:
        case ('v', _):
            return t
        case ('gen', i, b):
            return ('gen', i, lam(('T',i), lambda x:
                    instrument(b, carrier, blue, env | {i:x})))
        case ('lam', i, a, b):
            return ('lam', i, lift_type(a), rec(b))
        case ('app', f, x):
            return call(rec(f), rec(x))
        case ('at', f, a):
            if a[0]=='T':
                w = env[a[1]]
            elif blue and alpha(a)==alpha(carrier):
                w = seed
            else:
                w = at(bottom, lift_type(a))
            return at(rec(f), lift_type(a), w)
        case _:
            raise ValueError('unknown term')


# Observe the added argument directly with a handler. No source-law
# assumption about the program in these positive and negative tests.
observer = ('v', -7)
observe_type = all_t(lambda x: x)
def observe(source, blue, want, label):
    ensure(alpha(infer(source,set(),{-7:observe_type})) == alpha(U), label)
    body = instrument(source, U, blue, {})
    ty = lift_type(U)
    gamma = {-7:lift_type(observe_type),-6:ty,-5:O}
    ensure(alpha(infer(body,set(),gamma)) == alpha(ty), label+' translation')
    answer = gen(lambda a: identity(a))
    check(label, call(lam(lift_type(observe_type), lambda h:
          substitute(body,-7,h)), answer), want, ty, ctx={-6:ty,-5:O})


forward = gen(lambda x: at(observer,x))
literal = at(forward,U)
proper = at(gen(lambda b: at(forward,pattern(b))), Bool)
ensure(alpha(nf(literal)) == alpha(nf(proper)), 'original equal')
observe(literal,True,seed,'blue literal survives a variable alias')
observe(literal,False,at(bottom,lift_type(U)),'red literal receives default')
observe(proper,True,at(bottom,lift_type(U)),'blue proper instance misses seed')
for term in [C,run]:
    original = infer(term,set(),{})
    translated = instrument(term,S,term is run,{})
    ensure(alpha(infer(translated,set(),{-5:O,-6:lift_type(S)})) ==
           alpha(lift_type(original)), 'iterator translation type')
print('PASS witness translation on typed iterator programs')
