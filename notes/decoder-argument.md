# The original payload and a call through that payload

14 December 2026 · 17-AV · [Issue 94](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2341d62468402e660353cff62c0f1af43afe90fb) · [Proof outline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94#issuecomment-7688796316)

Put P X = ∀Z.Z→X. At a fixed carrier T and constructor C, ask for a term-closed H of type ∀Y.(P T→Y→Y)→T→Y. Write h = H[Y] j. The test is the single open equation

    h (C p) =βη j p (h (p[T→Y] h))                           (1)

in fresh Y, j:P T→Y→Y and p:P T. The same h occurs twice on the right. The step j also sees the entire original input.

**Status.** This is a necessary test of [full recursion](../research/problem.md). Below we consider one form of h for the [joint programs](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean). A [separate proof](open-payload.md) now treats unrestricted H at this same constructor.

## Why (1) is necessary

Given the full recursor R, define H[Y] j = R[Y] g where

    g[X] f r q = j (ΛZ.λz:Z.f (q[Z] z)) (r (q[X→Y] r)).

Here f:X→T, r:X→Y and q:P X. The term abstracting Z and z has type P T. In the full law take X=T, f=id and q=p. The first argument of j contracts to p by term and type η, and the second gives (1).

A proposed converse took j p y = g[T] id y p. It fails the type check. The argument y:Y cannot fill the slot T→Y. In particular [C064](../research/claims/C064.md) does not settle (1).

## Two checks

The joint iterator has I[U] k (C p) = k[T] (I[U] k) p and the decoder has D (C p) = p, both by open βη. If j only returns its second argument, the law holds with h = I[Y] (ΛX.λr:X→Y.λq:P X.r (q[X→Y] r)). Thus the isolated self-application is possible.

Now take U = P T→Y. A trial kernel at abstract X with f:X→U, q:P X and a:P T is

    k[X] f q a = j a (f (q[X→Y] (λx:X.f x a)) a).

With F = I[U] k and h t = F t (D t), the left side of (1) gives j p (F (p[T→Y] (λx:T.F x p)) p). Both uses of p as the last argument of F keep the parent's input. In (1) they must supply the child's decoded input. Simply writing D x under the binder for x:X fails because D expects T.

## Restriction to an iterator followed by the decoder

**Ordinary theorem.** Keep exactly T, C, I and D of the joint construction. Let k be any term in Y,j at type ∀X.(X→U)→P X→U, with U = P T→Y. No such k satisfies (1) with

    F = I[U] k                   h = λt:T.F t (D t).

The two equations reduce the left side of (1) to k[T] F p p. We use the typed comparison of short forms from [the separate diagonal argument](diagonal-argument.md#normal-forms). Normalize k to its β-normal, η-short form. From here on k and |k| refer only to this normalized term and its size. Normalization of the original program could have increased its size. By the definitions of runI and handlerI,

    F = λn:T.n[U] b              b = λq.q[U] id id (λs.λi.i k).

Both identity maps are at U. The type of q is Q U as defined in the [joint construction](quantified-probes.md#the-two-terms). The handler b is already short. Count each term variable, application, abstraction, type application and type abstraction as one node. Ignore the sizes of type annotations and type arguments. The size of b is |k|+14. In addition to k there are the binder q, its occurrence and its type application, three term applications, two identities of size two, and four nodes in λs.λi.i k.

### Where the handler comes from

Normalize k[X] f q a at fresh X, f:X→U, q:P X, a:P T. The β-normal result M has at most |k|+7 nodes. The seven added nodes are the type application and three applications to variables. Reducing initial binders substitutes only a type and variables. Now substitute T for X, p for both q and a, and λn.n[U] b for f.

At a bare f this inserts the abstraction. At f x the argument has atomic type X before substitution. It is neutral, and its head cannot be f since the successive types of f end at Y and none is X. Thus after recursively treating the arguments the only new reduction at this head gives x′[U] b with x′ still neutral. Any further argument remains on that spine. At all other heads just recurse into the arguments. This constructs a β-normal form without reducing inside b.

Mark the inserted copies of b. In the resulting term each is an argument on a neutral spine. It cannot itself be the final variable removed by η and it contains no η redex. In particular an η contraction cannot take it apart. A subterm equal to b after shortening cannot properly include a marked b or be properly included in one, by size. A disjoint subterm cannot be large enough either. All nodes introduced for a substituted f lie on its application to a marked b or enclose that application. The surviving parts disjoint from marked subtrees and their ancestors come from M. In the bare case the extra variable n under λn.n[U] b can occur in such a disjoint part only as a single node. Hence any copy of b in the short form is a marked copy.

### Two first type arguments

**The same binder must supply both inputs.** A kernel can use f and D at different arguments. For example, k[X] f q a = j a (f (q[X→X] id) (D (a[T→T] id))) is well typed. Here each identity is at the indicated domain. The mere presence of both programs gives no contradiction.

On the right of (1), put w = p[T→Y] h. The short form of j p (h w) contains the argument

    λz:T.z[U] b (D z)

inside w. In fact h w reduces to w[U] b (D w) with neutral head p. Because j and p are free, the matching short form must have head j with first argument p, then head p in the second argument, with exactly this h as the argument after its first type application. The body of D z has three immediate binders for a type, an input and a type r, then a handler binder. It projects from z[W r] handlerD, where W r = (r→r→r)→r. The projection applies this neutral term to a selector. Shortening inside its arguments cannot remove the use of z at W r. In particular D z cannot shorten to z, and the displayed binder for z remains.

If the two sides agreed, the indicated b in z[U] b (D z) would be marked. It cannot come from a bare occurrence of f. That inserts λn.n[U] b without the extra application to D z, and no surrounding use applies a bare f. It must therefore come from f x. Rename all binders apart. Since x:X was neutral, its head can be z with no eliminations only if x was that bound variable itself. Neither type substitution nor identifying the free variables q,a with p identifies two bound variables. A surviving bound occurrence keeps its binder through η contraction, since η removes a binder only together with its sole occurrence. Thus the z in the decoder must come from that very same binder. The binder originally had type X. None of its original occurrences could have a term or type argument. Every first elimination added at z by the replacement of f is at U. Shortening cannot change this first argument to W r. In this argument z is local to M and cannot occur freely in an inserted b. Since U ends in Y and W r ends in the newly bound r, the occurrence in D z is impossible.

**Limit.** This argument uses the fact that the last argument to k after decoding is the variable p. For h t = I[T→Y] k t t the last argument is C p. Substituting this term may create additional redexes, so the node bound does not follow. The [independent function test](diagonal-argument.md) cannot justify this substitution either. No coverage of all H follows. This is an ordinary argument with no Lean claim.
