# Can an abstract kernel pass its diagonal to the payload?

14 December 2026 · 17-AV · [Issue 95](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/95) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2341d62468402e660353cff62c0f1af43afe90fb) · [Independent argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/95#issuecomment-7688814409)

**Ordinary theorem.** Let P X = ∀Z.Z→X. Take any System F type T, answer variable Y, p:P T and j:P T→Y→Y, with arbitrary additional context. Let F:T→T→Y be fresh. Set

    d = λz:T.F z z       w = p[T→Y] d.

No m in the original context without F satisfies both

    m : ∀X.(X→T→Y)→P X→Y
    m[T] F p =βη j p (F w w).

The original p is available to m before it receives its abstract copy. T may even contain Y. In the application to [Mendler's rule](../research/problem.md) T is outside Y. The fresh X below is independent of both.

## Normal forms

We use [typed β normalization, subject reduction and untyped βη confluence](../sources/child-transform.md#normal-forms) as in the comparison of open terms in Section 87 of the [working paper](../paper/one-test.tex). Both kinds of application and abstraction are kept in the coding. For two well-typed terms at the same type, even raw conversion implies equality of their typed long forms. We can therefore compare their typed β-normal, η-short forms up to renaming.

Here is the last implication in detail. At a β-normal term, contracting either η redex leaves a β-normal term. Its function part was neutral, and the original abstraction could not stand in function position of a matching application. Shortening terminates by size. Disjoint contractions commute. In nested contractions the inner one is in the function part of the outer redex and survives unchanged when the outer binder is removed. Contracting it first preserves freshness. Hence shortening has a unique result. The long expansion of a β-normal term can be shortened back to that term by undoing its new expansions from the inside out. Equal typed long forms thus give equal short forms. This argument uses no untyped reconstruction of missing type annotations at intermediate terms.

## Proof

Choose X fresh and f:X→T→Y, q:P X fresh. Normalize m[X] f q by β before identifying X with T and f,q with F,p. These substitutions of a type and two variables preserve β normality. In particular they do not insert any application.

The right side in short form contains λz:T.F z z. Its binder cannot contract since z also occurs in F z. Since F is fresh, its two applications must descend from f a b in the normalized body. In a β-normal term an η contraction cannot create applications. It can remove a trailing argument with its binder, but cannot alter the head of a surviving neutral spine. The two arguments of the displayed occurrence must both shorten to z. Use distinct names for all binders.

The first argument a:X is neutral since X is atomic. Its own head and eliminations persist when it is shortened as an argument. Hence a was the surviving bound variable z, originally of type X. No occurrence of this z could have a term or type argument. A β-normal expression shortening to z is either z itself or has a use of z with at least one elimination. Indeed the first reverse η expansion at z would apply it, and further expansions retain an applied occurrence. Substitution did not change any application at z. Thus the second argument b:T had to be z as well. This is impossible at the original distinct types T and X.

## Boundary

Give m one additional argument i:X→T. It can then put

    d′ = λx:X.f x (i x)
    m[X] f i q = j p (d′ (q[X→Y] d′)).

At X=T, f=F, i=id and q=p this gives the desired result by β. It matters that i specializes to the identity.

In the [selected-call construction](selected-calls.md), a kernel k could define m[X] f q = k[X] f q (C p). The theorem rules out a single calculation valid for all independent F. It cannot rule out a calculation specific to F = I[T→Y] k. That substitution can introduce β redexes. [Issue 94](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94) asks about the actual call. The alternative two-probe suggestion on #95 is unverified and unused. This note contains no Lean claim.
