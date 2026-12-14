# How many children can use the same argument?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7711124737). Branch from f70cb038beb0a8133678ed0653c73e7f0bdad1c6 with [FamilyPrices](family-prices.md) and main 1693293. [Source question](../research/problem.md).

## Route before formalization

1. Take the H of C100 and an arbitrary closed finite carrier T. Ask a single handler to read the first map f : B→T at k identical observations with empty input. Each child has a single request in its outermost slot and some common result. At an arrow slot use an arbitrary term request. At a universal use a type label. Use empty outer and handler type demands. Ignore the other map and the payload.
2. Alter only the grouping of two requests. Give one child no request and give another two. On the original observation there are k ones. On the altered observation there are k−2 ones, a zero and a two. Each trace for a split must be available exclusively for the original singleton. Therefore an encoder must distinguish the grouping at each k ≥ 2 in every web with the stated data.
3. In a handler let a program use f through n functions λb.(f b)[Uᵢ] or λb.(f b) vᵢ, according to the first slot of T. Choose the type or term arguments outside the individual function calls. Each can vary with the enclosing environment. Subsequent computation can use them any number of times. Try to show that for k > n the first observation can always be replaced by the second at exactly the same cost. Work in an arbitrary commutative cost monoid to include arbitrary enclosing binders. Keep addition of occurrences separate from the argument slot of each occurrence.
4. Test whether this implication survives arbitrary further computation and repeated uses, allowing the marked input in earlier phases. Seek a sufficient syntactic criterion on whole programs and apply C117 and the actual C100 open equation. Test the hypothesis at a genuine typed Church constructor. Look for a typed escape using a separate argument chosen at each invocation and check whether k distinct arguments can actually distinguish k children.
5. Keep the exclusion separate from the unrestricted lower bound. In particular, a bound on the number of written function calls does not directly give a bound on the number of different semantic arguments. Review quantifiers independently. Compile in Lean, audit all local declarations, replay in the kernel, run repository checks and reproduce on a clean revision. Push verified milestones only to the named branch and link them in the issue for the coordinator.

## A test outside the restriction

The shared-argument implication now compiles through Church. For a sharper control try

    M = ∀A.(∀X.(X→A)→H(X)→A)→A
    N = ∀Y.(∀X.(X→M)→H(X)→Y)→Y
    π t = ΛA.λg.t[A] (ΛX.λr p.g[X] (λx.(r x)[A] g) p)
    e p = ΛY.λh.h[N] π p
    ι m = ΛY.λh.m[Y] (ΛX.λr p.p[Y] (ΛB.λf u s.u (s[I] id)))
    d t = t[H(N)] (ΛX.λr.H(ι ∘ r))

Check genuine iteration via π. Check that each exposed child with any type demands and no handler requests is recovered at its exact token, for any number of children, including both distributions. Try to prove unique input cost at the chosen outputs. Test a supplied child at N demanding an outer label 0 and one call of its handler. The call asks the first map for an M token demanding label 1 and no handler. Then π should force both labels under one binder. Offer them separately and make both answer predicates empty. The child should fail at N, while everything observed through π passes at M. Test whether this excludes every decoder of e despite the positive control. Keep arbitrary other encoders at N separate.
