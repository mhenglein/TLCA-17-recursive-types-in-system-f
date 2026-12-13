# Can iteration recover an arbitrary variable?

13 December 2026 · 17-AJ · [issue 36](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/36) · codex/tlca-17-interaction · base 37d3a116f54137d05030cf1a623b0b7676435642

## Initial target

Suppose System F implements the full open Mendler recursion equation at G(X)=∀B.B→(X→B)→B on a closed type N. Use c:G(N)→N and r as in [the source](../sources/icfp99.md). For the usual iterator M in [Theorem 23](../research/claims/C029.md), try

```text
h[X] j u p = ΛA.λk:K(A). k[X] (λx:X. u x[A] k) p
o          = r[M] h
b[X] u p   = c (G u p)
a m        = m[N] b
```

If o (a m) = m on a variable then a predecessor on N transfers to M, contradicting Theorem 23. This equality actually fails regardless of o. The first type application in a uses a fixed closed type. A raw input requiring a nonempty first tag becomes indistinguishable from bottom. The equation in the other direction does not give the desired predecessor.

## Stronger test before formalization

1. Test the full uninstantiated computation. For **every** type body the image of bottom under c must be nonempty. Ignore the tag, the map back and the shape. Call the recursive function on bottom and attach a node as in [the descent proof](../research/claims/C019.md). This is allowed at every candidate. If c bottom were bottom, the result on bottom would be a tree strictly above itself. Test even the constant case. An ordinary split alone can have a strict constructor.
2. Put L=c bottom. Every closed N has a universal on its result spine. A nonempty raw input v requiring a nonempty tag there passes the default-tag test at N. Also require a nonempty argument at an extra position beyond the last request made by one fixed token of L. Then L is not contained in v.
3. For any typed observation e:N→M, a(e v) is bottom or contains L. Test the answer of the iterator with this candidate. It contains bottom, and every result of b contains L. This excludes a(e x)=x on a variable, even if the observation uses the full recursive step.
4. Strengthen to arbitrary finite successor depth using the [predecessor](../research/claims/C025.md) D at N. Test the candidate requiring the same condition after up to i applications of D. D bottom is bottom by D(s bottom)=bottom. For a step result, D(c(G u p))=p[N] z u by the decoder law. Instantiating the original p:G(X) at this very candidate gives the required closure under each observation. No definitional naturality beyond expansion of the displayed terms. A purported section even just on s^i x would imply the condition on v.
5. Check how much of the open rule the formal result needs. For the intended o, b, the composite w = a o satisfies w(c p)=c (G w p) by direct calculation. Thus w fixes every numeral, but fails on every s^i x with x free. Compare with the identity homomorphism. This would exclude uniqueness of homomorphisms by conversion, an extra property absent from the original question. Do not infer that r fails from failure of uniqueness.

## Checks

Preserve the closed and open contexts, the argument X of k and all maps under binders. Distinguish h from applying r separately at every answer, and distinguish c (G u p) from p[N] z (s ∘ u). Do not replace G u p by a case analysis of p. Verify both orientations with different witnesses. Check the boundary i=0, generated data, all candidates, a genuinely strict split, source qualifications, internal reviews and fresh Lean replay. No novelty claim.
