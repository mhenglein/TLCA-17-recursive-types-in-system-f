# Combining whole child calls at several types

14 December 2026 · 17-AV · [Issue 87](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/87) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/aed6885ae65cba302836cd6b68480d6368b29bf8)

**In progress.** Can we replace a (n[D] m) in the [fixed constructor](all-predicates.md#setting) by a combination of whole child calls? We have checked the examples, two local lemmas and a conditional step. There is no claim yet that the larger class fails the full law.

## Terms

Keep the entire surrounding term and ΓD. Before reduction, build an expression from typed leaves by term application. An outside leaf omits the free child n and does not apply a term to the literal type argument N, even under a binder. A call leaf has the form n[E] u for any well-formed type E in this context and arbitrary typed u:H E. The restrictions on outside leaves do not apply within u. Use any resulting expression of type A for the request.

[Expression](../formal/FrontierResearch/CombinedCalls/Expression.lean) defines this grammar as `Expr`. It checks the original case, zero calls, a repeated D call, two calls at different types and an arrow instance. The grammar is on the source tree. It does not require a normal form.

## Two calls under one operation

Consider

    combine = λx:D.λy:Z. a (l' (ΛT.λ_:T.x) (λ_:K D.b ((p[Z] y)[A] h)))
    atD = n[D] (λ_:Q D.b ((p[Z] z)[A] h))
    atZ = n[Z] (λ_:Q Z.z)
    body = combine atD atZ.

Here p[Z] y : N. Contracting the two outer applications puts atD under the new type and term binders of the first argument of l'. It puts atZ inside the second argument. Both subterms survive. [Control](../formal/FrontierResearch/CombinedCalls/Control.lean) proves conversion to this expansion, and checks the original open recovery and iteration equations. It also checks an inhabitant of the full recursor type. Those equations do not imply that the two subterms are both evaluated.

## Local steps

When Z is the selected variable, [singleZ](../formal/FrontierResearch/CombinedCalls/Later.lean) rules out a copy of the one-tag reader. Assume the lower environment passes, n and p are bottom, and the named predicate of Z is an arrow into trees with tag at least 2. Change the ordinary test of Z to All while keeping the named predicate in the extra test. Only z has a type mentioning Z. This time the ordinary input premises suffice at l'. The unchanged iterator at B transfers by the intersection lemma. Now apply the same signal package as in the [one-tag proof](all-predicates.md#why-a-copy-is-impossible). D can have the very same tag. No new hypothesis on a is needed at Z.

[Outside](../formal/FrontierResearch/CombinedCalls/Outside.lean) proves the upper test for each outside leaf given all upper slots except n, both lower tests, and the stated assignments. Carry the missing slot through term binders. At a type application reuse the stored choices for a variable. A compound has tag zero and, by rigidity, its structural instance cannot be N unless it was literally N. Thus the proof need not already know that the constructor output passes at N.

[assemble](../formal/FrontierResearch/CombinedCalls/Expression.lean) uses these outside leaves and the upper application rule. It requires **one fixed environment** passing every call leaf, with the same probe in the child slot if that slot is nonbottom. This condition remains to be supplied.

## Next test

Choose a tag greater than 1 and above the tags of A and B and the agreement bound at A. A compound misses at tag zero. For a hit at D extract the total map from the special row and use the earlier single-reader lemma. For a hit at Z use singleZ. Test simultaneous hits before applying assemble. Then check the actual view, passage of the entire output and the open step. Do not appeal to general upper typing until passage of the output has been proved.

The focused Lean checks on this branch use Lean 4.33.1 and one worker. They are separate from the public main audit. A larger result here would still leave other constructors and representations open.
