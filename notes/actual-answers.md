# The actual recursive call when the step is hidden

14 December 2026 · 17-AV · [Issue 91](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/91) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/10098f33a5a82b5e0cceaa2ee8be7b2632cfa3f9)

**Conditional theorem.** Put P X = ∀Z.Z→X and Sel = ∀X.P X→X. At any System F type T suppose C:P T→T and R are closed in term variables, with R at the [full recursor type](../formal/FrontierResearch/Mendler.lean). Assume the [open law](../formal/FrontierResearch/Algebra/Law.lean)

    R[Y] g (C p) =βη g[T] id (R[Y] g) p

for fresh Y,g,p. Write H = R[Y] g. For every m:(Sel→Y)→Y in x:T,p:P T and any auxiliary context, with g fresh for m,

    m (λu:Sel. H (u[T] p)) ≠βη H x.

Thus even the particular function H of a putative solution cannot be reconstructed at a fresh input from all the selected answers at p alone. The [earlier obstruction](selected-answers.md) assumes an arbitrary fresh function. One cannot substitute H into a nonconversion to obtain this theorem. [Lean proof](../formal/FrontierResearch/ActualAnswers/Actual.lean) · [Typing](../formal/FrontierResearch/ActualAnswers/Typing.lean)

## Two values of the same call

Use the one-tag [interpretation of selected children](selected-calls.md#why-no-selector-can-choose-a-fresh-variable). Write ⊥ for the empty graph. For a type U write τ(U) for its [test token](../formal/FrontierResearch/Tags/Witness.lean) and [a] for the principal graph of a token a. Let d count the universal binders on the result path of T, following codomains at arrows. Weakening the free type variables does not change d. The point w = [τ(P T)] passes P T in the one-tag world. Its outermost token requires token d in the type argument. At tag zero this requirement fails. At tag i = d+1 it succeeds, and w applied to this tag and ⊥ returns the nonempty point of the weakened T.

Choose for g the [observation step](../formal/FrontierResearch/Algebra/Step.lean) with identity output map, tag i and input ⊥. It takes the first map f and payload q and returns f applied to q observed at i and ⊥. It ignores the recursive argument. All its graph operations are closed. The [conversion theorem](../formal/FrontierResearch/Tags/Conversion.lean) permits this step even though its observation uses a tag outside the world used to test typing. The [law calculation](../formal/FrontierResearch/Algebra/Law.lean) gives, for every closed graph v,

    H (C v) = v (code i) ⊥

as an equality of graph interpretations. The [environment lemma](../formal/FrontierResearch/ActualAnswers/Observation.lean) ensures the same value of H at every v because R has no free term variables. With v = ⊥ the answer is ⊥. Since ⊥ is included in C ⊥, monotonicity yields H ⊥ = ⊥. With v = w the answer is nonbottom. Moreover C w passes at T by the typing of C. These are separate tests of the same open law.

## Why the proposed program cannot work

Assign {⊥} at Y and the total predicate at every original free type variable. Set x = C w, p = ⊥ and supply ⊥ for each auxiliary term variable. All these values pass. For any passing selector u, its test at tag zero with predicate {⊥} gives u[T] p = ⊥. Hence H (u[T] p) = ⊥. The function of selected answers passes Sel→Y. Typing m forces its result to be ⊥. But H x is nonbottom, contradicting conversion. We did not apply the typing lemma to the observation step or assume that its graph is definable.

## Where the argument stops

If g is available, λa:Sel→Y. R[Y] g x ignores the selected answers and succeeds. No full law is needed for this observation. If the target is the diagonal child p[P T] p, a program can simply ask for it. The [controls](../formal/FrontierResearch/ActualAnswers/Controls.lean) verify both cases at an inhabited recursor type with a term known to fail the full law. They supply no example satisfying the theorem's full-law hypothesis.

A general program may retain g or pass it on through another argument. Nothing here forces a full solution to reconstruct the call from selected answers alone. This leaves the [original problem](../research/problem.md) open.
