# Review of the hidden child test

13 December 2026 · [issue 35](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/35) · [proof 1726d10](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1726d10cb6ccb60b0f28dd03fb6338c878ee58ea) · [checks](../results/hidden.md)

## First reader

A fresh agent read the [original](https://tlca.di.unito.it/opltlca/problem17.pdf), problem, state and [manuscript](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/37d3a116f54137d05030cf1a623b0b7676435642/output/pdf/one-test.pdf#page=37) without opening any Lean, proof notes or reviews. The reader reconstructed both parts of the comparison. Equality at A and the two greatest steps distinguish the children. For the successors one can add the pair of distinct children at the hidden type only when the left step does not contain the ground token. Otherwise the smaller relation suffices since the greatest step ignores every argument. At the tag for M, j preserves both choices.

The reader confirmed the revised projection and bottom test on page 37. Page 38 now specifies membership of the step pair in the relation, why the ground token suffices, the equal outputs on the left and why the alternate identity constructor fails the required iteration law. These are clarifications to the same proof.

## Independent definition and proof reader

A second fresh agent checked the problem against the formulas and definitions. The reader confirmed the iteration computation and its converse by η, the type and inverse of the right injection, the use of arbitrary choices of the hidden relation, and the role of the open equation. The raw inverse has no typing requirement. The [typed obstruction](../formal/FrontierResearch/Hidden/Bound.lean) uses the typing of the predecessor and j. The additional inverse of j at M is needed to apply this obstruction to an arbitrary decoder. No parametric equality enters conversion.

The reader distinguished the two failed type checks below and agreed that this result leaves other implementations open. The missing registry, index and review at the time of inspection were pending integration. Neither reader ran builds. The integrator checked the final wording and the [separate clean replay](../results/hidden.md). These are internal reviews.

## Disagreements and direct tests

One earlier exploratory reader proposed C (j[M] m) =βη m at the Scott operator, hence a predecessor given by the identity. At a fresh A and k the left side actually gives

```text
k[M] (λt:M.t[A] k) (ΛB.λa:B.λf:M→B.f m).
```

It gives the greatest result at a greatest k, even on m = bottom. The other side on these inputs gives bottom. Both fresh readers independently confirmed the separation. The injection in [Scott](../formal/FrontierResearch/Scott/) is already specialized. The first example below converts between the two presentations and checks the objection at exactly that injection. The same exploratory reader pointed to a higher-order conjecture. Its [source](../sources/hidden.md) is Abel and Matthes, CSL 2004, p. 10, distinct from the three-author iterator paper. The Scott calculation needs no mutual-retraction conjecture.

Another exploratory reader associated the failed identity judgment with the projection. The projection actually returns G(X) where G(M) is required. It is the attempted recursor that supplies X→X where X→M is needed. The last two checks concern those separate terms.

All three examples passed. After the project build, save the following block as a fresh file outside the checkout and run `lake env lean /path/to/TLCA-17-hidden-dissent.lean` from `formal`. The checked input with a final newline has SHA-256 `d0ea4f9c4fb68a6b96ee90a2bc91d5c11aa0a272b22686ad6ed1a8bc2195fe88`.

```lean
import FrontierResearch
open F17 F17.Hidden F17.Tm

-- The term in the objection uses the already specialized injection.
example : ¬ Conv (app (wrap g) (app (Scott.inSucc (M g)) (var 0))) (var 0) := by
  intro eqn
  have e : Conv (inst right (M g)) (Scott.inSucc (M g)) := by
    apply Conv.trans (Conv.betaTy _ _)
    simp [Tower.Option.right,Tm.putTy,Ty.put,Stream.liftClosed (good gOk),Scott.inSucc]
    exact .refl
  apply FrontierResearch.hidden_predecessor rightHas (Tower.idHas (good gOk))
  apply Conv.trans (Conv.beta _ _ _)
  exact (Conv.app .refl (.app e .refl)).trans eqn

-- The projection and the attempted recursor have distinct typing obligations.
example : ¬ Has 0 [] (project g) (.arr (M g) (Scott.G (M g))) :=
  (FrontierResearch.hidden_decoder gOk rightHas rightSplit).2.2

example : ¬ Has 2 [g, .arr (.var 0) (.var 1)]
    (Tower.unitFn (.var 0)) (.arr (.var 0) (M g)) :=
  (FrontierResearch.hidden_raw gOk).2.2 _ _
```

The proposed identity equation is refuted. No remaining objection to the limited statement of [C029](../research/claims/C029.md) was reported.
