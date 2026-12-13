# Review of the recursive observation and reading

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/36) · [proof 283bd6c](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/283bd6cece5ee719b14b4f55b0b40ed7a873ad2a) · [checks](../results/interaction.md)

## First reader

A fresh reader used [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf) and the [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/16c2a590cd00712be5ff7ba2929eb71906632008/output/pdf/one-test.pdf#page=39) without opening Lean. The reader recovered the types, the recurrence and the numeral equations. The main objection was to the phrase testing t at K(N) with candidate U. The closed N and an arbitrary candidate for a variable are different. The raw interpretations of the two applications agree because both tags are empty.

Section 41 now specifies the test at K with its free variable assigned U. It tests p and m separately at that candidate and explains why the raw result is exactly m[N] t. The reader also requested the fresh variables in the rule, the reason arbitrary raw substitutions are legal, the two colliding raw values, inclusion of depth zero, a precise spare position and the scope of the inequality notation. Sections 39-41 now spell these out. The [formal candidate argument](../formal/FrontierResearch/Interaction/Closed.lean) already uses the two tests separately.

On re-reading the revision the reader found the major objections addressed. The final wording also adopts the remaining suggestions on p at the same tag, numbering both sorts of arguments and the last substitution into the inequality. The integrator checked those edits against the proof.

## Independent definition and proof reader

A separate agent checked the [1987 and 1999 rules](../sources/interaction.md), eight public statements and the definitions at 283bd6c. The generic recursion type at G is definitionally the Scott recursor type. The rule uses the open equation and both closed programs. The reader checked the accessibility contradiction without any shape assumption and the specialization to the one Scott computation. The constant split is a control for the generic statement. It has type I→I, so is no example of the Scott premise.

The reader found no defect. In particular the two inverse orientations agree with the statements. The collision on the first type argument only uses that the proposed inverse has a closed typing. Failure of the other direction covers all depths and all extra assumptions. The two distinct maps preserve c. The source requires no uniqueness. Both reviews are internal. Neither reader ran the formal build.

## Disagreement and tests

One exploratory reader computed the recurrence for w and noted how recovering a variable of M would transfer a predecessor. In fact the collision already rules this out. A second reader suggested building an input to the reading by

```text
q p = ΛA.λk:K(A). k[N] id_N p .
```

Even at p:G(N), k[N] requires N→A. The identity at N would require the closed N to equal the fresh A. See [wrongId](../formal/FrontierResearch/Interaction/Control.lean), also checked by the independent definition reader. The actual h uses the recursive function on an argument of X and runs the resulting iterator at A. It makes no use of such an identity. The stronger claim that any typed q could give a (q p) = c p is refuted at depth one in [C030](../research/claims/C030.md). Different observation programs need not satisfy the displayed recurrence. The result for every m applies to them whenever the reading remains fixed.
