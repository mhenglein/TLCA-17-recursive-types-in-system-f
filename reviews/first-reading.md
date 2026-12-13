# Independent readings · 13 December 2026

## Mathematical reconstruction

The first reader started with Problem 17 and the two-page note at 66dbfa7 before opening Lean. The reader checked Geuvers Definition 5.3 and reconstructed the specialization to the predecessor, both η contractions, the reverse embedding, cancellation and the untyped substitution. The reader found no need for a value of T.

The reader requested the exact positive scheme in the theorem, impredicative instantiation, a written identity substitution and a clearer distinction between an answer for one operator and a universal answer. Revision f90366b addresses these. The first reading covers the original two pages only. Pages 3–4 are a separate argument.

## Formal inspection

A different reader checked f90366b. They found no index, orientation, instantiation or erasure error. They noted that the self-retraction theorem assumed the embedding, the formal recursor step was missing at that revision, and the controls did not cover it. They also distinguished raw conversion from a typed equality judgment. The separate Mendler module addresses the step. The proof guide records the relation's precise scope.

The negative claim uses raw βη conversion with typing imposed on the endpoints. Any derivation built from the same equations with typing constraints forgets to this congruence. We have not formalized a second syntax of typed conversions or a theorem of subject reduction. Neither is used to infer an object-language equation from a semantic equality.

The reviewers requested caution about the 1999 source. We retain the access limitation and cite Geuvers for the computation rule. No review established historical priority.
