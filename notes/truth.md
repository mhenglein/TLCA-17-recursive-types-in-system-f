# A necessary condition before testing conversion

13 December 2026 · 17-M · base fd43d5e · ordinary argument

Interpret each type variable as a proposition, each arrow as implication and each universal as quantification over propositions. This familiar logical interpretation is used only for typing. In Lean, Prop itself is impredicative. The interpretation of an arbitrary instance is an admissible proposition. Check substitution under each binder and prove the typing lemma by induction.

P(X) means ∀B. B → X. It implies X by taking B true, and follows from X by ignoring the input. Interpret the result variable of R by false. A Mendler step is available at that interpretation. Given any X, ignore X → T and apply the recursive call X → false to the proof of X supplied by P(X). Therefore the type of R implies T → false. This argument needs no equality of programs and no assumption that polymorphic arguments behave parametrically.

In contrast ∀A. ((P(A → A) → A) → A) is true. The identity gives A → A, hence P(A → A), which suffices to apply the callback. Thus it cannot carry the required R even though composition defeats the previous support lemma. For every n the type ∀A. ((Pⁿ(A) → A) → A) is false, by taking A false and using Pⁿ(A) → A. Hence the logical test alone does not replace the conversion results.
