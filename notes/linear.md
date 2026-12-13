# One use of a value can sit under many independent type arguments

13 December 2026 · session 17-N · base f803538 · exploratory note

Take P(X) = ∀B. B → X. An exact accounting of uses would have to distinguish uses of the input from calls to other variables. The following typed control illustrates the difference.

Fix any type A, for instance P(T). Put H = P(A) → A and K = P(A → A). For n = 2 consider these maps from A to H → K → A and back.

```text
C₂ x h p = h (ΛB. λb:B. h (ΛF. λf:F. p[B] b (p[F] f x)))
D y      = y (λq:P(A). q[I] id) (ΛB. λb:B. λa:A. a)
```

Here I = ∀X. X → X and id is the polymorphic identity. Both calls to h take an argument of type P(A). The term p[B] b has type A → A, as does p[F] f. There is one occurrence of x. The maps have no auxiliary free term variables. D(C₂ x) reduces by β to x. In particular this holds for open x.

For arbitrary n, nest n calls to h. Bind a fresh type Bᵢ and a variable bᵢ of that type in the argument to each call. At the innermost position, compose the n functions p[Bᵢ] bᵢ in the order of the binders, applied to x. For n = 0 use x. This has the same type for every n, again with one x. Substituting D's first argument for h removes the calls from outside in, replacing every Bᵢ,bᵢ by I,id. Its second argument then removes every endomorphism. No η step is needed.

In this control the encoder has unboundedly many independent binding sites across the family, while the decoder collapses them all to the same instance. This distinction matters. The example does **not** exhibit a successful composite that must transmit n different tags. Nor is H → K → A the required T when A = P(T).

## What would still need proof

In a resource interpretation one might try to count observations by finite multisets. Even assuming the composite identity uses its input exactly once, a demand on a different variable can have arbitrary multiplicity. The [composition control](../research/claims/C010.md) shows why retaining one tag per such call gives no uniform bound for arbitrary semantic callbacks. It uses the ordinary model, so it does not directly refute a theorem for an exact multiset model.

To get a contradiction one still needs an invariant that ties the tags of the unique marked input to the intermediate type and survives both kinds of substitution and η. Neither syntactic occurrence counting nor the pointwise finite-dependence lemma supplies this. This route was set aside. A finite number of distinct observations on the encoded values would be sufficient even if the number of calls is unbounded.
