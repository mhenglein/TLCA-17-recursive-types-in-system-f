# A step that observes a result

13 December 2026 · 17-T · base 04b15fd · proof outline · [issue 20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/20)

## Motivation and scope

Use the finite relation table of [A019](polar.md). Ask whether any finite T can support C : P(T) → T and R : ∀Y. G(Y) → T → Y with the open Mendler law if both programs use only the specified type arguments. The instance P(T) in the decoder of C002 might already break that restriction. It is not part of either original program.

Keep Y fresh and use variables x : P(T) and g : G(Y). Shift the types of C, R and T under Y. The programs have no free term variables. Use exactly

```text
R[Y] g (C x) =βη g[T] id_T (R[Y] g) x
```

where G(Y) = ∀X. (X → T) → (X → Y) → P(X) → Y. Instances written in this law are not additional restrictions on the programs.

## Test and argument

If a row v fails at T, follow the failed test down the spine. At each arrow keep a related argument row witnessing failure. At each binder keep the tag and relation chosen there. The final type variable maps to a relation Q in the finite table. Thus there is a tuple of semantic functions k taking every related input of type T to a Q-row but with k(v) failing Q. Implement the tuple by application to the stored arguments. The empty path uses identity. This works without a restriction on quantifiers inside argument types.

Choose an allowed tag B and a related term input b. Set the result variable's relation to Q. Give the open g the semantic value

```text
g [X] up rec p = k (up (p[B] b)).
```

The value respects the step type for every X in the table, because up maps X to T. It ignores rec and the tag X. When the codes C x are related, R applied to these steps must return a Q-row. Raw conversion holds for every assignment of closed values to g and x. Its right side returns k (x[B] b), since the map supplied to g is the identity, even if the full interpretation of T does not occur in the table. This gives a contradiction if x[B] b fails T. Thus the codes reflect the relation of P(T). The C015 iteration now gives infinitely many rows at T.

Check substitution and the two orders of indices, closure of all probe values, the final variable when bound or free, and arbitrary alternating spines. Confirm that the proof uses no assumption of a definable test function, no membership of T or P(T) in the table, and no uniqueness of term interpretations. The hypothesis is the actual open equation. A specialized rule for a single step would be weaker.
