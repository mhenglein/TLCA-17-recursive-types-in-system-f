# Two attacks on the guarded cast

13 December 2026 · [issue 24](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/24) · 17-X · [definitions and calculations](../notes/cast.md)

Two independent reasoning attempts were read-only. Both initially proposed proofs of separation. Neither proposal passed review.

## Set interpretation

The first proposed full function spaces, impredicative products and a distinguished point at every type. The integrator raised Cantor's diagonal argument at ∀A.A. The reviewer withdrew that model. It would even validate the unguarded contraction, contradicted by the explicit loop.

On reconsideration the reviewer proposed adapting the loop via a helper J:∀X.X→T that becomes the identity at T. Obtaining such a J by pure conversion was unresolved in the proposal. The integrator's unary argument rules out this particular repair even when J also receives X→Y and P(X), with Y fresh for T. The argument uses fundamental typing in the original calculus with free variables, so it does not cover conversions using d.

## Reducibility

The second proposed a normalization argument. At syntactic type T the root reduct of d[T] id_T w is w, which is computable at T. But the required predicate is the one assigned to the bound X at the same syntactic type. It need not be the interpretation of T. Computability of the identity from X to T only gives inclusion in one direction.

The proposed proof also predicted normalization for the variant ignoring j. Substitution in the explicit examples in the note refutes this prediction. That settles the proposed inference. It does not settle the guarded case.

## Limits

The integrator checked the types of the source-law substitution and both loops directly. No Lean changes, global confluence result or verified normalization of the extension. The only restriction on the helper is ordinary conversion and its displayed interface in the note. The auxiliary cast is not a permitted operation in a proposed answer to Problem 17.
