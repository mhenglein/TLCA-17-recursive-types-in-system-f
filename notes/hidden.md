# Hiding the child type of a Mendler iterator

13 December 2026 · 17-AI · [issue 35](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/35) · main 22642dc0f7f1e5e435b7e458347df27c3dd5f2e2 · codex/tlca-17-hidden

## Plan before implementation

First check an arbitrary type expression F(X) with X its only possible free variable, no inner fixed point. Put

```text
K(A) = ∀X.(X→A)→F(X)→A      M = ∀A.K(A)→A
C p  = ΛA.λk:K(A).k[M] (λt:M.t[A] k) p
```

The iterator u[A] k supplies C with the needed computation on a variable. Even a raw inverse is easy. Choose as step the untyped projection on p. A raw recursive program should also be possible by passing the identity from X to M, using that the step always receives X=M on a constructor. That is an invalid typing judgment. Verify the exact conversions and check the type mismatch.

Assume a closed j:∀X.X→F(X). Put s t = C(j[M] t). Test the stronger negative statement that no typed predecessor p:M→M satisfies p(s t) =βη t. It needs no typed left inverse of j. If in addition j[M] has a typed left inverse, this excludes every decoder of C at F(M). Test j at the identity, P and G. For G the default input to the left inverse is C applied to the first injection. Test the case with F(X)=X carefully. There the identity on M is another constructor with a decoder.

## Binary argument

Use the two-place logical relation with both type tags bottom. Every binary candidate containing the pair (bottom,bottom) is allowed. Let x be the principal value for token 1, which on a tag and k returns greatest if k contains ground, and bottom otherwise. Compare x to bottom. At M the pair fails. Take equality at the outer variable and feed the greatest value on both sides as k. It satisfies the step test since every answer is greatest on both sides. But just one child gives a nonempty answer.

Compare s x and s bottom at M. Choose any answer relation Q and related steps k,l. When k contains ground, k is greatest. Run k and l at X with the bottom-only relation. Both recursive functions are strict in a bottom input and the j-images on bottom inputs are related. On the left replacing j bottom with j x does not affect k's result. When k lacks ground, choose the relation at X consisting of (bottom,bottom) and (x,bottom). The two recursive functions land in Q even on the extra pair since x responds with bottom. At either choice, j preserves the selected relation at the tag for M by typing. The carrier test is universal in Q. Typed predecessor and raw soundness would reflect this comparison back to the two children. This is impossible.

Check type and term substitution under fresh binders. The relation at the inner X need not be the interpretation of M itself. Since the arrow parameters are related in separate term environments, keep track of ξ, σ and both argument stacks. Verify a closed pair of terms contrasting raw and typed inverses, any dependencies on the shape of F, and determine if the argument narrows the general question. Do not assume every constructor takes this form. Compare earlier controls, check source, paper and proofs independently, verify checks, links and remote.
