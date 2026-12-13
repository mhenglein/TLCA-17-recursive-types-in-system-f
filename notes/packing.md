# Reusing a binder to read arbitrary finite words

13 December 2026 · [issue 33](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/33) · A033 · 17-AG · codex/tlca-17-packing · main 81c998deae54d9c0382dbdb2c66ecbd30b845de2

## Question before formalization

After Proposition 5.3 on [p. 15](https://arxiv.org/pdf/cs/0212005#page=15), Régnier and Urzyczyn ask about injection of bound variables for retractions. Test the literal reading as distinct quantifiers, renamed apart over the two syntax trees. Seek closed combinators, no auxiliary variables, unrestricted instantiation and term and type βη on the variable of the source type. No claim about a priority date or about the two numbered conjectures below that paragraph.

## Construction

For any closed R put W₀ = R, Wₘ₊₁ = P(Wₘ), P(X) = ∀B.B→X. Keep **one** type fixed for every m. Write N for ordinary Church numerals, E = P(R)→R, S = N→E and U = S→R. With a sequence s:S, use tail s n = s (next n). Define cons a s n by iterating on a pair of type E and N, starting at (a,zero) and replacing (v,i) by (s i,next i). Use a continuation to return its first component. This gives cons a s zero = a and cons a s (next i) = s i for each actual numeral i and arbitrary open inputs a,s.

For m=0 encode r by λs.r and decode u by u (λn.λp.p[I] id), where I = ∀X.X→X. For the step use the following terms.

```text
enc (m+1) x s = s zero (ΛB.λb. enc m (x[B] b) (tail s))
dec (m+1) y   = ΛB.λb. dec m (λs. y (cons (λp.p[B] b) s))
```

Plan to prove by induction on m that enc m x s is unchanged if we replace s by a sequence agreeing on all numerals. Keep agreement under the extra term and type binders of the recursive call. This is a congruence for those particular expressions. Agreement on all numerals does not imply equality of sequences. Apply the zero law after decoding to expose the first argument of x, and use exactly this congruence to replace tail (cons a s) by s under enc m. Apply the induction hypothesis on the open input x[B] b and both eta rules.

## Falsification

Count every quantifier, including those in domains. Test R = ∀X.X and the inhabited I, instantiate the first strictly larger count and check that nonempty terms exist at both ends in the latter case. Verify that all the fresh binders occur, including the repeated copies inside R. Check whether this reading matches the terminology of the original paper and compare with its Example 5.1. Try to use the same selector at an arbitrary variable, in particular for the continuation U itself. The [Church successor obstruction](../formal/FrontierResearch/Stream/Church.lean) forbids that general case at R = ∀X.X. Check the exact failure. Do not identify this test with the embedding of P(U) into U.

Require fresh source, paper and definition checks. Verify typing, raw conversion, both boundaries, exact axiom lists, kernel replay and a fresh clone. Check rendered pages, local links, the registry, clean reproduction and remote hashes.
