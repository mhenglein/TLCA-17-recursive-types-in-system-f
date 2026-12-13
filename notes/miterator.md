# Count the tests on a Mendler iterator step

13 December 2026 · [issue 25](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/25) · A025 · session 17-Y · main c0672d7 · proof outline

## Question

Write P(U) = ∀B.B→U, with B fresh. A natural carrier for a Mendler iterator at P is

```text
M = ∀A. (∀X.(X→A)→P(X)→A)→A .
C p [A] k = k[M] (λt:M. t[A] k) p .
```

Applying C p to A and k gives the recursive call and p exactly. The extra map X→M required in [Mendler's rule](../sources/mendler.md) is missing. Could other maps at this very type solve even [the necessary embedding](../research/claims/C002.md)?

More generally take T = ∀A.U with U ending at A. Mark U positive. Include variables, arrows (reverse sign on the domain) and P preserving the sign. At a negative position also allow

```text
∀X. (X→B) → V
```

with X fresh for B and with every occurrence of X in V negative as measured from V. Use the same rules in B (positive) and V (negative). In particular V can be F(X)→A for any positive F built from arrows, variables and P. Use unrestricted type applications in both maps. Aim to rule out all term-closed C:P(T)→T, D:T→P(T) satisfying D(C x)=x by open βη. This concerns the original operator P even when F varies inside T.

## Route

Use [the four-place policy](fibre.md) and [finite rows with extra parameters](../formal/FrontierResearch/Rectangles/Rows.lean). In the full test at tag 0, a variable can have any candidate K, a predicate on four values containing the bottom tuple. At tags 1 and 2 use total. At tag 3 allow total and comparison of the first two bits. The baseline omits the bit option at 3. Both policies support unrestricted instantiation. P tests all tuples of closed inputs since each tag has the total candidate.

1. At the displayed binder first test tag 0. Supply closed functions r for X→B. They must give related results on bottom. If so the largest possible K **on closed tuples** is the inverse image of the B relation along r. In the other direction any K that makes r pass is contained there on closed tuples. Negative variance in V means that requiring V at the largest K suffices. Prove the variance on closed arguments. Nonclosed values at the top cause no problem in negative position, since any test that reaches X must cross a domain.
2. Interpret every outer variable by a binary relation with finitely many rows, allowing independent parameters on the two sides, and ignoring the last two coordinates. For the inverse image bundle r on each side with that side's parameter. This is still a finite set of row predicates because it is a pullback of the B test. Make it a candidate even for a failing pair r by always including pairs of bottom values. Use the inverse image only if the bottom test passed. Check that the ignored coordinates really are immaterial.
3. Use induction on V with these parameters. Quantifying over the two independently chosen closed functions preserves finiteness. At the other tags only a fixed finite list is needed. At P the argument tuple is independent, and the same finite intersection argument applies. At arrows use the existing uniform arrow lemma.
4. Transfer tests from baseline to full at positive positions and in reverse at negative positions. At the new binder the reverse direction only needs old tests. The direction is essential. Use the mask at tag 3 from C013 to isolate the one additional finite test. Apply the existing infinite sequence construction to contradict the bound.
5. Verify the actual iterator, an operator positive under two arrow domains, negative X and the other sign of the binder. Compare [the Church numeral](../research/claims/C018.md). A binder with X on both sides of multiple functions can require closure under iteration. Do not infer that replacing K by a single inverse image works there.
