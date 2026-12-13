# A child with a separate reader

13 December 2026 · 17-construct · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · branch `codex/tlca-17-construct` · base `3fa888a964d97bf3151cd00b9068cd540fd83d60`

## Route before formalization

Keep the [problem](../research/problem.md) and the answer E of [C021](../research/claims/C021.md). Try both open case equations. Even the successor equation alone must hold on distinct variables a, f, n. Test it first. A success at both equations would give the local P retraction by C021, then require a separate R implementation with both maps as in [C031](../research/claims/C031.md).

Use words W = ∀B.(B→B)→(B→B)→B→B, with nil and the two prefixes L and R. Put K(A) = ∀X.(X→A)→(X→W)→X→A and N = ∀A.A→K(A)→A. Put z[A] b k = b. Try

```text
s n[A] b k = k[N] (λx:N. x[A] b k) (λx:N. L (d n x)) n
```

where d:N→N→W is any closed program. The step receives the actual child, a live recursive call and a separately tagged reader. Try d n x = x[W] nil (ΛX.λr e y. R (r y)), decode a word w by w[N] id s z, and use the decoded child in the success branch. Compute on a variable and on successive numerals. A second family drops the live call and the tag. Give the package builder the full freedom of a closed p:∀X.(X→Q)→X→N and put s n = p[N] (d n) n for closed d:N→N→Q, with Q as in [C022](../research/claims/C022.md).

Test failure against arbitrary typed selectors. Use the existing two-tag soundness proof. Mask a family of children so they agree at the default tag. At the private tag let child i use k on the word Rⁱ nil, with an identity reader and a silent call. For the live version only respond if k already responds with the smallest tagged reader, the empty call and the empty child. In that event k cannot distinguish the full successors by emptiness. Otherwise the recursive call on either hidden child is silent. Check whether finitely many rows for the private slice of each separate reader on bottom and on its own child force two successors to pass the binary test. Distinguish the two inputs using a handler that recognizes the marker and just one word. Use open conversion and typing of h to derive the contradiction.

Check both directions of the gate argument, all default candidates and the need for a tag. The proof must not assume the whole word type has finitely many rows. Test an actual change of position type as a positive control. If a scheme fails, state the surviving scope and a precise gap.

## First result and next test

The marked version failed even without the zero law. Its proof gated a response on a handler accepting a lower bound. Removing L invalidates this argument, since a reader can be empty on empty inputs. Reversing the bound fixes it. Use the greatest masked input u and ask k on the greatest call, the reader evaluated at u, and u itself. Each test child responds when either this upper query responds or its own word is selected. If the query responds, both live calls agree on the selected children. Otherwise both successor responses are empty. A word read at u cannot certify two different lengths. The compiled [proof](../formal/FrontierResearch/PositiveEncoding/Live.lean) therefore excludes the whole live-call family without the tag and the independent [package family](../formal/FrontierResearch/PositiveEncoding/Reader.lean). Both proofs use only the successor requirement.

The worktree advanced by fast-forward to verified main `9922be9ac05b340ff8559b8bf552e9c704a7da6e` after #44 landed. No imported dependency of the new proof changed. Next try an arbitrary typed program that can use b, k, the call, the reader and the opaque child before returning through k. At the upper input test the actual successor. Give the outer answer the total relation at the private tag to compare different handlers' returned words. Falsify the proposed extension when the outermost call need not be k.
