# Can any constructor work at the package over J?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712964684) · Base ef206d062a3819855dc3fea48b21b04c29cca3f3 · [Problem](../research/problem.md) · [Earlier result](earlier-choice.md)

## Route before implementation

Use [H](../research/claims/C100.md), [F](../research/claims/C125.md)
and N(S) = ∀Y.(∀X.(X→S)→H(X)→Y)→Y. Try to exclude both H(N(S)) ≤ N(S)
and F(N(S)) ≤ N(S) on a free variable without restrictions on
either program. First take S = J, the C124 Church iterator. Check M,
the Mendler iterator, separately. Seek an implication for general T.

1. On the C124 star keep the base answer at 0 and all single tips at
   3. At 1 and 2 offer the empty and total predicates. In one test
   also offer one selected tip at 1. In another offer that tip at 2.
   Require every persistent assignment at empty labels. At any
   enabled label and tip a single choice must cover all tokens there.
2. Try to prove H(X) at any fixed X cannot gain a success on adding
   the option. An inner handler may have to examine an extra choice.
   At the root it should be enough to use the empty choice because
   any payload P expecting a single selected tip would need it on
   every tip. At individual tips use the matching constant choice.
   Recheck nested arrow domains at different worlds. Transfer to J
   and arbitrary compositions where the variance permits it.
3. Take a token at S failing at the root but passing at every tip.
   In a package request ask for 1, send one X argument to this S
   token, and demand H(X) testing existence of a tip at which X
   accepts a given token. Then only the new choice should work.
   Use two such requests with labels 1 and 2 at answer 0. Seek
   a guarded token passing both extended policies and failing
   the original one. Check what happens at M itself.
4. Lift a rigid token through an H or F layer with empty outer
   demand. Follow [C126](../research/claims/C126.md) to force an
   empty result path and the same prices and tests. At N(S) with
   such a path prove exactly one request by varying the outer Y
   prices. Although that request quantifies over X, Y is used only
   for its result. Pick one of the two policies which adds no new
   option at that X demand, treating an empty demand separately.
   Prove that success on that side implies success on the base.
5. Check the actual splits and implications from the full laws.
   Review counterexamples, independence of guards, costs and empty
   permissions. Audit declarations, run clean Lean and fresh kernel
   replay, repository checks, reproduction and combined imports
   before pushing the verified milestone. Shared files remain with
   the coordinator.
