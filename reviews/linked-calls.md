# Readback of the linked-call result

14 December 2026 · [Proof](../formal/FrontierResearch/LinkedCalls/Result.lean) · [Account](../notes/linked-calls.md) · [Checks](../results/linked-calls/checks.md)

## Scope and quantifiers

Two independent read-only reviews covered the seven core modules at
`10a142fbadb7cfcf3a2ece05f8d7c374a7490a78`. The second reader also
checked the three controls added at `4e6a288`. The proof and controls
were unchanged in the verification checkout. No reader found a local
soundness error.

* The [marker](../formal/FrontierResearch/LinkedCalls/Marker.lean) is
  preserved only when the final variable is bound inside the operand.
  [Apply](../formal/FrontierResearch/LinkedCalls/Apply.lean) invokes
  that fact exactly in the unsafe branch that excludes external matches.
  At safe binders it recovers the original candidate by intersecting
  two enlargements. At a variable hitting a private label, the direction
  of monotonicity requires the negative sign condition.
* The [policy](../formal/FrontierResearch/LinkedCalls/Policy.lean)
  uses the fresh label at the final binder. Under the private policy
  only the total candidate is possible there. In the main policy the
  bottom-only candidate rejects the same graph. The exact-cut argument
  needs inclusion on closed members only. All marker graphs are closed.
* [Path](../formal/FrontierResearch/LinkedCalls/Path.lean) and
  [Failure](../formal/FrontierResearch/LinkedCalls/Failure.lean)
  fix one assignment and function path outside the universal width
  bound. Increasing this bound forces infinitely many distinct test
  labels. It gives no lower bound on the number of steps in the path.
  All three success or failure assertions for one private test use
  the same label.
* The full witness in `required` needs rigidity. In `necessary` the
  two escape cases remain explicit. In `convertible` the syntactic
  consequence is projected after transporting the open law. The
  constructor representative needs a Form derivation. No conversion
  invariance of individual sites or general normalization theorem is
  assumed. The input exception uses the oldest variable at bottom.
* The [source equation](../sources/diagonal.md) includes identity and
  the actual recursive call. Raw conversion is checked at typed
  endpoints. The theorem permits an independent constructor input
  and an arbitrary step body. The source specialization is one use.
  The graph experiment supplies no converse to syntax.

## Attempted falsification

* [Separate](../formal/FrontierResearch/LinkedCalls/Separate.lean)
  satisfies both older conditions at a typed iterator in Form but fails
  the new one. The exclusion is for its specific constructor.
* In [Mixed](../formal/FrontierResearch/LinkedCalls/Mixed.lean), one
  semantic record tests all fresh labels. This equality of graph values
  is distinct from a source computation. The lookup in the supplied
  field works for every marker at this type. The proof does not
  establish resistance to other test families.
* [Control](../formal/FrontierResearch/LinkedCalls/Control.lean)
  verifies the η expansion, the iterator law, a semantic path, and
  absence of a second carrier match in a later argument. Its full-law
  exclusion comes independently from `Joins.mixed`. Requiring
  a second match on the basis of the first witness alone would be false.

The main unresolved question is whether the full equation forces
a stronger observation of the child than the one detected here.
