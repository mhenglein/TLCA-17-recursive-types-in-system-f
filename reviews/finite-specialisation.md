# Reader and schedule review

13 December 2026, #62, proof revision 4874bcf.

An independent read-only code reviewer inspected Check and Reader against
SystemF. No defect found. The checker proves Has directly, both flags use
the same carrier in both directions, and the variable is open. The proof
expands arrow arguments as well as results. Both sorts of η are justified
by the existing constructors. This checks conversion, not normalization
or a finite interpretation. See the [axiom and replay record](../results/finite-specialisation/README.md).

Author cross-check of the other conclusions. The finite enumeration
in noPair needs coverage and no duplicates. The additional point is
outside the fixed row by the first projection. Row injectivity uses
the second. The obstruction theorem needs recovery only on the selected
inputs. noSchedule assumes the edge for each retained entry. The proof
of that premise for direct projection comes from the first head call
and is outside Lean. In particular a single trace is not an infinite
reduction. Separation uses FiniteSelectors.noRule with unconstrained
constructor input and step body. Algebra.Law really passes the recursive
call and an identity cast to the open step. The two-map equation alone
does not supply this call.
