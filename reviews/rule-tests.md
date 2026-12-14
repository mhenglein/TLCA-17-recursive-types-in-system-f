# Readback of induction and external values

14 December 2026 · [Account](../notes/rule-tests.md) · [Checks](../results/rule-tests/checks.md)

Two independent read-only reviews covered the nine new proof modules
at `e6523cf66dc620ec3b15508b91bef8783cec2b9b`. The checked revision
adds only audit files. The first reader checked the encoding, the two
directions of induction and the limit theorem. The second checked the
general image argument, hidden data, the iterator and the separation.

## Scope

* [Messages](../formal/FrontierResearch/RuleTests/Messages.lean)
  and [Rules](../formal/FrontierResearch/RuleTests/Rules.lean) allow a
  rule with any sets of children and external values, including empty
  sets. The quantifiers ignore nonclosed values. A header cannot be a
  child message, a value message or bottom. The proof needs no decoding
  of an arbitrary candidate by a System F term.
* In [States](../formal/FrontierResearch/RuleTests/States.lean) a single
  graph is fixed before choosing the table. The recovery graph reads the
  actual recursive step. The equality on closed states implies no
  preservation of type membership by recovery.
* An early read before [Induction](../formal/FrontierResearch/RuleTests/Induction.lean)
  correctly left the reverse direction open. It would be invalid to infer
  this direction from recovery. Instead take the family of all payloads
  from closed states outside one proposed stable set L. The selected
  state need not be the original state. The candidate at N avoids every
  encoded state outside L by the recursive call, and lies inside J by the
  identity. It is separate from the rule candidate at b. This is enough
  for both premise checks. No fairness or finite branching is needed.
* [Operators](../formal/FrontierResearch/RuleTests/Operators.lean)
  quantifies over operators monotone on closed inputs in both arguments.
  The self rule changes no stable set. The increasing union constructs the
  graph. Its membership can differ from that of every finite approximant.
  For a constant operator the selected subset is arbitrary, but changing
  it changes the policy. A diagonal choosing the complement of the
  resulting carrier would need a new argument.
* [Image](../formal/FrontierResearch/RuleTests/Image.lean) uses the
  actual open conversion in `ExactStep.equation`. Substitution at index
  zero and weakening at one use the correct assignments for the body.
  Positivity is used for monotonicity on closed inputs. At negative
  positions only arguments in an arrow domain need the extra closedness
  assumption. The candidate closure includes every passing value outside
  the image of **all** closed payloads. The assumption that the image
  exhausts the carrier would fail even at bottom.
* [Seeds](../formal/FrontierResearch/RuleTests/Seeds.lean) needs a legal
  label permitting the bottom-only candidate for its assertion about
  every closed type. Invisibility is a statement about first arguments
  different from the greatest graph. The decoder supplies that greatest
  graph. The existence of a semantic copy of G thus gives no typed
  universal type.
* In [Iteration](../formal/FrontierResearch/RuleTests/Iteration.lean)
  the record lacks evidence of containment in J. Exactness is proved
  when every external value is an encoded state. One reader raised a
  possible compilation error in `pureRules` where the term starts
  `exact p`. Inspecting `#print F17.RuleTests.Iteration.pureRules`
  resolves it. At this position Lean reads the identifier
  `F17.RuleTests.Iteration.exact` applied to p. The declaration also
  passed independent kernel replay.
* The two [external tests](../formal/FrontierResearch/RuleTests/Control.lean)
  are made in one policy with a single permitted-candidate menu at b.
  Each bad value has a different bad answer label. The standard iterator
  can choose a different value for each answer label. No value passes
  the combined test. The exclusion concerns this constructor at M and
  every proposed full recursor there. It gives no exclusion of another
  constructor at M.

No unresolved local proof error was found. The missing global argument
is an obstruction to **all** finite types representing the behavior,
or a typed open construction for every positive body.
