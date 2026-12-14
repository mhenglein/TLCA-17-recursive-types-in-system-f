# From paired membership to failure of the open law

14 December 2026 · 17-AV · [Issue 100](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/100) · [Ordinary argument](paired-range.md)

**Lean proves a conditional theorem.** Fix T = Joint.N and P X = ∀Z.Z→X.
Let C:P T→T and R:∀Y.(∀X.(X→T)→(X→Y)→P X→Y)→T→Y be closed and typed.
If [Member C](../formal/FrontierResearch/PairLaw/Policy.lean) holds then
the following open conversion is impossible.

    R[Y] g (C p) =βη g[T] id (R[Y] g) p

Here Y, g and p are independent variables. The [declaration](../formal/FrontierResearch/PairLaw/Criterion.lean)
also works with an arbitrary constructor domain and an arbitrary step
payload type in the indicated positions. The public statement takes the
specific P on both sides. No hypothesis of universal permission, passing
of R, or failure of the equation is included in Member.

## What the hypothesis says

Take the two graph values of C applied to bottom. Member tests this
one pair at the type T. [The interpretation](../formal/FrontierResearch/PairLaw/Relation.lean)
stores a binary predicate containing the bottom pair at each variable.
Every arrow checks one lower input in the primary lower predicate and
in **every** row as well as in the pair. Its output has lower component
obtained by ordinary application. The upper component uses the lower
and upper arguments together. Universal types supply the numerical tag
to both applications and the structural code to the upper one.

[The typing proof](../formal/FrontierResearch/PairLaw/Typing.lean)
uses weakening and substitution using the same pair at a variable.
The lower assignment need not be named by a type. A row is indexed by
a natural number. The columns eventually agree with the primary
assignment. The relation quantifies over all permitted choices, so
a term may be applied at a variable whose structural type is T.

[The policy](../formal/FrontierResearch/PairLaw/Policy.lean) gives a
choice at T either the actual pair with the canonical lower tests or
one special trial with lower value bottom. These are conditions on
individual graph values. A choice at the marker has lower tag j+2
and an exceptional row j+1. There are no choices with tag 1.

1. The theorem `readyAt` derives permission for compound instances
   from Member. A compound that fills to T must already be T by
   [rigidity](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean).
   The relation on the literal closed type uses no free variable.
2. The theorem `outside` rejects a trial at T for **every** lower
   image. Supply the old test W with upper value bottom to the trial
   at its marker. Its upper output is the forbidden pair (W,W).
3. Apply typing to R at a result choice excluding the record of the
   required step. If the step made this record, its first upper map
   would be identity. Its lower map is unknown. The trial alternative
   contradicts step 2, whatever that lower map returns. In the other
   alternative, apply the recorded recursive argument to the actual
   pair. Its result is the forbidden record by
   [the open equation](../formal/FrontierResearch/Layered/Test.lean).
   Thus the step passes. Applying R to this step and the same actual
   pair gives the contradiction again.

## A separate check at the iterator

[The range lemma](../formal/FrontierResearch/PairLaw/Range.lean)
takes a passing κ:K J, with J at index zero before κ opens its type
variable. At a closed structural code t and lower tag zero, choose a
primary predicate and an eventually agreeing column. For given graph
values of q, form a relation with exactly the following alternatives.

* The bottom pair.
* Both outputs of q on one and the same permitted type choice and
  passing argument pair.
* If t = T, a single specified trial paired with lower bottom.

The theorem `allowed` permits that relation, even without Member.
The theorem `reader` gives the binary part of the reader judgment.
Theorem `atK` applies κ using that choice. It assumes closed arguments,
the ordinary primary and row tests of both F and q, and the required
output for F on **each** passing pair in the new relation. It proves
the binary result at J. This step is valid because J is independent
of the bound type variable. It does not replace the ordinary syntax
argument that discharges the hypotheses about F.

## Controls and limits

[Controls](../formal/FrontierResearch/PairLaw/Control.lean) include the
typed constructor C p = p[I] ι where I = ∀X.X→X and ι is the identity.
Applied to bottom it gives the bottom pair, which passes. The hypothesis
is inhabited. At a different structural code the policy permits the
everywhere true binary relation.

A graph reader that returns its lower tag in both components produces
(2,2) and (3,3), writing the indices for their graphs. Each pair has
a witness. Every response has equal components. The mixed pair (2,3)
fails the range test at the marker. Separate coordinate projections
would accept it. This control is a pair of closed graphs. It asserts
no definability of those graphs by closed System F terms.

At the [original checkpoint](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e48e22072542b7e06479eab90d083320b5fa3568) the remaining Lean step was

    ∀ C, Has 0 [] C (P T → T) → Member C.

In particular the [test reduction](paired-range.md#justifying-the-induction-on-tests),
its termination, the [context restriction](paired-range.md#which-contexts-occur),
and the induction proving the obligations on F remain ordinary arguments.
[The filtered interpretation](filtered-pairs.md) now proves the step in Lean by a different argument. This concerns T alone.
