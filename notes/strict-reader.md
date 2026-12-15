# The identity argument and the origin of the carrier

15 December 2026 · [#118](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/118) · draft on bdb251766ab4a71aa7d56cfa333c0a3d9fdc09c3

## Route before the checks

Take closed typed programs C and R for P X = ∀B.B→X. Read the open step twice. Trace
its type operand through the boundary at S. On a new input to its first map, try
to force the largest word of S below an old reception if the operand came from C.
If it came from R, feed a new copy of C p to the recursive argument. Mark the
constructor's type applications in the second reading so the resulting descent
would contradict accessibility. Start with carriers having no proper closed
subexpression. Test a proper match, aliases in both directions, and the C048
and C097 controls before extending the argument.

## Result and limits

**For arbitrary closed S**, the [restart argument](#a-necessary-condition-for-every-closed-carrier)
forces infinitely many actual step instances assembled from a proper
pattern, if a solution exists. The [typed test](../experiments/strict-reader/probes.py)
separates such instances from literal copies. This is an ordinary
argument pending review, not a universal exclusion.

**Proposed ordinary exclusion, pending review.** Let S be a finite closed type.
Suppose every proper subexpression of S which is closed when detached is a
selector $D_j=∀Z.Z^j→Z$ (j curried arguments, including j=0). There is no
closed pair

    C : P S → S
    R : ∀Y.(∀X.(X→S)→(X→Y)→P X→Y)→S→Y
    R[Y] g (C p) =βη g[S] id (R[Y] g) p

at independent Y, g and p. There is no binder safety restriction. In
particular the argument includes every closed S with no proper closed part
and the Boolean component of [Binary.N](../formal/FrontierResearch/SharedIteration/Example.lean).
The argument never inspects the last field or the type of the input except
for supplying a fresh p. The same reasoning applies with Bool→X replacing P,
at that carrier or any other covered S. This does not address a carrier with
an arbitrary proper closed part. Nor does it decide uniform construction for
strictly positive operators.

The two Lean files below check implications used in this argument. **The
derivation of the sequence from the law is an ordinary proof proposal.** In
particular there is no Lean assertion here that every identity diagnostic
produces the required coloured visits. The checking boundary matters even
for the case without components.

The split in [C048](../research/claims/C048.md) only has to send the payload
through the *whole* gate. [C097](../research/claims/C097.md) permits an
iterator which supplies S itself from the constructor. What it omits is a
map of that newly hidden type back to S acting as the identity on a *fresh*
input. We use exactly this distinction. The two readings and descent follow
[the specific earlier carrier](open-residual.md#all-constructors-at-observedt).
The diagnostic uses [C154](direct-word-proof.md), especially §§4–8. We use
the proof of transfer, not an inference that P S has a larger word than S.

## Two readings and a round

Write J for the finite list of arities of closed proper parts. If the negative
binders are safe, [C045](../research/claims/C045.md) already suffices. Otherwise
S is not itself a selector and its greatest word w is greater than [1].
Indeed a negative unsafe binder belongs to a spine off the root. If that
spine is closed on its own it is a selector, whose binder is safe. Otherwise
it mentions an ancestor binder. The first child towards this spine on that
ancestor's spine is owned and contains the negative binder. This gives [1,1]
by the word rules. Here and below closed subtrees use capture-free indices.

In the actual reading use the original terms. In a second, raw reading leave
R alone. In the code of C only, retain variable type operands and literal
selectors from J. Replace each other compound type operand by one fixed
closed type t outside J and distinct from S. This is a change at code sites
**before** evaluation. Variables get the second readings of their actual
arguments. Do not test for literals again after substitution. Type annotations
on lambdas have no role in the raw model.

Start with R[Y] g applied to C p through a gate written at S. The initial
variable Y has second tag t. A round ends at a neutral g with frames

    [U] j u q

in the actual machine. Throughout, U denotes the machine operand, with
receptions still present. Its expansion is S. In the ordinary projection j
is convertible to the identity and u to R[Y] g. For these assertions use the
full type code with rigid constructors in [the neutral-head test](fresh-field.md),
rather than collapsing compound operands. The code comparison at the atomic
Y gives the head and the three argument comparisons by confluence. At a
neutral head there is no outer abstraction to contract. A rigid compound
code cannot equal a free type name. Comparing through the rigid constructors
gives the whole type S. The weaker variable-only comparisons in C154 suffice
for the fresh tests below. These arguments apply to raw conversion.

The main claim is that the **outer constructor** of U comes from the
recursor side. Hence the second operand is also S. To see the latter
implication, the template under that outer constructor can only get closed
proper parts of S by substitution. Each such part is a selector and has no
closed proper part of its own. Following variable aliases therefore reaches
a literal selector, preserved on either side. No Y can occur in the expansion.
This is where retaining the selector literals matters.

Continue with u applied to a fresh copy of the gated C p, adapted to U as
specified below. Forgetting the adapter gives the same actual round up to
conversion. The second reading supplies the same raw value of the changed
C p. No comparison of u with R in the second reading is needed. In particular
we do not assume that the changed program satisfies the original law.

## Machine details for the case with no closed parts

Use the stack of [§4](direct-word-proof.md#4-recording-a-pass). Each gate
demand introduces distinct opaque wrappers $ρ_i$ at the written universals,
contravariant gates at written term inputs, and the matching changes of
casts at the tip. No wrapper is opened by ordinary code. A gate at a single
variable changes only the casts. Every reception remembers its immutable
payload. Carry the history and all earlier births across rounds. Each fresh
copy of the original boundary has its own root birth, no slots, and written
type S. The proofs of the clique, persistence and projection statements in
§5 use only the parent of each nonroot birth. Disjoint additional roots with
no slots create no edges. The path of any one component stays in one tree.

If S has no proper closed parts, U is a chain of wrappers around the literal
S. The payload of a reception cannot depend on a binder introduced later,
even when the payload is underneath a universal. Thus any wrapper strictly
inside the literal would give a closed proper part. Neither a free Y nor an
ambient type variable occurs in this closed expansion.

We use a value coercion from A to $ρ_i(A)$ for an existing pair, and its
reverse. They are the variable-gate rule with those two environments and
no new reception. On demand the former cancels the matching down frame or
adds an up frame at a final atom. The reverse prepends a down frame. The
former always finds the required down frame on a non-atomic expansion by
stack typing. Each coercion contributes the bit at i when counting side
changes. It introduces no edges, and can equivalently be registered as a
one-slot variable gate below the binder that received i, without attributing
a written domain to it. It cannot introduce a binder or a letter in a word.
For a new round wrap the new root in just this chain of coercions to U.

For provenance give each S root bit one and each of its ordinary descendants
bit one. Label R code and g blue (0), C code and p red (1). Code and its
bindings are on the same side, a gate changes side by its bit, a cast by its
reception bit. For each type operand, the side of the outer constructor is
the current side plus the sum of the outer wrappers, modulo two. For an
ordinary read of a compound the constructor is local. A variable read copies
its binding. Push, pop and lookup preserve this assertion. At an opening the
new wrapper accounts exactly for the change of side in passing a type to
the held value. The supplied term gets the opposite gate. At the tip the
cast accounts for the change back on the tail. Thus when the head is g we
are on the blue side, regardless of earlier interleavings. Re-entry on a
blue outer constructor through the coercions above preserves these labels.
The next section proves the needed blue assertion without assuming any
agreement of later calls.

## The fresh diagnostic

At the stop discard u and q for this test only. Put an independent reference
x:S through the same chain into j. There is **no** root S gate on x. Probe
the result at every written spine of S, with new distinct type names and
term references as in C154. The head must be x with its actual probed
arguments, and every child must return its own probe. All probes postdate
the round. A closed type argument from before the test cannot be one of
these fresh names.

Suppose the outer constructor were red. Some full component A of the old
graph has odd intersection with the outer wrapper list. Choose just that
component as bit one, giving an old gate the common bit of its free slots
and zero if there are none. All new demands inherit the entering gate bit
on their new receptions and child gates. This colours the same runs, it
does not rerun a program with altered inputs. The new x occurs only at the
end of the coercion chain, hence on the opposite side from the diagnostic
entry. No other old reference needs a side prescription. By the stack
calculation of §6.1 the head change is one and remains one down every
probe child. Every fresh binder therefore has odd returned list under this
colouring. Copies of j, earlier data and closures containing g cannot
invent the new x.

Let a be the projected root of A. At the start of this test all bit-one
ordinary gates are inside an owned domain of a by §5. The extra variable
coercions have no emissions. Every bit-one reception made later lies
inside that region, by induction on openings. The following is the
strict comparison needed here.

* At the first selected letter of w (working from outside in), choose a
  bit-one full component odd on its returned list. Skip domains with the
  same colour until reaching this letter. If its root predates this test,
  it is the root of A by non-merging. Its projected length strictly exceeds
  this letter by the full length lemma of §7. Otherwise the projected root
  is inside a. This uses the cutoff at the start of the diagnostic, even
  if some earlier steps in the test have already been taken.
* Keep that chosen component for the next owned child and apply §§7–8
  recursively. All subsequent cuts start at or after the diagnostic.
  The suffix test sees the older frozen payloads as old. The variable
  coercions are transparent there since both sides have the same expansion
  and no name introduced since the cut. Relays through private compound
  instantiations use the full second typing in §6.2, not just atomic types.
* Consequently either w can be followed by the letter 1 at a, or some
  word already dominates w followed by **every** suffix. In both cases
  S contains a word at least w followed by 1. This contradicts maximality.

This reasoning starts from one *old component*, not the global all-one
colouring. It is the extra strict step missing from ordinary input
recovery. [Barrier.lean](../experiments/strict-reader/Barrier.lean)
checks the last contradiction for the original active-visit data and,
separately, the single-letter bound for a root older than a tallest path.
Its `repair` theorem checks the later use of an old root for a selector
word, assuming the indicated visit, strict age and odd count.

## A necessary condition for every closed carrier

There is also a conclusion **without** the selector assumption. This
argument does not use the selector adapters or any predicate policy.
It only uses the case of the diagnostic in which U consists of wrappers
around a plain S. The proof is ordinary, with the same machine qualification
as above.

Run the ordinary head machine with environments, retaining the code site
of every compound type operand. Start with F = R[Y] g. In each round
run F (C p) to g and take the recursive frame for the next F. Do not
normalize that frame under binders. No marking or probing is needed to
define these rounds. At every stop chase the head type operand back
through type-variable lookups to the actual compound operand that supplied
its outer constructor. A proper match means that this operand, still in
its local code, contains a free type variable and its actual substitution
is S. A free slot used in this way must be filled by a closed proper
subexpression of S. Indeed Y cannot occur in the expansion and an inserted
type cannot be captured by surrounding binders. The compound origin is
in C or R. The independent input p and step g are references, and the
outer application of R uses Y.

**Claim.** In a solution infinitely many of these actual g calls must
use proper matches. This is stronger in a different direction from
[C031](../research/claims/C031.md). The present test does not assert an
unsafe receiving binder at that very site. It insists that the type
actually reach the open step, even after ignoring any finite prefix.
It is not a test for syntactic sites in unused code.

**Restart.** Suppose a tail has only literal origins. At its beginning
expand the finite environments in F by capture-free substitution, without
reducing redexes. Regard the resulting finite term as blue. It has type
S→Y, free variables among g,p,Y and is convertible in the comparison
code to R[Y] g. This restart preserves the literal-only condition.
Expanding environments replaces lookups by the saved expressions, a
term pop by substitution for the same variable and a type pop by the
same type substitution. Induction on the moves through each finite
number of rounds gives the same head with the same expanded frames.
For a type operand this merely shortens a chain of lookups or specializes
a compound template. An already literal S stays literal. In particular
no normalized, re-factored or η-shortened version of F is substituted
for the residual. The only program newly inserted after this cut is C
at the next and subsequent inputs.

**Literal prefix.** Introduce a root gate on every new C p. A literal
endpoint implies that U is plain S with only outer wrappers, even if S
has closed proper parts. Reading a literal does not substitute anything
inside it, and a gate receiving an operand only wraps its outside.
Projection erases all gates and casts and leaves the same head procedure.
The fresh diagnostic now excludes a red endpoint by the *whole* maximal
word. No selector adapter or closed-part assumption was used for this
case. Consequently each step in this tail receives a blue literal.
Passing the next C p via the outer variable coercions introduces no new
code sites and changes no projected operand. Induction gives this
conclusion through every finite number of rounds.

**A typed test for the infinite tail.** For a completely separate check
of why a blue literal at every stop is impossible, translate types by

    X* = X
    (A→B)* = A*→B*
    (∀X.A)* = ∀X.X→A*.

Type substitution commutes with this translation by structural induction.
At each type abstraction bind an extra variable d_X:X. At each application
to a type A supply A* and then one term of type A*. At a variable operand
X always pass d_X. At a compound use o[A*], with o:∀Z.Z an extra variable
of this test only. There is one exception in blue code. At a literal S
supply w = C* p*, where C* is translated entirely with the red rule and
p* is a variable at (P S)*. Thus there is no recursive definition of w.
Translate term abstractions and applications homomorphically, changing
binder types. Free Y has a dummy d_Y:Y. Renaming and weakening keep w
independent of local binders. The typing induction uses the substitution
identity at type elimination and the new d_X at type introduction.

Use a free k:Y→Y. For the translated g supply

    G = ΛX.λd:X.λj:X→S*.λu:X→Y.λq:(P X)*. k (u d).

Start with the translated restarted F applied to w. Simulate the ordinary
closure machine only as far as its next g. The corresponding type frames
now have an adjacent witness argument. A push creates precisely the
argument specified above. A type pop consumes both frames, saving the
argument as d_X. Term pushes, pops and lookups have the old effects on
the old slots. The original code has no lookup of a witness except as
an inserted operand. No witness is evaluated by these head moves. Thus
the extra frame at the exposed g is w up to saved variable lookups,
because its origin is a blue literal. Red terms copied into arguments
retain their original code and their inserted arguments. Reducing G
gives k applied to the translated recursive frame applied to w, exactly
the next simulation state under k. This proof never translates a
βη equation using the witness convention. In fact that convention
can distinguish convertible terms, as the tests show.

Induction gives actual β sequences of unbounded length from one fixed
typed term, continuing under k. Each exposed G costs at least one β
step. This contradicts System F strong normalization (or finite branching
and strong normalization for the unbounded-length formulation). Therefore
no such tail exists. In particular no carrier without a closed proper
part works. This proof identifies the recurring gap even for arbitrary
larger carriers. The example at the end of
[probes.py](../experiments/strict-reader/probes.py) supplies the same
type in two convertible ways. Only the literal receives w. The missing
implication is what rules out, or implements, repeated *proper* supplies.

## Proper selector parts

Here is the additional argument needed for a proper match. Its two sensitive
points are the direction of a cast in a negative position and the ability to
recolour a copied adapter. In U remove the outer wrapper list. Every remaining
maximal block of wrappers encloses a closed proper part of S, hence a selector
D. There are no wrappers strictly within D. Blocks at distinct occurrences
are treated separately.

**Adapter.** In addition to the outer coercions use a structural adapter on
the intervening arrows and universals. At an arrow precompose by the reverse
domain adapter and postcompose by the result adapter. At a universal instantiate
at the bound variable and abstract it back. Use identity on untouched parts.
At a changed leaf with list L, use a new independent gate written at D with
no slots, followed by the L coercions. In reverse order first undo L and
then use such a gate at D. This is well typed with the machine coercions
above. In particular no operation casts one variable to a different variable.
More precisely, implement the structural part as ordinary code with each
pair of leaf types and the two leaf functions supplied in its environments.
A leaf function is an instruction with the immutable old L and a direction.
On demand, with an argument frame (mandatory at its arrow), it pops the
argument and continues with that argument wrapped by the prescribed D gate
and casts, in the stated order. The instruction is itself at the caller's
side. Both projections read it as the lambda identity, so this move costs
a projected β step. The new D gate has a new birth number every time.
Its children are ordinary gates. The operation introduces no graph edge
until a written demand, and only consumes older slot numbers in its casts.
In the suffix typing its two endpoint types coincide, as L predates all
diagnostic probes. The structural code has only bound variables as type
operands. Use the adapter both in the diagnostic and for re-entry,
in the latter case with the ordinary S root on C p.

**Ordinary and second projections.** These leaf gates, variable coercions
and casts project to identity. The rest is a finite η expansion. In the
second reading the adapter also acts as identity, by both raw η rules
(or the graph model's η law). At a universal the very same variable is
passed even if it later gets a different second operand. Do not apply the
red change to this generated code. For termination of each diagnostic
or round use the actual typed expansion with the adapters left as ordinary
η expansions and the gates erased. Local pops are β steps. Between pops
the head closure size including saved values decreases, as in §4.2.
For fresh x the original projection is still convertible to x. At a
re-entry the original projection is convertible to the initial call.
Nothing requires normalization of the second reading.

**Colours before each test.** With the provenance colours, set each extra D
gate's bit equal to the sum of L, so the complete leaf function has even
change. All its new receptions and emissions inherit that bit. This works
in either direction. Thus the structural adapter has no net change of side
on its saved argument. It creates no new compound type operands. This
proves the same assertion for provenance as before, now with outer
wrapper sum calculated using the actual provenance bits. A bit-one
total still gives an odd old component, since each component has constant
bit. A standalone D gate has its own tree and its receptions never join
an S tree. Variable coercions only use one older slot at a time.

For the diagnostic recolour the old graph by the chosen component. A
leaf instruction executed after the cut gives the newly made D gate the
sum of L **under this new colouring**. This cancels the casts and preserves
the argument's prescribed side. Already existing slotless gates may take
zero. This is legal since they have no free slots.
Past emissions from earlier demands for those gates are coloured on their own old
slots as usual. No rule requires a past emission to inherit the *new*
colour of the gate that emitted it. In the new diagnostic the only x is
fresh, so no past emission can already contain it. All new emissions do
inherit their parent's chosen bit. In the fresh adapter the x prescription
is therefore precisely the one given by the outer list. The old closures
need only respect the prescriptions on fresh names. There are no later
re-entries during a diagnostic. The same adjustment can be made on a
saved slotless gate at a later cut, where only the new probes matter.
In the suffix typing the old leaf coercions are transparent. The D gates
use the ordinary gate proof.

**Location check and repair.** My first version set all slotless gates
to zero at every later cut. That covers gates already in stock. It misses
a copied instruction that has yet to execute. The repair uses the size of
a selector word, not a claim that the instruction cannot run.

At the initial diagnostic cut the bit-one gates capable of creating
receptions are either in the selected region or in extra D trees. If the
old odd component itself belongs to a D tree, only D trees are possible.
An instruction can add more D trees. At any subsequent selection in §8
use the following cases, always keeping the cutoff at the start of the
diagnostic distinct from the cutoff at the end of the selected pass.

* If the selected full root is in a D tree, it cannot predate its source
  pass. The strict length gain would require height at least two. Its
  projected binder owns only variable children. Its component is therefore
  new since the diagnostic began. Repaint for its child. Every instruction
  has L older than the diagnostic, so it now produces only zero gates.
  There is no place for another bit-one reception. Thus the word transferred
  starting at this selection is at most [1]. Equivalently use the original
  §8 argument inside this single D tree after the selection.
* If the selected full root is in an S tree and was made since the start
  of the diagnostic, the same repaint makes every L zero. The original
  location argument applies without change, even when some gate in the
  stock came from an instruction executed earlier.
* Suppose the selected full root r in an S tree predates the diagnostic.
  In addition to the ordinary §8 alternatives, a later selection under r
  can now escape into a new D tree. Its projected root there must be new
  by the first case. Hence the word it needs to transfer is at most [1].
  But r was selected for an odd list of **fresh** receptions. A directed
  path in that component from r to such a reception has a strictly later
  stamp. Its first vertical step places a binder inside an owned child
  of r, by §§5 and 7. That child therefore already has [1]. This puts
  the escaped word in the required place, so any length of r can still
  be appended. If there is no escape, use exactly the nesting or strict
  gain argument. This reasoning applies at each recursive selection,
  including reuse of r. It does not count distinct copies as new binders.

These cases prove the same reply induction on the remaining word. At the
first selection escape into D alone cannot transfer w, since w exceeds
[1]. Otherwise the first selected root lies below the initially chosen
old binder or reuses it with strict gain. This again contradicts maximality.
In particular the case of no proper parts requires none of the additional
instruction rules.

## Why the second reading cannot continue

[ShadowStep.lean](../experiments/strict-reader/ShadowStep.lean) uses the
structural graph model, [C045's selector predicates](finite-selectors.md)
and the guard of [C031](diagonal.md). All type-operand changes are
implemented by `mark` and `red`. Write w₀ for the altered constructor on
bottom. The extra guard at S allows candidates containing w₀ or the
greatest value. The step sees the structural tag and whether the first
map sends the greatest value to a value containing the ground token.
When both tests succeed it returns grow of the recursive argument on w₀.
The guard and rejection of the greatest value at S justify the call.

1. At a changed operand use the *original* type interpretation and the
   new tag t. Every predicate is allowed there. A variable already has an
   admissible assignment. A retained selector is justified by the exact
   predicate for its arity. Thus `markedTyping` works at any guard value
   other than the greatest. Use the ordinary constructor on bottom as
   that value once to separate w₀ from the greatest, then use w₀ itself.
2. Now [Ready.complete](../formal/FrontierResearch/ProperSubtree/Policy.lean)
   justifies every blue instance, including proper matches. Here both
   signs of the closed component matter. The step applied to the recursor
   and w₀ gives an accessible result. The theorem `noSequence` uses no
   binder safety assumption. The declaration `binaryCover` checks the
   proper-match example, including failure of the old safety condition.
3. In the second reading evaluate with Y tagged t, g the indicated probe,
   p bottom. Head execution is unchanged as a sequence of closure moves.
   In particular a variable operand copies the saved second operand,
   and a gate or cast leaves it unchanged. For the first map, reduce
   the actual j to β normal form before comparing with identity. A β
   normal form shortening to identity is an η expansion of identity.
   Every surviving type application in it has a bound variable operand.
   One can see this by contracting the η expansions in reverse, since
   each type expansion appends a new bound name. The same β steps are
   possible in the second reading, dropping lambda annotations. Any
   surviving bare name came from a variable, since substitutions cannot
   remove a compound's outer constructor. It survives with the same
   binder. Hence the first map in the changed reading acts as identity too. In particular
   the test on the greatest value succeeds. This does **not** assert the
   same invariance for the recursive argument or arbitrary conversions.
4. Take the raw values at the start of successive rounds. Each is grow
   of the next by the neutral head, the blue origin and the adapter
   calculation. Each round uses the very recursive argument just exposed.
   This gives exactly the additional sequence premise excluded in Lean.
   No assumption that u is literally the same syntax on successive rounds
   or that the second readings repeat is made.

## Falsification, boundary and handoff

The first idea of ignoring the first map fails on the open iterator.
Ignoring the distinction between fresh and fixed input probes fails on
the reader. Changing all red compounds including selectors changes a
proper instance, even though the identity can survive at that instance.
A claim that *any* type is too large for a one-way crossing fails for
I through the larger type in the probes. Two bare relays can transmit a
literal unchanged. Counting wrappers instead of counting parity per
component would therefore need an extra argument. The tests use free
inputs, explicit type applications and capture-avoiding substitution.
The ill-typed instance and changed raw head are separate checks. Lean
`controls` reuses the actual C048 recovery and both C097 positive laws.

**Remaining obstruction.** For arbitrary closed parts the argument above
does not provide the simultaneous exact predicates used by `Ready.complete`.
In particular a variable assigned a particular tag can carry a different
predicate. Matching the shape does not license using the predicate of the
closed type there. Moreover an extra adapter tree can carry the full greatest
word when a closed part already has that word, for example in I→I. A
proposed translation supplying casts at every quantifier runs into the same
problem if the cast targets themselves need the translated quantifiers.
A translation discarding this information on entry to a smaller interface
would have to justify its recovery on a return through linked binders.
These are failures of the routes, not constructions or counterexamples
to the law. The next question is whether one can handle the recurring proper
instances without requiring exact predicates at every component tag.

Run from the repository root with Python 3.12 and Lean 4.33.1.

```sh
python3.12 -B experiments/strict-reader/probes.py
python3.12 -B experiments/strict-reader/replay.py
python3.12 -B scripts/check.py --experiments
```

The replay compiles the two import closures separately with one Lean
thread and temporary outputs, then runs `leanchecker --fresh` on each root.
The two slices have 26 and 183 modules respectively. The six printed
declarations use at most propext, Classical.choice and Quot.sound. The
symbolic checker has a 20,000 contraction limit. Reaching it would be
inconclusive. The Python tests are supplementary to the Lean declarations.

Publication, shared records and independent
review are outside this draft. Review the colour changes at re-entry and
the selector gates first. The full arbitrary-carrier problem remains open
in this work.
