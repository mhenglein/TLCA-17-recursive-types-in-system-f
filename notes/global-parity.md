# One bit suffices at a cut

15 December 2026 · 17-FEEDBACK · [Route A](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7740522126) · [initial base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/fe609c58c43fab3e7d188850481cc97a17f09ae5)

**Proposed proof of a negative answer to [TLCA 17](../research/problem.md).**
I use the type order of [17-ARBITRARY](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md)
and residual regions of [17-RETURN-R2](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/6f0fc5eee2becfe4145c8df9087e90dc227a7442/notes/overnight-return-r2.md#one-cut-and-its-letters).
Here one component gives a bit. Old substitutions expand once. Future
compound operands pass unchanged, including the labels inside them.
This gives another proof of the inequality in the [game argument](global-frontier-review.md).
It uses ordinary copying, with no need for [separated reads](global-column-cuts.md#separate-entries).
Only parts have been checked in Lean.

## Why this decides the general problem

Write U ≤ V for finite closed System F types with e:U→V and d:V→U
satisfying d(e p)=p by βη at a fresh p:U absent from e and d.
We allow the maps to use o:∀X.X. This covers any extra assumptions
at closed types T by substituting o[T] for them.
Take Z(T)=∀A.(T→A)→A. The two domain steps are positive under
[Mendler's rule, pp. 26–28](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40).
For the type μX.Z(X), a definition at a finite carrier S supplies
a constructor e and the open equation

    R[B] g (e p) = g[S] id (R[B] g) p.

Use B=Z(S) and the step
`ΛX.λj:X→S.λr:X→B.λz:Z(X).ΛA.λf:S→A.z[A](λx:X.f(j x))`.
Then d=R[B] g gives Z(S) ≤ S. In fact d(e p) reduces by the law
and β to `ΛA.λf:S→A.p[A](λx:S.f x)`. Two term η steps and one
type η step give p, including on a variable. Specialize any
extra free type parameters first to ∀X.X. This only needs the original
System F fragment and this open instance. The strictly positive reader
alone is a separate problem.

Read a type to its final variable along the result spine of arrows and
universals. The arrow domains are its children. Use distinct bound names.

* Group local binders on a spine by co-occurrence free in a child, taking
  transitive closure and keeping singletons, even vacuous ones. A child
  mentioning a local binder belongs to its group.
* H contains G if G is anywhere within a child belonging to H, including
  on that child's spine. Draw H→G if H is on a strict ancestor spine
  and some member of H is free in a child belonging to G. This implies
  containment. Let h(H) count groups on a longest → path starting at H.
* For each containment chain take its heights **in reverse**. Let w
  be the lexicographic maximum, including the empty chain. A proper
  prefix ranks lower.

I prove U ≤ V implies w(U) ≤ w(V). In Z(S) the new A owns S→A
and occurs there only at the result. Its height is 1 and it contains
all old groups, with their heights unchanged. Thus w(Z(S)) is w(S)
with 1 appended, strictly larger. Appending 1 preserves the order on
positive words, also in the prefix case. This gives the contradiction.

## An ordinary computation with recorded choices

Use [typed β termination and untyped βη confluence](../sources/child-transform.md#normal-forms).
Visit one spine of the identity at a time. Introduce its arguments in
order using fresh variables. Compute to the required free head at the
terminal atom. Its type operands are literally the fresh type names.
Its term arguments agree with the fresh inputs under the same test.
For each term argument repeat at its domain with that input as required
head. Call each head calculation a pass. Follow one branch at a time.
The prefix through a head is independent of the child chosen next.

For this comparison one can drop annotations, translating both sorts
of abstraction and application to ordinary untyped ones. Keep a free
type variable bare and code X→Y and ∀X.Y by a X Y and b (λX.c Y a),
with distinct inert constants a,b,c and recursive coding understood.
Substitution and both η rules are respected. At an atomic result β
termination exposes a neutral. In its code, head and arity survive
every reduction, so confluence forces the stated head and argument
conversions. The declaration fixes the successive argument sorts.
A compound code cannot convert to a fresh variable. At term arguments
repeat the coded comparison down the strictly smaller exterior types.

Keep e and p on one side and d on the other. Start with one delayed
conversion, called a gate, around e p in d(e p). The gate's written
type is V. A gate wraps a whole source expression for use at the
destination. It remembers the two instances of its written type and
which earlier choices instantiate its free slots. Compute at the head
by ordinary β, with pending arguments unevaluated. Upon demanding a
gate, open its whole written result spine.

1. At ∀ consume a type operand Aᵢ on the destination side. Give the
   source a new opaque variable tᵢ assigned Aᵢ. This is choice i.
   Use a new name even on a second demand of the same gate.
2. At an arrow give the source the pending argument wrapped in a new
   gate at the written domain, in reverse, with the assignments so far.
3. At the written terminal the two instances are Aᵢ and tᵢ, possibly
   for an inherited choice. Convert the result with uᵢ:Aᵢ→tᵢ or
   vᵢ:tᵢ→Aᵢ according to direction. Keep this operation on the stack.
   Immediately cancel vᵢ(uᵢ z) to z. Typing at the opaque atom forces
   the identical choice, hence the identical full type on return.

Here are details justifying this record. A gate is a typed unary
operation between its two instances. Each opening preserves the types
on the stack by the substitutions above. A waiting vᵢ requests an
opaque atom. When pushing uᵢ, its atomic output forbids an ordinary
elimination. If v is next they cancel immediately. Otherwise only a
final chain of u's can follow, by induction. They all erase to the
pass result, a fresh atom, so their input types too must be atoms.
Thus no unconsumed written arrow or ∀ can meet a conversion or the
end of the stack. The whole written prefix is always available.
A private application beyond its terminal waits outside the conversion.

Keep a side on each term and pending argument. Ordinary applications
push arguments on the function's side and β uses only these. A gate
crossing wraps every term argument in the reverse direction and supplies
fresh type names on the receiving side. A matching cancellation returns
to the supplying side with the pending arguments there. This proves
the side condition by induction. Every gate encloses an argument from
the already open context. Later substitutions under local binders cannot
bind inside it. Copy whole gates, with their assignments.

One may store each argument as code with its environment. Lookup
restores that environment, retaining the pending list. Expanding the
saved arguments from newest to oldest gives exactly the substitution
calculation. At β this is substitution for the new local name, with
the usual shifts under both binders. A gate in a saved argument
retains its written domain and earlier assignments in every copy.
Thus a surviving argument can still be a closure. Evaluate it only
when descending to that child.

Erase gates and terminal operations and recursively replace each tᵢ
by Aᵢ. A gate opening does not change the ordinary state and removes
one outer gate from the current head. The new gates are all on pending
arguments. A local step advances the ordinary calculation. This gives
the typed run by induction on ordinary steps, peeling the finitely
many head gates before each step and before stopping. Ordinary typed
β termination suffices since between contractions we only descend
the syntax or look up earlier closures. The same control flow can also
ignore the type operands while keeping their argument positions. Use
the full operands when applying the open identity.

At the surviving neutral all written arguments are present. A remaining
written constructor could not meet a waiting atom. The terminal erases
to a fresh atom, so no ordinary application remains, even outside a
conversion. Any remaining conversions surround the answer, never one
of its arguments. No partial head computation was stored as an argument.
See also the [independent arity test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742328413).

Fix one such typed traversal for all comparisons. Each child starts
with the closure at its position in that one stack and the next
unused numbers at the parent head. Numbers can be reused after two
branches diverge. Use the choices from the fixed run throughout.
No number is inferred from an expanded type.

The fresh introducer and required head are on opposite sides. This
holds first at p and exchanges at each child. For an exterior type
variable X, follow its required operand back through the assignments
to X. Only bare variables can occur on this path, as a compound stays
compound. In forward order call the list of crossed choices P_X. It
is odd since each changes sides. All occur in X's pass by freshness.
At every later exterior child mentioning X, one endpoint type uses X,
the other the last name on P_X, by the two actual substitutions at
the head. These roles exchange down the branch.

## The two parity rules

Up to a given head take all choices in a consecutive suffix of passes,
including the current one. Join two when both instantiate free slots
of the **written** domain of some gate at its creation. Keep every such
link even if the gate is gone. Count isolated choices too. Select one
connected component C. Give its choices bit 1 and all others 0.

Take a surviving argument t compared with the fresh input f. Let Δ
be their domain in **U**, with earlier exterior names left as variables.
Only bare names were substituted on the path to it. In particular a
quantifier inside a private type operand cannot add a binder to Δ.
Cut t at each gate occurrence to get regions. Each already present
inner gate starts a new region. Color the root region 0. Across
each gate change color exactly if it mentions a choice in C. All
retained slots there have the same bit by the definition of C. An
occurrence with no retained slot keeps the color unchanged.

**Old variables.** For each X introduced in the suffix and free in Δ,

    the number of choices of C on P_X is odd iff Q = 1,             (1)

where Q is the color of the occurrence of f that survives. To see
this, in each region q give X a fresh copy Xᵠ. Expand earlier exterior
names without change. Expand the opaque slots recursively by

    E_q(tᵢ) = E_{q xor bit(i)}(Aᵢ).

Apply E to all annotations, operands and free term declarations, giving
each free term occurrence a copy at its new type. Expansion terminates
by creation order. At a gate the two instances now agree. Each retained
slot compares exactly the two sides of the displayed equality. An
omitted choice predates the suffix. At its creation, every name free
in Aᵢ was already in the open context. No later β step binds such a
name or changes the assignment. Thus by induction an omitted choice
cannot involve a varied name, even through earlier assignments. Erase
the gates. The result is well typed since each gate's contents are
independent of the enclosing local binders.

Merging the new free names restores the ordinary residual. Follow
the same passes before merging. A renaming of free variables can
neither create nor remove a head β step. The first head is therefore
one contributing copy of f. Subsequent required heads and all new
type inputs are fresh and untouched by merging. The declaration of
that copy and the root type have the same structure Δ, possibly with
different free names. At the end of each spine their terminal atoms
agree by typing. At a child the two types to compare are the actual
argument's domain and the corresponding fresh input's declaration.
Descending through all children thus checks every terminal of Δ.

At an X position one endpoint has a bare copy. The other expands
along P_X, changing its index exactly at choices in C. The two endpoint
colors are 0 and Q in some order. Equality gives (1). In particular
two suffix variables free in a common child have equal parity in C.

**Later variables.** Now keep the whole prefix. Start each comparison
afresh with a single component C. At this cut label every gate, even
one inside a different gate, by whether its slots meet this C. No bit
from an earlier comparison survives. Every future opening gets
the bit of the gate it demands. Give this bit to all its choices and
all newly created child gates, **even with no free slots**. A gate
already inside an argument keeps its own bit when copied. For every
binder Y written anywhere in Δ, continue to its exterior pass. Then

    the number of bit-1 choices on P_Y is odd iff Q = 1.           (2)

### Proof of (2) by replay

Repeat the expansion for (1) with a bit on each written ∀ and Λ,
the color of its region. A bound type name has its binder's bit.
Old free copies Xᵠ keep their separate identities but are neutral
for the next rule. Later fresh exterior names get their introducing
bit. Compare types including binder bits.

At ∀ with bit q require a bare **non-neutral** type operand to have
bit q. Any compound or neutral name is legal. Ordinary term β preserves
typing. So does type β. Under substitution, an operand that was the
substituted variable gets an allowed replacement at precisely its bit.
Other variables are unchanged and compounds stay compound. Include
all internal labels in each substitution, freshening both sorts.

This typing holds initially inside each region by its uniform marking.
Expansion inserts compounds or neutral names for the old opaque slots.
At a cut gate, its two written parts have their two region colors,
say p and q. Each free slot has **identical** instances including
all inner labels. Indeed across it one compares E_p(tᵢ) with E_q(Aᵢ)
or vice versa. This uses the whole prefix. A name hidden inside Aᵢ
need not belong to C. Finish this expansion once, before replay.

Maintain at any gate the same statement about the written parts.
For each free slot allow either identical instances or two copies of
the same later fresh atom at the respective endpoint colors.

* At an arrow the child inherits the invariant with endpoints reversed.
* At a universal, from q send a compound or neutral operand to p
  **verbatim**. For a bare later Y with bit q send Y with bit p.
  Both are allowed at their own endpoint. Substitute these actual
  operands into the two bodies. Never recolor inside a compound.
* At a terminal the instances agree in full or are copies of one
  fresh atom. In the first case resume with the entire unchanged
  pending list. In the second no **ordinary** elimination can remain.
  The pass goal can change only the bit of this atom. Original u and
  v operations can still surround the answer. Each such operation
  projects to the identity on the same atom and leaves no frame in
  this replay. Matched pairs at compounds also disappear, leaving the
  ordinary arguments beyond them in place.

### Comparing the two executions

Number the root gate 0. At an opening use successive unused numbers
for its child gates in spine order, separately from the choice numbers.
This decorates the fixed run. A lookup restores a whole saved
argument with its numbers. Expanding this lookup as a substitution
therefore copies the numbers, written types and earlier choices.
A new demand of either copy allocates fresh numbers. Distinguish
the free term occurrences in the expanded argument at the cut,
identically in both runs. These extra names do not affect a β step.

Compare the two calculations by the following projection. Keep all
gates, their written types and slots, both sorts of binder and application,
and the ordinary stack. Drop term binder annotations and terminal
conversions. In **type operands only**, keep just one of these values.

* A bound variable keeps its binder index.
* A bare exterior variable introduced after the cut keeps its name and
  transfer list, initially empty.
* Everything else, including an entire compound, gives one inert symbol.

Use one table on the whole finite branch. Reserve indices below B for
all exterior names, including old copies. Number reception tᵢ by B+i.
Give it the entry for Aᵢ, appending i only to a tracked bare name.
This is well defined in creation order. In replay record the same
append at a bare transmission. Use B+i as an alias for the name with
its extended list, even if the bit did not change. The alias does not
enter type equality, which uses only the name and bit. Retain all
these labels at the next pass. No change of table is needed.

The initial projections coincide since the old expansions can contain
no later name. Both β steps commute with projection. In particular a
type substitution can replace a bare bound variable by the supplied
entry, but a compound remains compound. A term of type Y→Y can return
a term of type Y. That operation cannot project a type operand Y out
of Y→Y. The application giving the term result stays on the stack.

Opening the same written gate consumes the same prefix in both runs,
allocates the same numbers and leaves the same projected tail. Thus
each next projected step is determined. Conversely replay can take it
by the typing argument above. This proves coincidence up to the
neutral, including the contributing occurrence, every transfer list
and the projected arguments. Repeat on the selected argument with
corresponding fresh inputs. In particular this gives the original P_Y
even across a copied private return.

At the first surviving head the contributing occurrence of f has
color Q as before. The written universals of Δ have bit 0 on the
root side and Q at that declaration. Descending through a surviving
argument exchanges the roles. Earlier exterior substitutions there
are all bare, preserving these bits on the remaining written binders.
Hence the introducing and required bits at Y are 0 and Q in some
order. The operand is bare, even for a vacuous Y. Its bit changes
precisely on the bit-1 choices of its list. This proves (2).

For example, a method can receive ∀R.(R→A)→(Y→R)→Y→A at a
slot T and return a term at T. The caller may then use it at Y.
The R is private. It keeps the caller's bit, so this application
is legal on return. It adds no choice to P_Y. Only the Y introduced
at the exterior pass has to arrive at the other end of that pass.

## From bits to heights

Process openings in time order. The parent of an opening is the one
that supplied its gate, even on a copied use. It is at the immediate
parent position in V. Each opening creates all its choices and child
gates in one pass. The following facts hold for the whole prefix and every suffix.

* The gates of an opening link the new choices precisely by the local
  groups before any links to old choices. For instance ∀B.∀D.A
  has one free slot A. Its new B,D are isolated. All earlier choices used
  there were free in the one domain entered, hence already connected
  at its creation if retained. New links cannot merge old components.
  When an older choice meets a new group in a child, its group has a
  directed edge to that new group.
* Thus by induction each component has a unique shallowest opening,
  with its choices there in one group H. This H reaches every group
  in the component by directed paths, allowing equality. Every gate
  incident to the component is at or inside a child belonging to H.
  These assertions also hold when some old choices are omitted since
  a gate mentioning a retained choice was created within the suffix.

Follow a containment chain in U. At its first group G choose a full
component with odd count on P_X for a member X. One exists since P_X
is odd. By (1) all members of G have the same parity in it. Record
the shallowest target group H of this component.

To continue, take X in G free in the child containing the next group
and choose a member Y there. Use (1) and (2) at this child. P_Y has odd
total on the bit-1 choices. Every extended component is monochromatic.
Indeed an old slot in a child was already free in its parent domain or
was introduced at its opening. Both have the inherited bit. Thus some
bit-1 component has odd count on P_Y. It either extends the selected
one, retaining H, or is new and lies within a child belonging to H.
In the latter case its shallowest opening comes from a bit-1 gate at
the cut, possibly through later child gates. That cut gate itself had
a slot of the selected component, wherever it occurred in the term.
Use its position in the opening tree, independent of the term position.
Record the new group and repeat.

**Height at each selection.** Independently extend from the selected
pass along a longest directed path from G. Take the suffix from G's
pass to the end of that path. Some suffix component inside the extended
selected component still has odd count on P_X. No choice on P_X was
lost. By (1) it has odd count for every member along the directed path.
Each group link and directed edge has a common-child witness at its
own pass, and components cannot merge on extension.

Shorten the suffix to start at the next group's pass. Again one part
has odd count there since all transfers for that group remain. Repeat.
Each chosen suffix component has its shallowest opening in its first
pass because it is above or at a counted choice there. Each next root
is therefore strictly later and reached by a nonempty directed path
in the preceding component. H reaches the first root, strictly if H
predates G's pass. Consequently h(H) ≥ h(G), strictly in that case.

The target groups form a containment chain after collapsing consecutive
repeats. Repetition retains an earlier opening, hence gives strict
height increase over the corresponding source entry. Reading backwards,
the last entry of the first repeated block already wins before a letter
is dropped. With no repeat use pointwise comparison. Projecting the
selected branch to V preserves every strict descent. This proves the
word inequality. No positivity of a signed sum was used.

## Checks and limits

Run [`python3.12 -B experiments/global-feedback/parity.py`](../experiments/global-feedback/parity.py)
with Python 3.12.5. The ordinary normalizer checks each split first.
The script then checks the pending stack at every step, retypes each
residual, and compares the replayed transfer lists, gate links and
parities with the original traversal. Bounds are 20,000 cached
contractions and 20,000 steps per pass. Exhaustion is inconclusive.

* Ten open examples include the [Joint reader](../research/claims/C097.md),
  repeated calls and the [two-root control](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md#a-cancelling-pair-on-an-unentered-root).
  One hidden choice is Z(P(A)) for P(A)=∀Y.Y→A inside a method
  ∀T.(T→T→T)→T→T. Its T has no written link to A. Another method
  receives the private type in the example above. Each pass compares
  both endpoint types to its domain in U.
  The negative controls reject a changed compound and an elimination
  at an atom. In separate runs changing the private binder bit on
  transmission, omitting a gate link or skipping a bare transfer each
  failed on the private type example.
* The small set checks identity and T ≤ Z(T) on all 707 closed types
  through eight nodes. Five specific splits also give 75 combinations
  by arrows and continuations. Three controls forward a compound at
  a bare private X in (ΛX.h[Y][X])[T], with T=I, Y→Y or Z(Z(Y)).
  Eight nested examples hold the pending type and term application
  of I=∀Y.Y→Y behind up to 33 returns, all matched in order. Swapping
  even two fails, though both names erase to I.
* The 1,510 open equations give 8,153 full component tests and 5,155
  later lists, with 898 openings having at least two quantifiers
  and no arrow. Separately I ran the evaluator on the 18 [6f0fc5e inputs](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/6f0fc5eee2becfe4145c8df9087e90dc227a7442/experiments/overnight-return-r2/frontier_words.py)
  from controls, fixed and challenge. All 280 component tests and 204
  later lists passed. The counts include replays from different cuts.
* A separate evaluator saves closures instead of substituting terms.
  It compares the head, gate numbers, written types, visible slots,
  type supplies and lists. Its type environments contain only an inert
  symbol or a name fresh in the current pass with its list. This suffices
  for the lists checked since all their choices are in that pass. It
  matched 15,262 passes with 22,654 gate demands, plus 1,030 passes
  with 2,662 demands on the additional inputs. Dropping the captured
  environment failed on the delayed example. Sending a name inside
  a compound, losing a gate number or reusing a choice number each
  failed on the private type example.
* [Lean 4.33.1 source test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741467016) using the
  [existing specialization method](../formal/FrontierResearch/CarrierAmplification/Full.lean).
  At every closed n, `Continuation.split` derives
  `Embeds 0 (Z n) n c (decode n r)` from constructor and recursor
  typing and `Algebra.Law n c r`. This uses the repository's raw
  `Conv` with typing for the maps. Dependencies are propext,
  Classical.choice and Quot.sound. The initial generic index for x
  failed after specializing. Its annotation must be the lifted carrier.
* [Typed traversal test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7743072074)
  via `lake env lean -j 1 --stdin`. The [first version](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7742719610)
  stopped at one head and forgot type operands. Now FirstPass.extract
  takes arbitrary closed maps typed by F17.Has and the **ordinary**
  identity visits (Visit). It gives a typed traversal (Recorded).
  Hit keeps the expanded type operands. Shape requires the literal
  fresh names. One execution reaches a stack and counter shared
  by all children. Child takes the selected closure from this stack
  and the exact type environments from both lists of arguments.
  The declaration follows from origin and place. The delayed example
  passes including its child. The first attempt expected a literal
  variable where a saved closure still had to run. A nested existential
  failed the inductive check, so Child is a separate mutual relation.
  Dependencies are propext, Classical.choice and Quot.sound.
* [Exact Lean 4.33.1 gate input](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741029259)
  via `lake env lean -j 1 --stdin` in formal/. For F17.Ty, BitGate.start
  checks initial compatibility for any history with uniform visible
  bits in either direction. BitGate.transport checks the entire written
  spine against a typed list ending at an atom, with the same remaining
  operations and full agreement for a nonempty remainder. Dependencies
  are propext and Quot.sound. An initial proof attempt needed explicit
  reduction of two function applications before splitting on the slot.
* [Exact input for the comparison](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7741954055) via the
  same command. SamePass.fromHistory justifies the table for scoped
  operands. SamePass.same proves equality of entire projected runs.
  SamePass.replay constructs a conversion-free run with unchanged
  inert operands given a finite run to a variable and an ordinary
  starting stack with equal initial projection under the same table.
  Both β steps use de Bruijn substitution. The three proofs use
  propext and Quot.sound. The first attempts needed the reverse
  equality at a step and explicit cases for different pending frames.

This is an ordinary proof for review. The Lean tests are separate.
They leave the derivation of Visit from the open equation, the link
between closure evaluation and substitution, the two sides and shared
gate numbers in the replay, retyping the regions, and the general
height comparison to the written argument. In particular FirstPass
uses numbers for receptions along a branch. SamePass also needs
addresses preserved by copying a gate. A further review should check
that correspondence on the two executions of a delayed argument.
