# A cut proof for continuation types

15 December 2026 · [Route A review](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738961868) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d36aa20aecb2d43cc29f3eaea82d7e00089cc8bb)

**Independent reconstruction.** I obtain a negative answer for the
[open βη question](../research/problem.md). I reconstructed
17-ARBITRARY's [cut argument](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738792064)
from the issue and the earlier [transfer](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/16acc17336dcda93754b310744bec78c62bbb45d/notes/global-attachments.md)
and [counting](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/16acc17336dcda93754b310744bec78c62bbb45d/notes/global-pass-parents.md)
arguments, then compared the [full draft at b5e7f4d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/notes/global-column-cuts.md).
This is a mathematical proof sketch for review. Lean checks cover
specific steps only.

## The obstruction

Write U ≤ V for finite closed System F types with e:U→V, d:V→U
and d(e p)=p in βη at free p:U. Allow an extra o:∀X.X.
For Z(T)=∀A.(T→A)→A the [1987 rule](../sources/mendler.md#what-is-computed)
would give Z(S) ≤ S. The occurrence crosses two arrow domains,
allowed by [Mendler, pp. 26-28](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40).
Specialize any extra free type parameters to ∀X.X. Use the constructor
for e. The rule gives R[Y] g (e p) = g[S] id (R[Y] g) p. For d
use R at Z(S) with step

    ΛX.λj:X→S.λr:X→Z(S).λq:Z(X).ΛA.λf:S→A.q[A](λx.f(j x)).

At j=id both η rules give p. We will rule out this split. The
strictly positive reader ∀B.B→S alone is a separate question.

Read a type along its result to a variable. This spine contains
universals and arrows. Its children are the arrow domains. Rename
binders apart. As in b5e7f4d retain even vacuous binders.

* Group local binders by joint free occurrence in a child, taking
  transitive closure and keeping singletons. Assign a child mentioning
  any local binder to the corresponding group.
* Draw an edge from an ancestor group to a later group if a variable
  of the former occurs free in a child assigned to the latter.
  Let h(G) count groups on a longest directed path starting at G.
* A chain can step from G to **any** group inside an assigned child,
  including at that child's own spine. Take w to be the lexicographic
  maximum of the reversed lists of heights, allowing the empty chain
  and ranking a proper prefix lower.

We claim U ≤ V implies w(U) ≤ w(V). In Z(S) the new A owns S→A
but occurs there only as its result. It has height one and all old
heights remain. Thus w(Z(S)) = w(S) ++ [1], strictly larger.
Appending 1 preserves order since all heights are positive.

## Follow the entire identity

Take [β-normal long forms](diagonal-argument.md#normal-forms) of both
bodies. One pass introduces fresh arguments down a spine and evaluates
to the required neutral head. Visit each term argument of that head
by a child pass. At the atomic result, normal forms force the literal
fresh type operands and the corresponding term arguments up to βη.
The decoder introduces at the root and the encoder supplies p. Each
child interchanges the parties.

Delay substitutions. A closure stores an expression and its lexical
environment. At a neutral, prepend the eliminations to the pending
list and look up its head. A private lookup restores the argument
on the same party in the argument's saved environment. Any reference
created between parties retains its public identity through captures.

The reference to the encoder output at V is a public root. Each
public lookup consumes the **entire written spine** of its domain.
Indeed a supplied long term has introductions through its written
constructors and a variable use has eliminations through them.
At an arrow store the supplied closure as a new public reference,
reversing the roles. At ∀ send the operand. Inherit the preceding
assignments down domains. At a bare domain this prefix is empty.
Extra operations exposed by substitution remain pending.

**Private tails.** In each party's local types do private substitutions
but keep a fresh opaque atom for each public type reception, including
inside compounds. Name atoms by execution. Give fresh exterior types
distinct names too. At a public ∀ draw an edge between the supplying
party's local operand and the new receiving atom. Vertices include the
party. Each edge adds a fresh leaf, so any component contains at most
one compound vertex. Reopening a binder uses a new assignment. Saved
free names always refer to their original instances.

Maintain a walk between the current local result type and the input
type of the next pending operation, at successive joins in the list
and finally to the pass goal. The initial goal is local. Prepending
a neutral list uses lexical equality. Private lookup uses the equality
at its binding. A public lookup restores the two views of its domain.
Opening ∀ extends these views by the operand and fresh atom. An arrow
stores both views on its argument. At the terminal insert the edge
of its binder, possibly backwards, also for an inherited binder.
All later joins remain.

When a private introduction meets a pending elimination both ends of
that join are compound. Hence they are identical on the same party,
including the free local names. An arrow gives the same domain, even
if atomic. At ∀ substitute the same local operand. The new join is
local equality. This induction covers arbitrarily many forwards.

At a surviving exterior head its own and inherited type arguments
give fresh variables. Its result is an actual atom, so no pending
tail remains. Enter each argument with its own party's introductions
and environment. This proves the side convention above. For each
exterior binder X the required operand belongs to the tree of the
introduced X since only bare transmissions can yield it. Its unique
path P_X crosses parties an odd number of times, all in this pass.
Give its successive public transfers weights +1,−1,…,+1.

## Separate entries

Choose k larger than the number of delayed lookups in the whole finite
traversal without sharing. Expand every arrow to k arrows with the
expanded domain, also in private operands. Preserve variables and ∀.
This commutes with type substitution. Give each term binder k inputs,
each application k separately generated operands and the decoder k
separate public roots. At the exterior insert p into the expanded type
and project the output back. At variables use identity and at ∀ forward.
At arrows insertion takes k arguments and uses the first through
projection. Projection supplies k insertions of the fresh argument.
Continue on the codomain. Projection after insertion is identity.

Generate static choices in order of first entry. Start the decoder
once. Within each entered piece follow its function positions,
introductions and type operations once. Allocate k unevaluated pieces
at each application. A consuming introduction stores the whole list.
At every lookup use a globally unused index, starting a new piece
with the original operand's environment. Captures retain the whole
list. Alternatively an application survives on an exterior neutral.
No introduction consumes that list. The exterior wrappers take the
first piece of each block once, supplying insertions of the fresh
child inputs. These can expose only fresh neutrals. Thus by induction
no piece needs two prescriptions. Fill unused pieces by introducing
their spines and using o at the terminal.

The old traversal replays with the chosen copies. Each public binding
has one address, a root and a list of domain positions. Each child
is allocated at the sole entry of its parent. Erasing copy numbers
preserves groups, heights and containment along each public branch.

A **gate** is a supply at a public root or public arrow. A cut stops
after a pass, before any child. Count only the ancestor passes on the
chosen branch. Entered addresses are closed under taking parents.
Their unentered children and the unentered roots have disjoint
subtrees covering every future position exactly once.

## One domain can test two indices

Use closed untyped λ terms with inert constants modulo βη. Take
h=λu.λz.u u and ⊥=h h. Then ⊥ →β λz.⊥, so ⊥ t →β² ⊥.
Records are inert heads applied to fields. Confluence distinguishes
their heads and fields. Every reduct of ⊥ is zero or more unused
abstractions over h h.

Use closed type syntax as tags. In terms encode arrow and universal
by tagged tuples, with a λ for the bound variable in a universal
body. Free variables translate as bare variables. Drop annotations
but keep both kinds of abstraction and application. Substitution
commutes up to β and both η rules hold. A fixed test recognizes

    L = ∀X.X→⋯→X

by checking the outer universal, feeding its body a special leaf and
checking the exact arrow tree with that leaf throughout. The three
shapes use distinct Church tags. Choose L wider than all operands
after all finite modifications. No proper subtree is closed, so no
compound operand becomes L by closed filling.

At each tag admit all predicates containing ⊥, except for one
prescribed predicate at L. Arrows require passage on all passing
inputs. Test ∀ at every tag with every admitted predicate there.
Every type contains ⊥. Typing preserves passage by induction. At
instantiation use the interpretation of the operand by type
substitution. This is allowed by width or the variable assignment.
Give exterior types tag ∀X.X. All actual public choices then have
unrestricted ranges. Raw values are independent of predicate choices.

If distinct X,B occur free in D, there is a fixed raw x passing D
exactly at equal indices of predicates Xᵢ,Bⱼ. Fix predicates on
other free names. Here is the construction.

Abstract the inputs of each spine. Return ⊥ unless all type inputs
are L, otherwise a record of the parameters and every term input.
Use different headers for different templates. At the active guard
the result is tested by a free predicate or the one table at L.
The templates distinguish their parameters and differ from ⊥ by
application at L and ⊥ inputs. Record comparisons are made by the
predicate tables, requiring no program for equality.

Choose an occurrence each of X,B. Inside a child one can test
conjunctions or disjunctions of demands i=n, j≠n or their complements
at these terminals, with parameter n. For conjunction reject if a
terminal demand fails or some relevant argument equals the template
for the disjunction of its complemented demands. For disjunction
reject if no terminal demand holds and all relevant arguments equal
their templates for the conjunction of complemented demands.
This works by induction since a rejection witnesses failure only on
passing inputs. Other positions can take ⊥. At D reject for any n
witnessing i=n and j≠n together. Require the exact conjunction
templates in the relevant children, ⊥ elsewhere, and any local
demand at the result. At least one child is used, so the tuple
determines n. Each predicate reads only its own index. This gives x.

## Common child

Take any consecutive segment of passes. Each public type choice made
there is a vertex. Join vertices occurring free together in a gate's
**written** domain, with their actual ancestral assignments. Keep
isolated vertices. For component C let n(C,X) sum the weights in C
of P_X. If X,B introduced in this segment occur free together in a
domain D on its final exterior spine, then

    n(C,X) = n(C,B).                                             (1)

At D introduce x above. Give all other exterior term inputs ⊥.
Before this segment use canonical assignments on both sides since
neither varied variable has been introduced. Play the segment in
order. Root supplies by the encoder come first if included. At
each public ∀ the supplier chooses a predicate. Pin choices on P_X
and P_B individually to indexed predicates. Pin the other exterior
paths to their own fixed predicates. Paths of distinct fresh variables
are disjoint. At each gate test its value at its written domain under
the enclosing choices. The first failed supplier loses. Otherwise
the party introducing x wins. At earlier exterior heads continue at
the indicated argument without applying the head semantically.

Verify one party at a time. Supply the interpretation of its local
operands and assign received atoms the chosen predicates. Its local
view of a public domain then has the public interpretation by type
substitution at supplies and the atom assignment at receptions.
A received term passes by its gate. Private bindings use ordinary
typing since the compound ends at a private match agree with their
saved free names. A lookup resumes the saved code and environment.
It requires no inference from an arbitrary received predicate to a
compound interpretation. Thus until an opponent failure every supply
of this party passes if its initial assignments pass.

Order each pin list from the party introducing x, reversing if needed.
Odd length preserves the weights. In forward play verify this party,
equating pins 2 and 3, 4 and 5, etc. Use the first pin as its endpoint.
These are exactly the equalities for forwarding a received variable.
Equal first indices give a win. In backward play verify the opposite
party, pairing 1 and 2, 3 and 4, etc., with last pins as its endpoints.
Unequal last indices preclude a win. Otherwise all gates pass against
this play and the verified party must supply a passing argument at D.
Its predicate assignments at the head are precisely its own endpoints,
inherited down the exterior arguments. Its raw value equals x by the
open identity, contradicting failure there.

## Later binder

Cut just after the pass introducing X. Let a domain D there mention X
and contain a later binder Y. Use the whole prefix. Keep all its type
choices but test and join only at unentered gates, roots included.
Give each transfer j on P_Y a column vertex at its unique unentered
gate, joining it with all vertices there. We claim

    n(C,X) = sum of the alternating weights of columns in C.       (2)

**New argument.** For m transfers use fresh B₀,…,Bₘ₊₁.
Insert an input after exterior Y at B₀ on its introducing side and
Bₘ₊₁ on its final side. Insert an input Bⱼ just after public slot j
on that path. Give uⱼ:Bⱼ₋₁→Bⱼ only to its sending party, with
uₘ₊₁ on the final side. The owners alternate.

Internally insert arguments B₀,…,Bₘ after every ∀. At a bare operand
forward the list of its variable. At compounds use defaults from o.
This respects substitution with simultaneous list substitution as
compounds stay compound. Adapt the boundary by reversing the adapter
at arrow domains, forwarding types at ∀ and doing nothing at variables.
At public supply j send uⱼ applied to entry j−1. Its receiver retains
the supplied argument at j. Start the exterior input at zero and use
uₘ₊₁ on the last entry. Ignore excess entries and default missing ones.

Identify the B's and set the maps to identity. Replay the separated
traversal keeping addresses on shared bindings **between** adapters.

* Private lookup restores the saved lists and addresses. Private β
  stores the corresponding closure or substitutes a type and list.
  List entries occur only at inserted positions.
* At public lookup the receiving adapter forwards the entire written
  prefix to the shared variable. Each adapter has one occurrence of
  its principal argument. At ∀ it forwards the type and routes the
  list. At an arrow it passes the operand wrapped once in the opposite
  domain adapter without inspecting it. The two adapters thus allocate
  one shared binding at the old child address. Local aliases point to
  this binding. At an atom the pending suffix resumes in the uniform
  translation. This proves one crossing per old lookup, also at a
  bare domain with a private tail.
* At a surviving head visit the old children under their adapters.
  For the sole new child at Y, entry j is the original input up to
  uⱼ,…,u₁ by induction on the bare path. Its final application uses
  only list lookups and identities. It enters no old term reference.

**Replacement.** Give every public reference entered by the cut value
⊥ in its receiving environment. Still jump to its saved expression
on syntactic lookup. Compute all other arguments afresh honoring the
replacements, including under private captures. The assignments point
backwards. The one-party induction still works. Each received binding
passes either by ⊥ or its gate. No new public argument slot has yet
been opened.

Why does the outgoing argument at D still have value x? In the
merged calculation take just its residual expression and environment.
Unfold saved assignments newest first, annotating public substitutions
by jumps at their addresses. Stop at replaced references with fresh
variables of the actual types, interpreted by ⊥. By substitution this
gives exactly the adjusted value. For an earlier jump that extracted
a closure, start with the resulting closure in its saved environment,
without repeating the jump that found it.

Traverse the entire remaining η tree. A focus step retains the
annotated operand, lookup opens its own jump, and both β steps
substitute with annotations intact under binders. Copies retain
their addresses. At surviving neutrals continue with every child.
A first difference would require opening a replaced jump, a second
entry excluded above. Thus the residual still equals the fresh input
in βη **before** assigning x its raw value. With separate B's of
identical tag and raw identity maps, all raw values are unchanged.

Compare X with the new endpoint B in D. Give each column Bⱼ its
own indexed predicate. With the same pairings as before, including
the adjacent pin at the verified endpoint, all maps of the verified
party pass. Opponent maps require no such assumption. Transmitted
closures face the entire unentered domain test. A column affects
only its one unentered gate since only that written domain contains
its Bⱼ. A private operand mentioning Bⱼ can be passed many times.
Its public predicate is chosen from a fixed range. Its tag and all
raw values are independent of Bⱼ's predicate.

For example a private application q[Bⱼ] t returning at C can
contribute a value to a test written just at C. Changing Bⱼ's
predicate leaves this value fixed. Indeed raw evaluation reads
only tags and raw values, by induction on expressions and then
on the earlier saved assignments. The mask is fixed as well.
The interpretation of a written type uses only predicates of its
free variables by induction, since at ∀ all inner choices use fixed
menus. Thus with C's assignment held fixed this test cannot see the
change. A canonical strategy might choose a different predicate at C.
The game quantifies over all its legal choices independently.

## Why both counts agree

Write the winning condition backwards. A test by the party introducing
x gives a conjunction with the remaining game. An opponent test gives a disjunction of its
negation with the remaining game. Unpinned choices give existential
and universal quantifiers respectively.

**Finite rows.** Fix a component C. Split all remaining assignments
into u in C and v outside. For a relation R consider the entire row
v ↦ R(u,v). Only finitely many different rows occur, by induction.

* A gate using C has at most two rows, constant true or constant
  false. Every other gate has one, regardless of its internal tests.
* A Boolean combination of two relations has at most the product
  of their row counts.
* Quantifying a coordinate of v applies one operation to every row.
  Quantifying a coordinate of u takes a union or intersection of some
  subset of the old rows. There are only finitely many subsets.

This allows **infinite** predicate ranges and needs no finite bound
on how many membership queries a gate can make.

Walk along each ordered list from integer zero. At a position in C
go up one at odd positions and down one at even ones. Stay level
elsewhere. Use the lower adjacent height for each forward pin and
the higher for each backward pin. Relabel the entire interval
increasingly by natural indices. Both pairings hold. The first
forward indices coincide at zero's label. The last backward indices
are at the two totals' labels. Unequal totals force opposite outcomes.

But only the pins in C change, all by +1 before relabeling. Color
each increasing tuple of indices, of length the number of distinct
forward heights in C, by the row obtained by assigning those indices
to these heights in order, preserving ties. Take an infinite
homogeneous subset and use it for the whole interval. This uses
finite-color infinite Ramsey, obtained by fixing successive first
entries, thinning the tail by induction on tuple size and taking a
constant subsequence of the resulting colors. The pins in C have
the same order and ties in both games. Hence the rows agree. The
other pins are unchanged. This contradiction proves (1) and (2),
with both totals zero immediately if no pin in C changes.

## Following a chain

Use the **full** components of public choices, retaining even the
consumed gates. At a cut sum (2) over the finer components of each
full component. Each column is attached once. A gate with no earlier
choice is still a test, though its columns do not count toward any
earlier component.

1. **Ancestry.** Process public openings in time order, either on the
   whole path or just a segment. At each opening the child gates join
   precisely the new binders of each local group. Old choices used
   there were all free in the single domain just entered. If their
   openings are in the segment, that domain already connected them.
   When old choices meet the new group, their groups have directed
   edges to it. An opening of a root has no older choices.

   Thus each component has one shallowest activation, with all its
   participating choices there in one group H, reaching every other
   participating group by directed edges. Every gate using any of its
   choices is inside or is a child assigned to H. Indeed a direct
   occurrence assigns the child. Each edge downwards stays in such
   a child because its source occurs free in the witnessing domain.

2. **Extension.** In particular old components cannot merge.
   All new choices under a previously unentered gate can meet older
   choices only among those free in its written domain. These were
   already joined there. Different unentered gates have disjoint new
   subtrees, and can meet only via old choices. This uses the written
   prefix rule even at private instantiations.

3. **Height.** Choose a positive component for a member of a source
   group G up through its pass. By (1) all members have equal weight
   there. Its shallowest target group H satisfies h(H)≥h(G), strictly
   if H predates this pass. To see this, extend independently along a
   longest directed path starting at G. Restrict to the suffix starting
   at G. Some contained component still has positive weight since all
   G transfers occur in that pass. By (1) its weights agree along
   the entire path. Each edge has a common-child witness, and equality
   persists on extension. Now restrict to the suffix starting at the
   next group's pass. Select a positive part again, as all transfers
   for that next group are retained. Repeat. Each selected shallowest
   activation is in the first pass of its suffix since it is at or
   above a transfer there. Thus each next one is strictly lower and
   reached by directed edges by step 1. H reaches the first, strictly
   if it predates G's pass.

4. **Containment.** Start a source chain with a positive full component
   at its first pass. The total is one. To continue from G to Y in
   an assigned domain D use X in G free in D. Select all unentered
   gates containing a choice of the positive component C. By (2)
   their later Y transfers have positive total. This counts whole
   contributions of full components at Y's pass. Every new choice
   joining C lies under a selected gate by the first old link in step
   2. A component meeting no old choice remains under one gate. None
   under selected gates can join another old component. Choose a
   contributing component of positive weight. If it includes C its
   shallowest group stays H, which then predates Y's pass. Otherwise
   it lies inside an assigned child of H by step 1. Step 3 applies
   independently of the child chosen for containment.

Consequently a source chain maps to a target chain with possible
consecutive repetitions. Each height dominates the corresponding
source height. At a repetition it dominates **strictly** by step 3.
Read backwards, dropping repeated copies. Up to the first repeated
block all comparisons are nondecreasing, and the last occurrence of
that block already gives strict increase. Without repeats use ordinary
pointwise comparison. This proves the proposed word inequality.

## Independent checks and scope

I checked [the question](https://tlca.di.unito.it/opltlca/problem17.pdf)
and the scanned source above, including reduction 5 and Figure 3.1.
The source hash matches [the existing record](../sources/mendler.md).
The claim concerns the 1987 rule on open terms. No appeal to identity
on arbitrary closed data or to strict positivity is needed.

With Python 3.12.5 run
[`python3.12 -B experiments/global-feedback/frontier.py`](../experiments/global-feedback/frontier.py).
The typed Boolean example reuses a selector before and after the cut,
including self-application at its own type. Masking the shared selector
loses the residual. After separation the residual survives even with
a dormant captured occurrence. Masking the entire computation still fails.
The script checked 59,616 component cases, including 12,624 requiring
a detached contribution, and 9,209 legal word comparisons. Dropping
strictness gave 373 failures. A separate calculation from the children
up checked Z and the reader on 10,180 closed types through size ten,
and 51 [finite-layer controls](../research/claims/C028.md). I also
reran the three [original probes](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/experiments/global-projection)
from b5e7f4d in isolation. They passed 13, 16 and 16 checks.

**Correction to the search script in [09f9401](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/09f94016d8fdcb7a003b1b9279c174c4eaf2b010).**
Appending a height greater than one to the best child word alone
can miss a better chain. Put F(x)=∀y.(x→y)→y and T=∀x.F(x)→x.
In ∀g.F(g)→(Z(T)→g)→g the inner (2,1) gives (2,1,2), but its
prefix (2) gives the larger (2,2). All prefixes are valid because
they drop outer groups. Every smaller non-prefix stays smaller at
the first differing entry. So try every prefix of the best child
word. The proof uses the maximum over **all** chains and appends
only 1 in its Z calculation. I compared `profile` with direct
enumeration by [`column_cuts.words`](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b5e7f4dd3a402004fd724e2c9048f7ad7af813cd/experiments/global-projection/column_cuts.py).
All 30,540 original values (T, Z(T) and reader), the three iterators
and 51 layers agreed before and after. The six nested regressions
failed before and agree now.

In `formal/` with Lean 4.33.1 via `lake env lean --stdin`, I tested
the jump argument using the repository's F17.Conv. The syntax adds
a saved-expression node with an address. Visits expose variables
by head β steps and allowed jumps, check neutral arguments recursively
and open both kinds of fresh η tests. Erase the nodes while replacing
forbidden jumps by the closed **raw** term erasing to h h.
Replacement commutes with both lifts and both substitutions by induction.
Hence a visit using only allowed jumps gives raw conversion after
replacement (CutAudit.preserved, propext). This checks the syntactic
implication, without claiming a typing for h h in F. Column.noEscape
checked closure under the old-component and gate links given the
domain clique hypothesis. Column.positive checked extraction of a
positive class from a positive sum of signed votes on selected classes.
First.cover checked the unique first unentered gate assuming parent
closure. Row.binary, Row.exLeft and Row.exRight checked the finite-row
argument for arbitrary choice sets. Negation and ∃ suffice for ∀.

The passage from separated executions to such visits, the two games
and the general comparison remain mathematical arguments. These are
the priorities for further review. Keep the question open for review.
