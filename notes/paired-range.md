# A paired range test for the joint carrier

14 December 2026 · 17-AV · [Issue 99](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/99) · [First proposal](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/98#issuecomment-7690165035) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b414d0c0b10d688b8b6b892fd36c569b151222a0)

**Ordinary theorem.** For [the joint type T](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean)
below, there do not exist closed System F terms C and R of the following
types with the displayed open conversion. Both programs are arbitrary.

    P X = ∀Z.Z→X
    K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B
    Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A
    T   = ∀A.H A→A

    C : P T→T
    R : ∀Y.(∀X.(X→T)→(X→Y)→P X→Y)→T→Y
    R[Y] g (C p) =βη g[T] id (R[Y] g) p.

Here Y, g and p are free. This is an ordinary argument for a **single
carrier**. The proof is not a translation of the full TLCA question
into a fixed choice of T.

**Idea.** A test of κ[E] F q must say on which inputs F has to work.
It suffices to use the range of q, the bottom pair and, at T, one
special child. The two components of a value must come from the
same use of q. Otherwise checking F on a syntactic child would be
insufficient. The proof below uses a binary relation and a terminating
test for this particular application. It works even when F takes
its argument under new binders.

## Background used from the existing development

Use the graph interpretation of [C080](all-predicates.md) and
[C081](combined-calls.md), changing the predicate on the upper graph.
All graph arguments and results below are closed under entailment.
They need not be denotations of closed terms. Write 0 for the bottom
graph. It is a left zero for application. A predicate on graphs contains
0. The lower and upper evaluations of a term form a pair. Application is

    (f,F) · (x,X) = (f x, F x X).

A type argument supplies (tag(i), code(t)) with i a natural number and
t a closed type. The lower tag of any compound type is tag(0) = 0.
The structural type t is obtained by filling the free variables with
their assigned closed types, leaving local binders intact. These are
[Layered.val](../formal/FrontierResearch/Layered/Meaning.lean) and
[Tags.val](../formal/FrontierResearch/Tags/Meaning.lean). They respect
both β and η laws even for raw conversions between typed endpoints by
[Layered.sound](../formal/FrontierResearch/Layered/Sound.lean) and
[Tags.sound](../formal/FrontierResearch/Tags/Conversion.lean).
A test in this note imposes conditions on these existing evaluations.
It adds no term equality.

Write O(B) for the [ordinary lower test](../formal/FrontierResearch/Tags/Typing.lean)
at B under the indicated assignment of predicates to variables.
Arrows test all passing inputs. Universals test every lower tag and
every predicate, independently. Every O(B) contains 0. The lower
fundamental lemma applies to each such assignment separately.

Here are the precise graph operations used below.

* W is [Separation.read](../formal/FrontierResearch/FixedPrefix/Separation.lean).
  It applies a package at tag 1 to identity, identity and 0. It passes
  O(H A) at every predicate for A. Let S be the predicate
  `name (large a)`, functions from accessible trees to accessible trees.
* The record [pair(w,x)](../formal/FrontierResearch/PairedProbes/Record.lean)
  is nonzero and injective in w,x. Fix the closed marker type
  M = mark(large a,0), different from T because the
  [stamp](../formal/FrontierResearch/Layered/Probe.lean) is an arrow. For each i ≥ 2 use the
  [trial](../formal/FrontierResearch/CombinedCalls/Calls.lean) indexed
  by i−2 with marker number 0. Its upper graph Uᵢ, applied to a type
  argument, gives 0 unless both the lower index is i and the structural
  type is M. At a match its application to lower and upper handler
  values w,v gives pair(W,w), ignoring v. These are Trial.picks and
  reportAt. No observer for an arbitrary graph is postulated.
* The [open-step calculation](../formal/FrontierResearch/Layered/Test.lean)
  gives a closed upper step G which records the structural code, the
  two upper maps and the upper payload, in that order. The record is
  nonzero and determines all four entries. The upper identity I
  satisfies I x X = X. These are invoke, idAt and ExactStep.fields.
* T has no proper subtree closed on its own, by Joint.unsafeCarrier.
  Thus a compound expression that fills to T already is T, by
  [rigidN](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean).
  This does not apply to a variable.

## The binary test and permission for an instance

A choice for a type variable comprises t,i as above, a primary
predicate B, a sequence B₀,B₁,… eventually equal to B, and a relation
V on pairs of graphs containing (0,0). A term passes at a type if its
lower component passes O in the primary and in every row, and its pair
passes the relation at the type. It is the **same lower value** at
every row. Variables use their assigned relation. Inductively define
the relation at the other types as follows.

* At an arrow, applying the pair to any passing argument pair must
  give a pair in the relation at the codomain.
* At a universal, application to the type argument of any permitted
  choice must give a pair in the body relation at that extended
  assignment.

Neither clause includes a test of the lower function alone. This
is supplied separately by O. All the relations contain (0,0), by
induction. Use only finitely many variables in each context, so a
common eventual bound exists for its columns.

Fix v = (v₀,v₁), the denotation of C p at p = (0,0).
Use the following permission rules throughout, independently of
the recursion defining the relations.

1. At i = 0 and t different from T, impose no further restriction.
2. At i = 0 and t = T, permit either of the following.
   * B and every row are O(T) and V contains v.
   * V contains (0,Uⱼ) for some j ≥ 2.
3. At i ≥ 2 require t = M, primary S and all rows S except row i−1,
   which is All. Require V to contain (0,pair(W,w)) whenever w ≠ W.
   No choice has i = 1.

Here All is the predicate containing every graph. The restriction on
type arguments in this binary test does not restrict the ordinary
lower test. In particular the lower interpretation still uses tag 1.
There is no circularity. The choices mention v as a fixed pair of
graph values, not the assertion that v passes.

**Permission lemma.** Suppose v belongs to the relation at T.
Then every actual type instance gives a permitted choice, with its
actual tags, primary and row interpretations, and relation.

For a variable take its existing choice. A compound has lower index
zero. Its sequence of ordinary interpretations is eventually its
primary interpretation since the free variables have this property
and interpretation depends only on them. If the structural type is T,
rigidity gives literal T and therefore the first alternative in rule 2.
The lemma follows.

**Typing lemma under this hypothesis.** The value pair of every
well-typed term in a passing environment passes its type. For the
lower component use ordinary typing in each assignment. For the pair
use induction on typing. Applications and term abstractions use the
arrow clause directly. For type introduction extend all assignments
by a permitted choice. Old input tests do not change since their
types omit the new variable. For type elimination use the permission
lemma and substitution. More explicitly, interpretation of B[E/X]
agrees with that of B when X is assigned the tags, lower predicates
and relation of E. For the ordinary tests this is Tags.substitute.
For the relation it follows by induction on B. Variables read their
assigned data. In the arrow case use both the ordinary substitution
equalities and the input and output induction hypotheses. At a
quantifier rename its binder away from E, then test the very same
choices on both sides. Permission depends only on the choice and v.
This proves substitution, including weakening by an unused choice,
without any claim that the two components can be mixed independently.

## Why membership of v suffices

First, no pair (x,Uᵢ) belongs to the relation at T, for any x.
Test T at rule 3 with index i and choose the relation which rejects
exactly the pairs with upper entry pair(w,w) for any w. In symbols
it is {(x,X) | ∀w, X ≠ pair(w,w)}, with **no** condition on x.
Injectivity
and nonzeroness make this legal. Supply (W,0) at the handler type.
The lower tests pass in every row. The arrow relation passes since
every output has upper entry 0. The result of applying Uᵢ has upper
entry pair(W,W), which is rejected.

Now suppose v belongs at T. Apply the typing lemma to R. For Y
use a closed structural type different from T, index 0, primary and
all rows the tree predicate. Use the relation excluding exactly those
pairs with upper entry

    target = record(code(T), I, r, 0),

where r is the upper value of R[Y] g when the step pair is (0,G).
The choice is legal. The value r depends on tags and graphs alone.

The step (0,G) passes. The ordinary tests are immediate. If an
application of G gave target, its structural type input must be T,
its upper first map I and its upper recursive argument r. In rule 2
the second alternative is impossible. Otherwise apply the first map
to (0,Uⱼ), passing at X since 0 passes all ordinary predicates.
Its result would be in the relation at T with upper entry Uⱼ.
In the first alternative v passes at X. Thus the recursive argument
applied to v passes the Y relation. Its upper result is r v₀ v₁,
which equals target by the assumed open equation, precisely the
[calculation Layered.equation](../formal/FrontierResearch/Layered/Test.lean).
This too is impossible. Hence the step passes.

Applying R to this step and v now gives the same contradiction.
It remains to prove the asserted membership of v. We cannot use
the conditional typing lemma for that purpose.

## What inputs a constructor can see

Choose **any** permitted instance for A and passing h:H A. We must
show that the pair for C p[A] h belongs at A, starting with p at the
bottom pair. Fix an index i ≥ 2 larger than A's lower tag and large
enough that A's row i−1 equals its primary. This i and this A stay
fixed. In particular they are chosen before any other variables below.

Consider terms of **atomic result**, meaning a type variable, in the
following enlarged contexts. All atoms have permitted choices. All
letters stand for distinct variables or rigid names, with as many
copies as needed. Except for the indicated special child, all entries
must pass their types. This means **both** the binary relation and
every lower test, primary and rows. In particular this is required
of each rigid h, a, b, l and κ. No other free inputs are allowed.

| Input | Permitted type or value |
| --- | --- |
| Original handler | h:H A |
| Fresh input | y:J for any atom J |
| Maps | a:J→A and b:A→J |
| Operations | l:L J and κ:K J |
| Silent input | any type with pair (0,0), including the original p |
| Special child | n:T with pair (0,Uᵢ) |

The lower component of every entry passes its ordinary tests,
including the child. Therefore every typed subexpression in the
context passes all ordinary tests by lower typing. In this assertion
a subexpression with additional bound variables is considered after
supplying ordinary passing inputs for them. We do not yet assert
the binary relation for arbitrary expressions.

### A lower handler cannot trigger equality

Suppose J has lower tag i. Rule 3 gives it primary S and row i−1
equal to All. In the stated context, for every typed m:H J the lower
value of m differs from W.

Here are the details of the extension from the four-variable
[Rows.single](../formal/FrontierResearch/AllPredicates/Single.lean).
Use [Refine.typing](../formal/FrontierResearch/AllPredicates/Sound.lean)
at parameter zero. Use the original primary assignment as its extra
assignment δ. For its ordinary assignment π change **only J** to All.
Compatibility requires agreement at tag 1, satisfied since the only
change has tag i ≥ 2. Type variables with the same tag are still
distinct. A is different from J.

Recall the [extra predicate](../formal/FrontierResearch/AllPredicates/Refine.lean).
On variables it uses δ. An arrow tests inputs passing both the ordinary
π and extra tests. A universal accepts arbitrary pairs of predicates
at each tag, requiring equality at tag 1. Every ordinary and extra
test contains 0. Verify both input conditions.

* A silent input and the lower component of each child are 0.
  A variable of atomic type keeps its old extra test and its ordinary
  test can only weaken.
* At h and at maps involving atoms other than J, the old ordinary
  test suffices. For h in particular every tested package passes
  the unchanged ordinary Q A test and the result is required at A.
* A map J→A sends **every** closed argument into the primary at A
  by the original row i−1. This gives both new tests. A map A→J
  already sends every ordinary A input into the old S.
* At K J and L J the ordinary result test All is automatic.
  The extra test follows from the original S test by
  [Refine.iter and Refine.operation](../formal/FrontierResearch/AllPredicates/Transfer.lean).
  The same K transfer works at any unchanged atom. At an unchanged
  L the input hypotheses include the old ordinary tests and the
  final atomic predicate is unchanged. These statements can put the
  relevant atom at index zero by renaming. Equivalently unfold K,L,
  which contain only that one free atom.

The hypotheses of Refine.typing thus hold for **every** entry.
Consequently m passes the extra H J test. W fails that test by the
last calculation of Rows.single. Specifically, the signal package
Cofinal.probe 0 passes the ordinary Q All test and the extra package
test by [Refine.passes](../formal/FrontierResearch/AllPredicates/Miss.lean)
at the description of S. W uses both identities at tag 1. Applied
to the signal package and then 0 it gives a nonaccessible value by
Cofinal.fire and Cofinal.runs. This contradicts membership of the
output in S. This last calculation does not depend on the length
of the input context. The same argument works one J at a time.

[PairedRange.miss](../formal/FrontierResearch/PairedRange/Slots.lean)
checks the comparison for an arbitrary finite term context. Put J at
type index zero by renaming, lifting across local binders. Give A a
positive index. This permutation is on variables, not tags. It renames
the two predicate assignments and tags together, so it preserves
typing, the ordinary judgments and evaluation by structural induction.
In the file, Slot.toOld records exactly the totality proved from row
i−1. The lower part of each special child is covered by Slot.silent.
The [controls](../formal/FrontierResearch/PairedRange/Controls.lean)
put W itself at an old handler type. A local package call still cannot
copy W at J. Moving that single handler entry to H J allows the
variable to copy W directly. The latter context passes ordinary
typing and fails the extra entry restriction.

## Justifying the induction on tests

Regard the free type names as inert atoms and the term parameters as
rigid symbols. Ordinary β of both kinds may be used everywhere.
For induction only, allow the following additional contextual steps.
The letters on the left for h,l,κ refer only to the indicated symbols,
never arbitrary terms of those types. A new J or Z is a fresh atom.

    h v        → v[J] a b l           a:J→A, b:A→J, l:L J
    l p r      → p[Z] z               z:Z
    l p r      → r κ                  κ:K J when l:L J
    κ[E] F q   → F (q[Z] z)           z:Z
    κ[E] F q   → F silent_E           silent_E:E
    κ[J] F q   → F y                  y:J for a rigid atom J
    κ[T] F q   → F n                  n:T a special child.

These steps are **not** conversions or assertions about the value
of the expression on the left. They provide smaller tests of its
arguments. Only ordinary β is used for equality.

**Termination lemma.** Every typed term over this alphabet is strongly
normalizing for the displayed steps and β. For this lemma one may
allow all names of the right sorts in the rules, even already used
ones. Thus no step is lost if substitution changes freshness.
The silent symbols have type indices and substitution acts on them.
Rigid atoms are distinct from bound type variables, so a rule at
a rigid atom persists under substitution, as does the one at closed T.

Use candidates of raw terms as in the [termination proof](open-payload.md#a-terminating-auxiliary-reduction),
with **no restriction** on an instance. Here SN means the raw terms
with no infinite reduction in this enlarged system. A candidate is a
subset of SN closed under reduction and containing every neutral whose
one-step reducts it contains. Neutrals are all terms except abstractions
of either kind and h, l, l p, κ, κ[E], κ[E] F. Thus adding one
elimination to a neutral creates no new root step. A saturated test
is itself neutral. Every candidate contains the inert symbols and
variables since they have no reducts.

This interpretation concerns syntax alone. It has no graph values,
rows, or relation V. Assign a bound type variable a pair (D,X) of a
closed type (possibly with rigid atoms) and **any** candidate. Use
X for the variable and SN for each rigid atom. Interpret D₁→D₂ by
terms mapping every member of the first candidate into the second.
Interpret ∀X.B by terms u such that u[D] belongs to the interpretation
of B for every assigned pair at X. Both operations give candidates.

* Apply an arrow member to an inert variable to see it is in SN.
  A step of the member induces a step on each application, proving
  closure. To expand a neutral, apply it to any candidate argument.
  Induct on that argument's reductions. A step in the neutral is
  covered by the assumption on its reducts. A step in the argument
  uses induction. The application is neutral and has no root step.
* At a universal, test one rigid atom and SN to get normalization.
  For closure use reduction under type application. For expansion
  the applied neutral has only the reducts from its function part.

The application clauses directly account for partial prefixes.
In particular, to prove κ[E] F in the arrow candidate, prove
κ[E] F q in SN for every q in the specified reader candidate.
Do not use neutral expansion at the partial prefix. For each of
the following saturated terms induct on the lexicographic product
of the reductions of its candidate arguments. A step inside an
argument uses closure and this induction. The only other steps
are at the root.

1. To prove the **symbol** κ belongs to the candidate for K J the
   goal, by definition, is the following implication for each closed
   tag E, candidate X and raw terms F,q.

       F ∈ X⇒SN   and   q ∈ ⟦∀Z.Z→X⟧   imply   κ[E] F q ∈ SN.

   Here X⇒SN denotes all terms mapping X into SN. The second premise
   means q[D] z ∈ X for every tag D, candidate Y and z ∈ Y. In this
   paragraph the brackets denote a syntactic candidate, not a pair
   of graphs. Thus F maps X to SN **by hypothesis**. It is not
   inferred from typing at E→J. Each silent argument belongs
   to X, as do the possible y and n. Also q[Z] z belongs to X by
   the universal test at Z and SN. Thus every root reduct belongs
   to SN.
2. For l:L J both root reducts are in SN. The first uses P J at Z
   and the second uses the just-proved membership of every such
   κ. In particular r κ is already in SN, including sequences that
   expose another iterator test after β steps.
3. For h:H A test the package at the new atom J and SN. The maps
   are inert and l passes by step 2. The result belongs to SN.

The ordinary substitution induction for typing now applies. To make
the well-foundedness detail explicit, there need be no finite bound
on the number of fresh choices. Use induction on the reduction
relation on SN, and its lexicographic products for several arguments.
For a β expansion induct first on the contractum and then on the
argument. A body step persists after substitution. An argument step
gives a nonempty reduction sequence of the contractum or leaves it
unchanged if erased. In the latter case the argument decreases.
Type β needs just the contractum. In each case neutral expansion
proves membership of the redex. The ordinary candidate substitution
lemma for types follows by structural induction with unrestricted
pairs. More explicitly, for B[E/X] assign X the closed type obtained
from E and its candidate. The variable case reads this assignment,
arrows use the two equalities, and a renamed quantifier ranges over
the same unrestricted pairs. Thus the typing induction substitutes
candidate members for term variables and closed type tags for type
variables. The abstraction cases use the expansion argument above,
and elimination uses the defining clauses and type substitution.
The cases of rigid symbols were just proved. In particular when
the typing induction reaches an actual κ[E] F q, instantiate κ's
universal candidate with the **canonical syntactic candidate for E**
under the current assignment. The two argument induction hypotheses
supply precisely the two premises above for that candidate. We never
need an arbitrary well-typed F:E→J to take members of an unrelated
candidate to SN. The noncanonical relation chosen later for the
graph test plays no role in termination.

Assign free term variables to themselves. Free type names in our
tests are already rigid. This proves the termination lemma.

It is also legitimate to pass to proper subterms. An infinite chain
using reductions and taking subterms either ends in an impossible
infinite descent by size or contains infinitely many reductions.
In the latter case retain the discarded contexts and perform those
reductions inside them, contradicting strong normalization.

## Which contexts occur

The following closure check is essential. An arbitrary subterm of
a constructor can occur under a binder of type H J and need not
satisfy the lower comparison. We only visit certain sequents,
meaning a context and a complete term with its result type.
Start with C p[A] h at result A. The closed C contributes no free
variables. The context consists of A, the silent p and the passing h.
From any visited sequent take only the following successors.

| Current expression | Next complete term | New free inputs |
| --- | --- | --- |
| Any ordinary β step anywhere | the whole reduct | none |
| Map applied to u | u | none |
| h v | v[J] a b l | J, maps to and from the original A, l:L J |
| l p r | p[Z] z or r κ | Z,z:Z or κ:K J |
| κ[E] F q | F (q[Z] z) or F silent_E | Z,z:Z or the silent input |
| κ[E] F q at an atom E | F y or q[Z] z | y:E or Z,z:Z |
| κ[T] F q | F n | the special child |
| n[J] m at a hit | no successor | apply the lower comparison in the current context |

The other heads have no successors. All successors have atomic
result. The first row uses subject reduction in the **unchanged**
outer context. Every other row is a displayed test or a proper
subterm of the term or test, with exactly the free parameters
shown. In the last row m is an argument at the outermost spine.
Its judgment has exactly the context of n[J] m, even if m contains
new abstractions. No judgment for the body of such an abstraction
is used as a successor. These observations prove by induction on
the number of visits that every visited context has only the listed
inputs. The fresh names take passing pairs supplied by the test,
except for n with its prescribed value. The silent symbols pass by
bottom. The cases below verify the list of heads and the particular
successors needed.

In particular, at compound E no successor replaces an arbitrary
argument by a fresh name of type E. To check this for a range
element, its witness is a choice for Z and a passing pair for z.
Take fresh Z,z with that assignment. The **original** q is still
a subterm of the current application. Its free variables have the
same values in the extended context, so q[Z] z denotes the witness
pair. The test is literally F (q[Z] z). For the other two alternatives
the terms are F silent_E and, only at T, F n with the prescribed
value. The case using arbitrary y occurs only at an atom. This
exhausts the definition of the range below and proves the required
restriction at the only place a general E is tested.

Thus, if the last row is reached, the original A has tag less than
i and cannot be J. The only possibly nonzero free handler is h:H A.
The same holds even if many tests have introduced atoms with tag i.
No arbitrary H J, Q J, P J or higher function is introduced. For
example a redex (λk:H J.n[J] k) u is tested after contraction as
n[J] u in the original context. Testing its body with an arbitrary
value for k would be invalid, precisely as the control above shows.

## The atomic result lemma

Every term of atomic type in a context from the table has a pair in
the relation at that type. Use the induction just justified, for all
allowed valuations of the parameters. If an ordinary β step is
available, take it. Its graph values agree and typing is preserved.
Otherwise the term is neutral. Since its type is atomic, the following
cases exhaust the possible heads.

The induction assertion ranges over **atomic results in the listed
contexts only**. The order used for induction is defined on all terms.
It is never necessary to assert the induction hypothesis for all
subterms. In particular, no recursive call here strips a λ and puts
an arbitrary bound variable in the table. For example the body of
λr:E→J.r t could have the extra head r. When this abstraction is F,
the proof first forms F u for one of the specified u. In this
example the reduct is u t. If the body instead wraps r t in an
old map b, the reduct b (u t) is handled by the map case below,
which calls induction on u t. Similarly a bound head in λu:∀X.X→J.u[J] y
is dealt with by application, never by assuming this body in a context
extended with an arbitrary u. Reducing under a binder by ordinary β
uses soundness for the entire term. It needs no relation for its body.

Write ⟦u⟧ for the pair of graph values of u. At each rigid head
other than a special child we have the **input hypothesis** that
its pair passes. In particular, for a passing function f:D→E,

    if ⟦u⟧ passes D, then ⟦f u⟧ = ⟦f⟧ · ⟦u⟧ belongs at E.

This is the arrow clause and the definition of evaluation. The
smaller tests establish the antecedent. No rule for a rigid head
identifies the pair on the left of a test step with the pair on
its right. In particular a constant function is allowed.

* An atomic input has no elimination and is already related. A silent
  symbol with any eliminations gives the bottom pair. A map must have
  exactly one argument of atomic type. Use induction on that argument
  and the map's arrow test.
* At h v the needed input test for v is Q A. Choose an arbitrary
  instance J and any passing a,b,l at the displayed types. The
  smaller test v[J] a b l gives exactly the required relation at A.
  Evaluation of this test is the application of ⟦v⟧ to those
  four arguments in order. The universal and three arrow clauses
  thus give the relation for ⟦v⟧ at Q A. Lower typing supplies
  its remaining tests. **Now apply the arrow hypothesis on h** to
  ⟦v⟧, obtaining the relation for ⟦h v⟧.
* At l p r the two obligations are P J and K J→J. Use p[Z] z at
  every permitted Z with every passing z to establish the universal
  and arrow clauses for ⟦p⟧. Use r κ for every passing κ to establish
  the arrow clause for ⟦r⟧. Lower typing supplies all ordinary
  obligations. Apply the two arrow clauses on ⟦l⟧ to these inputs.
  The names supplied by induction in these cases have arbitrary
  passing values. We can choose fresh names since the term and
  context are finite.
* At a special n, the result must begin n[E] m. The lower evaluation
  is 0 throughout. Unless both tags match, the upper evaluation is
  0 after the type application and stays 0. On a match E is an
  atom J, since compounds have lower tag zero. No more arguments
  follow m because J is atomic. By the lower handler comparison,
  the lower value w of m differs from W. The output pair is
  (0,pair(W,w)), related by rule 3. The upper value of m need only
  be closed, which holds for all terms in these environments.
* The iterator case κ[E] F q requires both arguments exactly, since
  its result is atomic. It is the case below.

### Choosing the relation for the iterator

**Elimination at K.** Write U for any permitted choice with the same
two tags as E. In the extended assignment X↦U assume ⟦F⟧ passes
X→J and ⟦q⟧ passes P X. Then ⟦κ[E] F q⟧ belongs at J. Indeed the
universal clause on the given pair ⟦κ⟧ supplies the relation at
(X→J)→P X→J in this assignment. Applying the two arrow clauses
gives membership at J. Because J is an old atom, its relation is
unchanged. The evaluated application uses precisely the tags of E
and the two argument pairs, regardless of the choice of U. This
is a direct consequence of the type K J. It would not give the
same conclusion at a result type depending on X.

Use this lemma below. We never infer that the new relation at X
agrees with the canonical relation at E. Only the **ordinary lower**
substitution equalities are needed to transfer lower typing.

If E is an atom, use its assigned choice, **even when its structural
type is T**. The syntax remains atomic. The assigned relation may
include values far outside the range of q. Test F on any passing y:E
using the smaller test F y. Test q on a fresh Z,z by taking the
subterm q[Z] z of the reduct F (q[Z] z). Its result E is atomic.
These are exactly the arrow and universal obligations.

If E is compound, keep the actual closed structural type and lower
tag zero, with the primary and all rows computed at E. The ordinary
tests of F and q at these choices follow from typing and ordinary
substitution. For the relation at the instance choose the following
set V of **pairs**, instead of taking the canonical relation at E.

1. Include (0,0).
2. For each permitted choice at a fresh Z and **every** passing
   input pair z = (x,X) at Z, include ⟦q[Z]⟧ · (x,X). The pair
   z can be supplied by a rigid name. There is no definability
   requirement. Both components must use this same choice and input.
3. If E is literally T, include (0,Uᵢ) with the single index chosen
   before the induction.

This is a set of closed pairs. Its definition uses the fixed graph
evaluation of q and permitted choices for Z. Those choices are
specified before V is constructed. If the structural type is T then
E is T by rigidity, so rule 2 of the permission policy holds by
the probe alternative. Otherwise rule 1 applies. The columns are
eventually constant by the same argument as in the permission lemma.
This use of the policy does **not** assume membership of v.

The test of q at the instantiated reader type now holds by part 2
of the definition of V. The test of F takes any pair in V passing
the lower tests. Part 1 is checked by F silent_E. For part 2 choose
the witnessing fresh atom and input and use the smaller test
F (q[Z] z). This application has the very same lower and upper
arguments as the chosen pair. The new names do not affect the
valuation of F or q. For part 3 use F n with the indicated special
child. All three tests have the atomic result type of κ[E] F q.
They add only inputs from the table. Hence the arrow test of F
holds and we may apply κ. This proves the lemma.

Applying the lemma to C p[A] h supplies the missing relation at A.
As the choices at A and h were arbitrary and C p already passes
the lower tests, v belongs at T. The open-step argument now rules
out the proposed conversion.

## Example and verification boundary

Let E = I→T with I = ∀X.X→X. With n a special child, consider

    q = ΛZ.λz:Z.λw:I.n
    F = λu:E.b ((u ι)[A] h)
    κ[E] F q

where ι denotes ΛX.λx:X.x of type I and b:A→J. The term
returns J. An arbitrary u:E could expose a whole T. The range test
instead requires F on the silent symbol and on q[Z] z.
In the first case b receives bottom and its arrow test suffices.
In the second the term reduces to b (n[A] h), a miss at the
original A. For a separate example at literal E=T take

    q′ = ΛZ.λz:Z.n          : P T
    F′ = λu:T.b (u[A] h)    : T→J.

The extra test F′ n is exactly this same miss. These calculations
test F and F′. They do not claim that κ reduces by System F
conversion to either answer.

A reader suggested another check. Use a:J→A, b:A→J and

    E = I→A
    q = ΛX.λx:X.λi:I.n[A] h
    F = λu:E.b (u ι)
    e = a (κ[E] F q).

No literal instance at T is written. Substituting the iterator
ΛX.λf:X→J.λp:P X.f (p[Z] z) exposes a (b (n[A] h)).
Substituting T for A in the syntax could now expose n[T]. Our
test never assumes that an instance written as a variable stays
different from T in the structural evaluation. Even when A and J
both have structural type T and the maps pass as identities,
the original tag of A differs from i by choice. The trial on n
still misses at A. For arbitrary κ the range test requires only
F on bottom and on the actual paired outputs of q. In this example
the latter reduce to the same use of n[A] h. Any additional
application with E a variable uses its given choice as above.

The [request family](../formal/FrontierResearch/CombinedCalls/Family.lean)
is covered whenever it is typed, including an arbitrary request
under new binders. This resolves the restricted question of
[issue 98](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/98) as well. [C082](literal-test.md)
tests blanket permission before establishing membership. Here
permission for all compounds is proved only after the atomic test,
which made its own choices at κ. A literal instance is allowed.

The [second proof in Lean](filtered-pairs.md) establishes the entire theorem without relying on the auxiliary reductions in this note. The existing Lean proofs cover graph operations and conversion
soundness, ordinary lower typing, rigidity, the trial calculations,
the extra predicate typing and transfer lemmas, and the signal
calculation. The extension of the lower comparison to many slots is
also checked as stated above. The [subsequent Lean proof](paired-law.md)
checks the binary relation, permission from membership, the implication
for the full law, and the iterator range test. Termination, use of the
row to obtain totality in every visited context, and the induction
establishing membership remain ordinary arguments. This argument concerns the joint
carrier only. Its list of input heads comes from Q, L and K. In a
different carrier a new input may itself supply an arbitrary handler
at the late type. No proof here excludes that case.
