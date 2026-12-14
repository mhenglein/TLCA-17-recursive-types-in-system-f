# Full recursion at the standard iterator type for H

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7706255787) · Base `ba6946c62218a08819a0ed4b24407d47b4afc8ae`

## Result

The [Lean proof](../formal/FrontierResearch/IteratorH/Result.lean)
excludes **every** closed typed constructor and full recursor at the
standard Mendler iterator type M for H. It also excludes a pair of
closed typed maps from H(M) to M and back whose composite on a variable
of H(M) is the identity by βη conversion. Both types of map have
inhabitants separately. The usual constructor still implements iteration.

This excludes the full H rule and the H retraction at every closed N
for which M is a retract of N and N is a retract of M. Neither direction
of retraction is assumed for an arbitrary proposed carrier. The general
problem remains open.

[Review](../reviews/iterator-h.md) · [Checks](../results/iterator-h/checks.md)

## Proposed route before formalization

Take H(X) = ∀B.(∀Z.(Z→X)→(Z→B)→P(Z)→B)→B with P(Z) = ∀D.D→Z.
Put S(X,B) = ∀Z.(Z→X)→(Z→B)→P(Z)→B, K(A) = ∀X.(X→A)→H(X)→A,
and M = ∀A.K(A)→A from [C109](../research/claims/C109.md).
Can *any* closed constructor and full recursor at M implement the
open law? Try arbitrary constructor and step domains. The original
constructor computes the iterator equation and fails full recursion.
No arbitrary-program exclusion at this type follows from that alone.

Use [C095](../research/claims/C095.md) and [C097](../research/claims/C097.md).
Force every permitted relation at M to contain the actual pair of
constructor values at bottom with legal lower values, or a probe. The
probe at index j fails at every lower partner by testing at a private
label against one fixed lower handler k. It passes in a second
interpretation which requires an extra lower test excluding k. M is
rigid. The probe lets us type the actual constructor in this second
interpretation. To exclude all recursors, transfer each old K(A) handler
to the second interpretation after choosing j above its exceptional
rows. Use identity on the probe and the recursive call on the actual pair.

At a private answer give k the bottom-only predicate. It may read its
H(X) input at the exceptional lower code 1 and apply its X→A argument
to the returned child. Ordinary lower typing supplies the expected
result. In the extra lower test at that answer the first predicate is
total and the second bottom-only. Use separate X predicates and a
payload replying only at code 1. The extra lower relation forces the
two hidden answer predicates to coincide there, so the payload can
answer from the first test alone.

Reserve even rows for private choices, with all other rows eventually
equal to the primary predicate. At X give the first handler test a
modified column. For an ordinary tag put the extra lower predicate at
one unused odd row after both A and X have stabilized. For a private
tag leave the column unchanged. Map and H arguments pass this row by
their extra lower tests. The map carries both extra tests on its input
when needed. For an old S(X,B) lift the choice B back to the new policy.
At an ordinary tag use total as extra lower predicate, and the old odd
row as the refined predicate. Free the odd row in the new B column.
At a private tag keep B's column, using total only at the chosen j for
the extra lower test. Test S in the refinement on the intersection of
the two Z choices. P(Z) works on this intersection because its replies
are tested with all input graphs. Lift a new Z to the old S by putting
the intersection of its extra predicates on the unused row when
permitted. Check every actual choice, including compounds filling M.
Failures of this transfer are a possible counterexample to the method.

Check positive iteration, the failed local comparison, imports, both open
equations, axiom coverage, clean replay, independent review and current
main. Keep the [source problem](../research/problem.md) separate from
this one carrier.

## The two interpretations

Use the [paired evaluation](../formal/FrontierResearch/Layered/Meaning.lean)
and the [first relation](../formal/FrontierResearch/PairLaw/Relation.lean)
of C095. The same expression has an ordinary graph and a second graph
that can also see its ordinary inputs. At an application start with a
closed lower graph x and a closed upper graph y. The lower function
takes x, the upper function takes x and y. At a type argument the
lower graph receives a numerical code. The upper graph receives that
code and the structural code of the closed type. The lower code for
a compound is zero. All observations concern equality of graphs as
token sets. No graph equality is converted back into syntactic equality.

The first interpretation uses a primary predicate p on lower graphs,
a sequence e of predicates on those same graphs, and a relation q on
graph pairs. Each predicate contains bottom and q contains the pair
of bottoms. When testing an arrow, require the **same** lower argument
to pass the primary and every row, and test the input pair in the
relation. At a universal consult the permitted choices. Each column
e is eventually constant at p. The lower tests themselves are ordinary
[Tags](../formal/FrontierResearch/Tags/Typing.lean) tests with unrestricted
numerical codes.

An ordinary choice has code zero. A private choice for k has numerical
code k+2, one fixed structural label different from M, primary predicate
{⊥}, and {⊥} on every row except 2k, where every graph passes.
All intervening odd rows are available for the purpose below.

The [second interpretation](../formal/FrontierResearch/IteratorH/Relation.lean)
also requires two lower tests at the very same argument. The first uses
ordinary membership at b. The second uses the
[refined test](../formal/FrontierResearch/AllPredicates/Refine.lean)
at (b,d). Its variable test is d. Its arrow inputs need both ordinary
and refined membership. It quantifies over pairs of predicates with
equality required at numerical code 1. At other codes both predicates
are independent. In the second interpretation a type choice must be a
permitted first choice after filtering its relation. The filtered
relation requires q together with b and d on the lower member.

Fix one private index j for a whole second typing proof. At the
selected private choice b is total and d is {⊥}. At other private
choices b = p, with d either p or total. A compound in the program
has code zero. Variables carry their prior permissions. In particular
code 1 is absent at every actual instantiation. The usual typing
induction thus obtains the two extra lower tests from the actual
term and environment, including under type abstraction.
[Typing](../formal/FrontierResearch/IteratorH/Typing.lean) isolates
the assumptions on the policy, including permission for every compound
choice. No restriction on the size of instantiations is used.

### A handler that fails the extra test

[Open](../formal/FrontierResearch/IteratorH/Open.lean) checks a term
of K(A) with one free type variable A and no free term variables.

    w = ΛX.λf z.z[A] (ΛZ.λj r p.f(j(p[I] id)))

Here I = ∀V.V→V. Take its lower graph with the free variable assigned
code 1. Ordinary typing gives membership for every predicate on A.
But it fails the refined test at A with total and {⊥}. This use of code
1 constructs a semantic input. It is outside the compatibility premise
for the refined typing theorem.

Take X with total and {⊥} and take f to be identity. For z use a graph
that is bottom except at answer code 1. There it asks the supplied
handler at code zero, giving the greatest graph as first map and bottom
for the other arguments. The ordinary test at H(X) passes since the first
predicate at X is total. In the refined test at code 1 the two answer
predicates must agree. The ordinary test thus gives the required answer.
At every other code the result is bottom. But w on those inputs returns
the greatest graph, which fails {⊥}.

### Passing the nested handler

The comparison begins at the outer answer A. Choose j so this is not
the private choice for j. Keep A and the rows, set b = A and d total.
The old lower handler passes both extra requirements, since K ends in
A. It remains to pass the same handler pair to the second interpretation.

For X take any new choice (p,e,b,d,q). After both the X and A columns
have stabilized take one odd row s. Keep X's primary predicate and
filter its relation. For an ordinary X put b at row s in the old test.
At private X keep the original column. The function from X to A passes
the altered row by its extra ordinary test. Its pair needs the original
row too. At row s the original predicate is just p. The H(X) input
passes the altered lower row for the same reason. These are the
outer steps of [Transfer](../formal/FrontierResearch/IteratorH/Transfer.lean).

An old answer B for H has column E. To give that answer to the new
test, keep the relation and primary predicate. For an ordinary B set
the new row s to total. All other rows stay unchanged. Use total as
the extra ordinary predicate of B if B is ordinary or is the selected
private choice. Otherwise use B's primary predicate. Use E(s) as the
refined predicate. The [row rules](../formal/FrontierResearch/IteratorH/Rows.lean)
justify these changes even if the structural argument is M.

Now take an old S(X,B) handler. The ordinary term tests on this graph
are unchanged off s. On s use total or the primary test. At the extra
ordinary test only a private B different from the selected one needs
attention. If X is ordinary, use the altered row s. For a private X
different from the selected one use the primary test. For the selected
X use row 2j, where X is total but B still has its primary predicate.

For the refined test use the old S handler at row s with the intersection
of the two predicates on Z. The two maps work there by their ordinary
and refined input tests. Every reply of the reader P(Z) belongs to the
intersection, since we can test its argument at total in both positions,
even at code 1. See [Lower](../formal/FrontierResearch/IteratorH/Lower.lean).

Finally check that the paired S handler passes. Give it a new Z choice.
Keep the filtered relation at Z in the old test. At ordinary Z take
the intersection of the original row s with **both** extra predicates.
At private Z the original row s already implies both. An initial attempt
using the two extra predicates alone failed. The old pair of maps needs
the original row to invoke the new test on the very same argument.
Retaining the original condition gives that fact, and the reader
supplies all three conditions. The innermost universal of P is lifted
without any row change. [Step](../formal/FrontierResearch/IteratorH/Step.lean)
checks the maps and the reader at this single choice.

### The policy and its two witnesses

Write a pair of ordinary and upper graphs as (x,y). In
[Criterion](../formal/FrontierResearch/IteratorH/Criterion.lean) fix
the graph w above and any typed constructor C with codomain M. Write
a for the pair obtained by applying C to the two bottoms. At the
structural label M impose the following disjunction on every choice.

* The primary predicate and every row accept the lower half of a,
  and q accepts a.
* For some j, q accepts (⊥,probe(j)).

At a private choice k require q to accept (⊥,pair(w,x)) for every x
different from w. In particular a relation testing inequality of the
two recorded values in its upper graph is allowed. The private
structural label differs from M. The extra condition at M only
requires a witness already passing the primary and all row tests.
Thus a change of row or relation that preserves all such supported
pairs preserves that condition. The proof uses this fact in
[Admission](../formal/FrontierResearch/IteratorH/Admission.lean).

The probe replies at the private choice j alone. There it reports
the pair of w and the **lower** handler it received. It returns
bottom elsewhere.

1. In the first interpretation the probe fails at M with *every*
   lower partner. Use the inequality test at j. Give it w with upper
   partner bottom. Ordinary membership holds for every row and the
   paired handler has upper output bottom. The probe reports (w,w).
2. In the second interpretation for j, the probe paired with bottom
   passes M. At j a legal argument must pass the refined test at
   (total,{⊥}), so its lower handler differs from w. The upper
   output is therefore required by the old private choice. This
   works at every permitted relation. Every other choice receives
   bottom.

If a compound type in the program becomes M after substituting closed
types for its free variables, it was literally M. This is the rigidity
calculation `rigidM`. Hence the second witness licenses every compound
choice in the second typing proof. It requires no prior membership
claim about C. For each outer numerical code i in the first test
choose j = i+1, so i differs from j+2. Apply second typing to C on
the two bottoms, use the same answer as in the first test and pass
the handler as above. This proves membership of a in the first
interpretation. The first witness now licenses every compound choice
for the first typing proof.

### Applying the open equation

For any constructor input type U and any step payload type V under
the binders Y and X, assume closed System F terms of types

    C : U → M
    R : ∀Y.(∀X.(X→M)→(X→Y)→V→Y)→M→Y.

The [open law](../formal/FrontierResearch/Algebra/Law.lean) asserts
conversion of two expressions in the fresh result type Y and the
variables g and p.

    R[Y] g (C p) =βη g[M] id (R[Y] g) p

The intended instance uses U = H(M) and V = H(X). The stronger
syntactic exclusion needs no relation between U and V. It makes no
claim about which other instances define well-typed source equations.

Apply first typing to R. Use a fresh result label whose relation
excludes exactly one upper record. Take the lower step to be bottom
and the upper step to record its upper arguments. The
[recording equation](../formal/FrontierResearch/Layered/Test.lean)
identifies the forbidden record as the code of M, the upper identity,
the actual upper recursive call, and bottom. This equality uses
soundness of the open law with p interpreted by the two bottoms.

To check the step, suppose it returned that record. Its first field
forces the hidden structural type to equal M. The next two fields
fix the identity and the actual recursive call. In the first case
of the policy, the recursive call must accept a and return an
allowed result, contradicting the recording equation. In the second
case the identity would put the probe into M with some lower partner,
contradicting the first test above. This validates the step at every
permitted choice. Typing R applied to a now contradicts the same
recording equation. No case uses membership of the last input to
the step.

### Consequences and scope

The [controls](../formal/FrontierResearch/IteratorH/Control.lean)
reuse the genuine open iterator equation from C109. To map M into
O = ∀D.D instantiate it at O. Given X, f from X to O and z of H(X),
apply z at O with the handler sending j, r and p to f(j(p[I] id)).
This gives maps to O and from M to H(M), and a closed inhabitant of
the full recursor type by elimination from O. Mere inhabitation
cannot give either required equation.

If H(M) were an open retract of M, the construction
[at the target](../formal/FrontierResearch/FiniteSpecialisation/AtTarget.lean)
would give the full **P** law at M. In detail, put R[Y] g n = (d n)[Y] g
and C p = e (ΛY.λg.g[M] id (R[Y] g) p), where e encodes H(M) and d
decodes it. The one open retraction equation suffices by substitution.
The arbitrary-domain exclusion rules this out.

Write A ≤ B when closed maps embed A into B with a left inverse
on a variable. For M ≤ N and N ≤ M the functorial action on H gives
H(M) ≤ H(N). A hypothetical H(N) ≤ N then gives H(M) ≤ M by
composition. Conversely the [C100 specialization](../formal/FrontierResearch/CarrierAmplification/Full.lean)
takes a full H law at N to the forbidden H(N) ≤ N.
[Consequences](../formal/FrontierResearch/IteratorH/Consequences.lean)
uses these implications separately. No equivalence of the two full
laws is needed.

This resolves the arbitrary-program question at M. It gives no
unconditional exclusion for arbitrary finite N. The proof uses
the outer type and rigidity of M as well as the specific handler
transfer. A next question is whether one can choose a test at a
proper closed subtype while allowing an arbitrary larger carrier to
instantiate its binders there.
