# Rule systems at one positive body

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7705360433) · Main `ba6946c62218a08819a0ed4b24407d47b4afc8ae`

## Route before formalization

Use H(U) = ∀A.(∀X.(X→U)→(X→A)→(∀Z.Z→X)→A)→A.
Assume the full open computation of [C100](../research/claims/C100.md)
at an arbitrary closed finite N. Make a family of graph inputs that is fixed
before any choice of rules or of predicates at one fresh type label b.

One rule has a conclusion s, a set of child states and a set of external
values. States and values are closed graphs. At b allow one candidate per
rule. Besides bottom it has the header of its conclusion and one message
for each premise. An input at s uses the request of C100 with a reader
constantly sending the header of s. Its first map sends a child t to
the encoded state g(t), and a value v to v. The other map is bottom.
Solve g(s) = C(request at s) by the graph limit construction. Supply a
graph recovering s from g(s) using the exact open step.

Check whether g(s) passes N exactly for the least set of states closed
under all the rules whose external values pass N. One direction follows
from typing C. For the other, take all states outside any proposed closed
set at once. A single [C070](../research/claims/C070.md) omission should
give a rule whose children are in the set and whose external values pass.
The latter uses the identity, even when there is just one external value.
No scheduling, finiteness, syntax or computability condition on rules.

Test arbitrary monotone operators, cycles with no seed, and a genuine
iterator on inputs with and without external premises. Investigate whether
the identity requirement forces a contradiction for a finite type. Report
which steps use an input tested at its actual type, which use arbitrary
closed graph inputs, and what the proof establishes beyond the
[countable test](../research/claims/C109.md).

## Result

**At H the full equation forces exact induction for arbitrary systems
of rules, even when a rule asks for values from the carrier itself.**
One actual iterator handles all rules referring only to encoded states.
Two external values distinguish it from full recursion. The
[general question](../research/problem.md) remains open.

For example, give a state s only the rule “infer s from s.” The empty
set is closed under it. No derivation starts. Add the rule “infer s if
v passes the carrier test.” Now s must pass exactly when v does. The
same graph represents s in both cases. Only the allowed predicates at
one label have changed.

### Assumptions and graphs

Write N for any closed finite System F type and assume term-closed
programs with the following types and the [open equation](../sources/diagonal.md)
up to term and type βη. The variables Y, g and p are independent.

    C : F(N) → N
    R : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
    R[Y] g (C p) = g[N] id (R[Y] g) p

First take F = H as above. Later F can be any System F body with only
X free and all occurrences of X positive, allowing X to be absent.
The Lean definition [Programs](../formal/FrontierResearch/RuleTests/Induction.lean)
uses H. The more general theorem is [Image.general](../formal/FrontierResearch/RuleTests/Image.lean).
These are implications. Neither assumes a particular form of N or
normal forms for the programs.

Use the [structural semantics](../formal/FrontierResearch/Diagonal/Policy.lean).
G is the set of graphs closed under token entailment. This meaning of
“closed” permits graphs with no supplied System F term. A candidate is
a predicate containing the empty graph ⊥. A policy W permits candidates
at type labels. At a universal, every permitted choice at every closed
label is tested. Use J for membership at N and F(Q) for the body at
candidate Q. All set comparisons and quantification over input values
below are on G. Graph application is written by juxtaposition. For a
closed term use its actual graph at the assignment of C070.

Require the [menu condition](../formal/FrontierResearch/CarrierAmplification/Slot.lean)
for C,R and freedom at other(N) of C070. Thus all candidates are permitted
except possibly at rigid labels wider than the instantiations in both
terms, with the answer label other(N) always unrestricted. This justifies
the two typings by [term](../formal/FrontierResearch/PredicateChoices/Program.lean).
Choose a rigid label b wider than both programs, distinct from N and
other(N). One can take a sufficiently long selector type. The policy
used for the universal theorems is unrestricted everywhere except at b.

### Rules at H

A table B consists of triples (s,U,V) with a conclusion s, child states U
and external values V. These are arbitrary sets of graphs. A state has a
derivation if it belongs to the least L with

    (s,U,V) ∈ B,  U ⊆ L,  V ⊆ J   imply   s ∈ L.

Take the intersection of all such L. This allows arbitrary branching.
The intersection itself satisfies the rule, since every child passed in
every closed set. The one-step image of the intersection is again closed
under the rules by monotonicity. Thus every member is supported by a
rule. See [introduce and unfoldLeast](../formal/FrontierResearch/RuleTests/Rules.lean).

Use one [message candidate](../formal/FrontierResearch/RuleTests/Messages.lean)
per rule at b. Besides ⊥ it contains a header carrying s, a child message
for each t in U and a value message for each v in V. A tagged first
field distinguishes headers even when s is ⊥. The second field of a
child message is λf.f t and that of a value message is λf.v. Given a
graph f, let j read the second field and apply it to f. It returns ⊥
on ⊥ and on headers. Put

    p(f,s)[A] h = h[b] j ⊥ (ΛZ.λz.header(s))
    f(s)        = C(p(f,s)).

These display graph actions. In [States](../formal/FrontierResearch/RuleTests/States.lean)
the second equation holds by taking the increasing union of finite
approximations from the empty graph. Each token has finite support.
The construction of f uses C and b before choosing B. The law yields
a single closed graph recovering s from f(s) by reading the exact
record of the open call and running the payload against a recorder.

At any body candidate Q, p(f,s) passes H(Q) iff there is one rule
(s,U,V) with f[U] and V both included in Q. The reader forces the
header and the first map tests all the messages of that rule. For
necessity the test at ∀Z.Z excludes the exact record of this call.
If no permitted candidate worked, the recording handler would pass
and return that excluded record. Sufficiency applies a legal handler
at the chosen candidate. This is [shape](../formal/FrontierResearch/RuleTests/Rules.lean).

By typing C, the states passing J after applying f form a set closed
under the rules. Conversely let L be any such set and suppose f(s)
passes for s outside L. Apply [family omission](../formal/FrontierResearch/ExactStep/Cut.lean)
to **all** inputs p(f,t) with t outside L. It gives one such input
passing H(Q) for one permitted Q at N. This Q is contained in J by the
identity map. It omits every f(t) with t outside L by the recursive
call. The rule from shape therefore has every child in L and every
external value in J. Its conclusion was outside L, a contradiction.
[Induction](../formal/FrontierResearch/RuleTests/Induction.lean)
checks both directions. Recovery alone would not imply induction.

### Limits and arbitrary monotone operators

Let A(L,P) be any set of states monotone in both sets of closed graphs.
Include a rule (s,U,V) whenever s belongs to A(U,V). Include the rule
from s to itself at every s. This last addition leaves the closed sets
unchanged. Indeed closedness now means exactly A(L,J) ⊆ L. One
direction uses monotonicity. In the other take U = L and V = J.

[Operators.universal](../formal/FrontierResearch/RuleTests/Operators.lean)
gives the same functions f₀, f₁, …, f and recovery graph for every A.
For each closed s the graphs fᵢ(s) increase to f(s) by token union.
All fᵢ(s) pass J, starting with ⊥ and using the self rule. The limit
passes J iff s lies in the least L with A(L,J) ⊆ L. The ω sequence
constructs the graph only. No countable bound on derivations follows.
Taking A constantly K selects any subset K of G at the limit.

The policy changes with A. In particular J in A(L,J) is evaluated
under that same policy. This result gives no fixed point for choosing
A from the complement of that very J. The constant K case requires
no such dependence. The table can be noncomputable.

### Every positive body

For any F as above, put I = {C p | p in G}. Reading the record of
the full step gives a graph d with d(C p) = p for every p in G.
For passing C p, family omission for the singleton p gives p in F(Q)
with Q contained in J. Closed-input monotonicity then gives p in
F(J). The converse follows from typing C. Thus C reflects the input
test even on arbitrary closed graph inputs.

[Image](../formal/FrontierResearch/RuleTests/Image.lean) also identifies
J as the least candidate containing J outside I and closed under
C on inputs passing F at that candidate. To prove inclusion in any
such L, apply omission to all p with C p outside L. A putative
counterexample in J must be in I. The resulting Q is contained in L.
On I use omission, and off I use Q ⊆ J and the generators. The chosen
p passes F(Q) and hence F(L), contradicting C p outside L. The
underlying induction with closure for every Q ⊆ L works even without
positivity. The ordinary single-candidate formulation uses positivity.

The set of generators is substantial. By omission and Q containing
⊥, no C p equals ⊥. Choose a token present in C ⊥. Monotonicity of
application makes this token common to all of I. To hide a graph x,
wrap it in a function returning x only at the greatest graph, and ⊥
elsewhere. Repeat more times than the result depth of that token.
The wrapped graph lacks the token. Application to the greatest graph
the same number of times recovers x. Yet the first application returns
⊥ on every legal argument of every closed type, since the greatest
graph passes no type at the initial assignment when a legal label
permits the bottom-only candidate. Structural type codes also differ
from the greatest graph. [Seeds.universal](../formal/FrontierResearch/RuleTests/Seeds.lean)
chooses the embedding and decoder before the policy and gives a copy of
all of G outside I passing every closed type in every such policy.

### What iteration can do

Drop the first map and the corresponding identity from the equation.
[Iteration](../formal/FrontierResearch/RuleTests/Iteration.lean)
still gives omission of a family. Q need no longer be inside J.
Every rule table whose external values are themselves of the form f(y)
still has the exact characterization. In the converse take L to be the
least set. If an external f(y) is in Q, omission forces y into L, so
the forward direction gives J(f(y)). This includes every table without
external premises.

[Control.separation](../formal/FrontierResearch/RuleTests/Control.lean)
uses the [actual iterator at H](../formal/FrontierResearch/LimitChoices/Iteration.lean).
Its carrier is M = ∀A.(∀X.(X→A)→H(X)→A)→A. Take two graphs,
one failing only at the first label ∀Z.Z and one failing only at M.
For every state give two rules without children. Each asks for one of
these two external values. Neither value passes M, so the least set is
empty. At each individual answer label the iterator can use the other
value and a candidate omitting tests at that value's bad label. It
accepts every encoded state. This excludes a full recursor with this
constructor, as also follows by the distinct test in C109.

### Scope and next question

The [checks](../results/rule-tests/checks.md) and
[review](../reviews/rule-tests.md) concern conditional laws and one
explicit iterator. The graphs reading records or hidden data have no
supplied System F typings. These arguments do not exclude every finite
N. The raw least predicate of [C107](../research/claims/C107.md) and
the complexity limits of [C108](../research/claims/C108.md) caution
against inferring a contradiction from monotone closure alone.

Can the external-value test be forced at one proper part of a finite
carrier, with the *same* rules and closed graph inputs, even when the
constructor calls its arguments at types supplied by a handler?
