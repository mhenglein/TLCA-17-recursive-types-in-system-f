# Which domains could carry the returned map?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7724184124) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/95fcb45070ab1e48518c4f08bcbe37f95c8b60a3)

**Informal result.** In one fixed graph model, every typed solution
would have a passing constructor input whose map cannot be recovered
through **any** closed System F type D for which D and D→T both
retract into the carrier T. This holds even if the choice of D and
the two maps can depend on that input. In fact no second-order formula
over the graphs with these predicates, graph parameters and a fixed
list of Borel sets can even identify the successful choice.
A simpler policy gives a related exclusion with first-order admission.
For the [previous recursor](global-evaluation.md), even a two-point
test rules out every replacement for its reader domain.

The test uses a hidden type with several possible interpretations.
Recovery must agree with the original map on **every** raw input,
including those outside the successful interpretation. The unresolved
case is a decoder that never needs the indicated intermediate domain.

## Model and requirement

Use the [recursive branch equation](global-evaluation.md#what-the-branch-must-return)
with its unchanged optional field M, default m₀ and step type.

    R[Y] g (c[X] m j) = g[X] m j (λx.R[Y] g (j x)).              (1)

A [solution in System F](../research/problem.md) supplies this equation
at one fixed positive body. Conversely typed closed c,R satisfying (1)
give the [one-map equation](global-one-map.md) by fixing m₀ and ignoring
the last argument. The test below is necessary even if we use only (1).

Use [numerical tags](global-map-test.md#a-necessary-test-at-every-carrier).
G consists of graphs closed under entailment. A candidate is **any**
subset of G containing ⊥. Entailment closes the tokens within one
graph. It imposes no closure on the set of graphs in a candidate.
A ⇒ B denotes graphs taking A into B. Supply each bound type with
a legal tag z and any one candidate from W(z). The legal tags are ⊥
and countably many distinct private points. Use ⊥ for every compound
operand. Admit every candidate there and at all unspecified tags.
One model tests **all** System F terms. In the
[typing proof](../formal/FrontierResearch/Tags/Typing.lean) require a
variable's assigned choice to belong to its tag's menu. At instantiation
a variable keeps that choice. The interpretation of any compound is
allowed at ⊥. Type substitution is unchanged.
[Open conversion](../formal/FrontierResearch/Tags/Conversion.lean)
holds even on closed graphs outside the chosen candidates.

Write J for the interpretation of T. Let b be a nonzero tag with a
nonempty menu. The step g_b[z] m j k returns j on the private key
of b and ⊥ otherwise. For D_b = R[⊥] g_b we have

    D_b(J) = ⋃ {Q ⇒ J | Q ∈ W(b)}                     (2)
    D_b (c[b] m₀ j) = j        for every graph j.
    c[b] m₀ j ∈ J  iff  j ∈ D_b(J).

Indeed the union is an allowed answer at ⊥ and g_b passes there.
The second line is (1). For j in the union use **one** Q with
j ∈ Q ⇒ J to type c[b] m₀ j. This gives the reverse inclusion and the
last equivalence. Choosing different Q for different j is legal.

Say that a predicate D carries j if some graphs u,p satisfy

    u ∈ Q ⇒ D for some Q in W(b),    p ∈ D ⇒ J,    p ∘ u = j.   (3)

The equality is on all G. Thus A = {x | u x ∈ D} would satisfy

    Q ⊆ A ⊆ {x | j x ∈ J}             for some Q in W(b).          (3a)

We call A a separator. The exclusion below needs only (3a).

## One input against a whole family

Use an index set I of closed graphs, fixed before the model. Suppose
the predicates Dᵢ, i ∈ I, have two uniform graph operations

    P i v ∈ J  iff  v ∈ Dᵢ           N i v ∈ J  iff  v ∉ Dᵢ.    (4)

There is no computability requirement on the predicates. The tests
need only be correct at indices in I.

Use records x(i,h,r) for i ∈ I, h ∈ G and r in {0,1}. Take nested Church
pairs λl.l a b with the outer first field a private point for r and
the other field the pair of i,h. Application to projections reads the
fields. Records are injective and differ from ⊥. At b allow exactly

    Q_s = {⊥} ∪ {x(i,h,s(i,h)) | i ∈ I, h ∈ G}   for every s:I×G→{0,1}.

Fix this menu **before** T, J or the family (4). Use the single graph j

    j ⊥ = ⊥
    j x(i,h,0) = N i (h x(i,h,0))
    j x(i,h,1) = P i (h x(i,h,0)).

On arbitrary inputs read i,h by projection, rebuild the record with
bit 0 and union the branches enabled by the outer bit keys. These are
positive tests. Each output token uses one key and finitely many input
tokens by [graph application and abstraction](../formal/FrontierResearch/Tags/Meaning.lean).
This also justifies the finite records, key tests and compositions below.

Exactly one Q_s maps into J. Its bit at i,h is 1 precisely when
h x(i,h,0) belongs to Dᵢ. In particular t = c[b] m₀ j passes and (2)
recovers j. Suppose A = {x | u x ∈ Dᵢ} satisfies (3a).
At h = u let z = x(i,u,0) and w = x(i,u,1).

* If z ∈ Q then u z ∈ Dᵢ by Q ⊆ A.
* If w ∈ Q then j w ∈ J by (3a). But j w = P i (u z), so **(4)**
  implies u z ∈ Dᵢ, even though z lies outside Q.

Either way z ∈ A, so j z ∈ J. Yet j z = N i (u z) fails. Requiring
the equation only on the successful choice loses the second case.
Taking u = id excludes every Dᵢ itself as a separator.

## Getting both tests in one model

Write A ⊑ B when graph maps send A into B and B into A and their
composite is identity on **all G**. This last clause gives membership
reflection. Every open syntactic retraction has it by conversion.

At another nonzero tag a give the sole choice C consisting of ⊥ and
exactly the pairs of unequal graphs. Then C ⊑ J. Let box(v)[z] give v
on the key of a and ⊥ elsewhere. Use

    O = ∀Z.Z           M = ∀Y.(O→Y)→Y→Y          some(o)[Y] f y = f o
    i_C v = c[a] (some(box(v))) ⊥.

If v ∈ C then box(v) passes O. Use R[⊥] with answer C and step
returning (m[⊥] id ⊥)[a]. This step passes by testing m at answer
⟦O⟧. It recovers v at i_C v on arbitrary graphs. Hence
i_C(pair(v,w)) passes exactly when v ≠ w. Use a separate tag with
equal pairs instead to get the same test for equality.

For every closed System F type with interpretation D satisfying

    D ⊑ J                 (D ⇒ J) ⊑ J,                        (5)

use its first embedding for P and the second embedding e for

    N v = e (λw.i_C(pair(v,w))).

Indeed the function sends D to J iff v ∉ D. This includes retractions
with extra term variables by interpreting those variables at ⊥.
Call such interpretations eligible. There are only countably many.
After fixing the model and J choose tests for each eligible D.

### Separators defined by formulas

Fix a finite vocabulary on G with equality, application, ⊥, graph
quantification and quantification over **all** subsets of G. Allow
a fixed binary relation B(g,x) whose sections include all Borel subsets
of G for the topology from token membership bits. Countable labelled
tree codes over the countable base suffice. G has continuum many
elements by unions of independent [private points](../formal/FrontierResearch/Tags/Witness.lean).
B need not be jointly Borel. We can include any other list of at most
continuum many sets fixed in advance, including the interpretations
of all closed types in a previously fixed model on G.
No name for the new menus is used.

Consider every formula θ(E₁,…,Eₖ / g,v) with unary predicate slots E,
graph parameter g and queried graph v. Pack any finite list of graph
parameters by pairing and use fixed projection constants. The only
free predicate slots in the proposed separators receive eligible D.
Assign each formula a distinct key. At a fresh tag allow precisely
the following candidates, one for every θ,g,v and
**arbitrary** E₁,…,Eₖ ⊆ G. They contain ⊥ and the following records only.

    header(code θ, g, v, truth of θ(E₁,…,Eₖ / g,v))
    row(l, y, bit of y ∈ Eₗ)             for every 1 ≤ l ≤ k and y ∈ G.

Use nested pairs and disjoint positive keys for the kinds of record,
slot numbers and bits. The truth bit uses ordinary external satisfaction
in the fixed language. The reports store each truth bit **directly**.
There is no assumption that a formula defines a Borel set or a section
of B. This menu uses neither J nor eligibility.

Now choose eligible predicates D₁,…,Dₖ and a bit r. At this tag try
the map kᵣ that returns ⊥ on ⊥ and does the following on records.

* On a header, test equality of its payload with (code θ,g,v,r)
  by the equal-pair embedding.
* On a row for l, apply the positive test for Dₗ to y for bit 1
  and its negative test for bit 0. Use just the k specified slots.

Use key gates and union as for j. By (2), applying c at this tag
to m₀,kᵣ passes J iff some whole candidate passes the map. The header
forces the requested formula, parameters and result. All rows pass
iff every Eₗ equals Dₗ on **all** G. Conversely those predicates with
the correct truth bit supply such a candidate. Thus the two choices
of r give exactly (4) for v ↦ θ(D₁,…,Dₖ / g,v), uniformly in g,v.

Take I from the outset to consist of pairs (n,g) with n a natural
number represented by a private point and g any graph. After fixing J
enumerate all formulas paired with finite lists of eligible predicates
of the right arity, allowing repetitions. Use the n-th pair of tests on
the key for n with g as payload. One output token needs just one key
and the finite support of that test. This constructs the uniform P,N
of (4) without testing absence of keys.

The resulting **one j** excludes every separator defined by such a
formula, even with j,c,R and proposed factors as graph parameters.
If a formula H(i,h) defined the winning bit, a separator would be

    v = ⊥ or ∃i∈I ∃h. ((H(i,h) and v = x(i,h,1))
                     or (¬H(i,h) and v = x(i,h,0))).

This defines Q_s itself. It needs no predicate for the enumeration.
Use graph constants for pairing and a section of B for the countable
set of natural number keys. Then i ∈ I just means i = pair(n,g)
for some such key n and graph g.

### A version with first-order menu admission

Change only the report menu and recompute J and eligibility. Use the
[first-order table check](predicate-choices.md#one-first-order-matrix-for-the-lower-bound)
and its finite vocabulary, with number keys and B as fixed relations. A formula now asks
whether **some** subset F of G satisfies a first-order matrix with
E,g,v,F. Sections of F can code any finite list. A report has a header
naming this formula and g,v, all the E rows, and two fresh record kinds
for F and the truth table of the matrix. Require root truth. The table
gives one bit per subformula and assignment. Test atoms directly,
Boolean operations on the child bits and an existential graph quantifier
by an assignment agreeing off the bound entry. A graph can store any assignment
by private number keys. Finite syntax induction gives exactly the true
entries. These checks use only graph quantifiers relative to the
candidate, since both F and the table are read from it. The other
menus also have first-order definitions, including the requirement of
exactly one bit for each i,h at b.

Test header and E rows as before, returning ⊥ on both auxiliary kinds.
By (2) the result passes J iff **some** witness F works. Enumerate pairs
of such formulas with eligible slots giving complementary answers for
**all** g,v in this model. This gives (4) and the same exclusion for
these pairs, including every first-order formula and its negation.
The promise includes all g, even when only one parameter value is used.
Also, J cannot have a definition by a universal predicate block
followed by a first-order matrix in eligible predicates and graph
parameters. Its complement would have the existential test above,
giving a raw graph f with f x ∈ J iff x ∉ J, impossible at a fixed point.

## When two points suffice

Use a separate model. Keep a and its choice. At b use just
Qᵢ = {⊥,xᵢ} for i = 0,1 with distinct private points x₀,x₁.
For a **fixed** D with tests P,N as in (4), no graph U can give
u = U j in (3) for every j in the union (2). Even p may vary
arbitrarily. Indeed define

    j_v x₀ = N v          j_v x₁ = P v          j_v ⊥ = ⊥

by key dispatch. For every v exactly one of Q₀,Q₁ maps into J.
Take a graph fixed point v = U(j_v) x₀. For F v = U(j_v) x₀ one
exists by taking w = λl.F(l l) and v = w w in the graph model.
The preceding contradiction applies at x₀. The first choice implies
v ∈ D and j_v x₀ ∉ J. The second gives P v ∈ J, hence the same
contradiction at x₀. No typed fixed point is being assumed.

### Application to any fixed reader domain

In the [previous construction](global-evaluation.md#a-finite-type-that-meets-this-test)
change the reader domain everywhere to a parameter D, keeping O
in M and in the seed. Use the same E, I, read (there called D), R.
Now

    P(A) = D→A           K(A) = ∀X.M→(X→D)→P(A)→A
    read(E[X] m u p) = p
    I(a,k) (E[X] m u p) = k[X] m u (I(a,k) ∘ p).

The equations are open in D as well. In the model give D tag ⊥ and
**any** candidate. A closed substituted type has this same tag. Suppose
some semantic c solves (1) for this R. Then (5) holds.

* Embed d by E[⊥] m₀ (λ_.d) ⊥. Project by I at answer D with seed ⊥
  and step returning u ⊥. This step passes because every choice contains
  ⊥. The round trip recovers every d.
* Embed p by E[⊥] m₀ ⊥ p and project by read, recovering every p.

Call the first pair i,π and the second e,read. For R[⊥] g_b write
D_b t = F(t) t, where F(t) = I(a,k) t in the displayed recursor.
Here a is bottom. The step returns bottom off b and at b gives

    k[b] m u s = λv.(read v) ∘ u.

In I use as answer the set consisting of bottom and all these functions
with u mapping **some** Qᵢ into D. This is allowed at the compound
answer tag ⊥. The step passes by its formula for every argument, so
F(t) belongs to this set for t ∈ J. Put t = c[b] m₀ j_v. It passes
because j_v maps one choice into J. By (1), F(t) t = j_v ≠ ⊥, since
one of its values fails J. Thus F(t) has the displayed form. Recover
the actual u on every input by

    U j = π ∘ (F(c[b] m₀ j) (e i)).

Indeed read(e i) = i and π ∘ i = id. Taking p = read t now gives
(3) on each j_v. This is all the fixed point argument used. Hence this
R fails for **every** constructor even in the two-point model, without
any downward closure assumption on D.

## Checks and open step

Run `python3.12 -B experiments/global-feedback/domains.py`.
The [test](../experiments/global-feedback/domains.py) checks the reader
and child equations on open D. It rejects reuse of the parent. Out of
16 pairs of unary truth tables only (negation, identity) forces the
two-point contradiction in this order. Enumeration of 26,244 finite
tables found no exact factor. There were 30,618 local matches on the
successful choice and 4,374 escapes when one map went unchallenged.
All 2,048 finite report checks returned the right truth bit. Omitting
the header, negative test or second row gave 1,024, 960 or 1,024 errors,
respectively. Of 65,536 finite witness tables, 900 gave complementary
answers. Omitting one witness broke 116 of those. These are finite
interface checks. The graph argument is informal.

If D = J then u = j and p = id always work. A negative test (4) for J
would contradict its own graph fixed point. Likewise no retraction
(J ⇒ J) ⊑ J is possible in a solution by the [fixed-point-free map](global-evaluation.md#force-a-strict-increase)
and self-application. A finite type can quantify over **these menus**.
Its membership would have a second-order definition given an admission
predicate W(z,Q), by induction on types. The report menu used external
truth for the fixed language. Adding that menu as a predicate of
the same language would make this construction circular. Can a finite
typed decoder deliver j without producing any of the separators
excluded here? No implication from finiteness alone is proved.
