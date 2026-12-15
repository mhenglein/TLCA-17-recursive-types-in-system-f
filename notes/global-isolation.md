# A limit on counting predicates inside a carrier

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7722647772) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/10c53067dacc827e6cc78ef8a58ef72eb37ba840)

**Informal result.** Fix any finite positive System F body Φ(X) with
no other free variables. Fix a common unrestricted label e. There is **one**
finite closed type T and **one** injective semantic C passing Φ(T)→T
simultaneously for all the policies below. Write J for the closed
graphs passing T at the current policy. For any family S of closed graphs,

    if some p ∈ S has C p ∈ J, then some Q allowed at T satisfies
    Q ⊆ J,    Q ∩ C(S) = ∅,    S ∩ Φ(Q) ≠ ∅.                    (1)

Thus even [simultaneous omission](exact-step.md#result) together with
containment cannot by itself exclude all finite carriers in this class of
models. Typing gives p ∈ Φ(J) ⇒ C p ∈ J. Conversely apply (1) to {p} and use
positivity to pass from Φ(Q) to Φ(J).
This covers the subset conclusion of C070. It makes no claim about the
recursive call itself. C is a graph, with no known
closed System F implementation.

For P(X) = ∀Z.Z→X this defeats the [C099 countable bound](arbitrary-carrier.md#simultaneous-replies-and-diagonal).
Given any countable list of proper subsets of J, choose xᵢ in J outside
the ith one. The semantic reader p returns xᵢ at the distinct selector
tags, ignoring the term input. It passes P(J). Apply (1) to {p}.
At each selector test p on bottom to see xᵢ ∈ Q. So **no** listed set
contains this Q, yet Q lies inside J and misses C p in J. Ordinary
iteration alone would permit outsiders.

## Scope and first attempted disproof

Use [structural tags](../formal/FrontierResearch/Diagonal/Code.lean)
and [arrow and universal tests](../formal/FrontierResearch/Diagonal/Policy.lean).
Work on G, the graphs closed under entailment, including bottom ⊥.
A candidate contains ⊥. At ∀X test all legal closed labels b, supplying
code(b), and every candidate in the menu W(b). Take W on restrictions
to G, allowing any extension outside G that the policy admits.

* Require [admission of all substitutions](arbitrary-carrier.md#interpretation-and-assumptions)
  so in particular J ∈ W(T) by the literal T instance. Independently
  require every candidate allowed at e, for instance e = ∀Z.Z.
  The unrestricted policy qualifies.
* In [C108's language](predicate-choices.md#language-and-classes),
  require W(b,Q) to be Σ[1] relative to Q. This means an existential
  block of unary predicates on G followed by a first-order formula
  with graph parameters and an **arbitrary predicate parameter** U ⊆ G.
  One predicate can encode any finite list of them by pairing.

For example, at each label allow a list of at most |G| candidates,
or all candidates except such a list. These policies meet the complexity
condition even for arbitrary lists. Use sections of U indexed by label
and graph to store each candidate, with bits for active slots and the
choice of inclusion or exclusion. Equality with some listed candidate
needs only graph quantifiers. Admission and the common label still apply.

First try to extract a left inverse from a graph reduction of membership.
The [common upper bound](#why-the-left-inverse-fails) below refutes that
step. The narrower test asks whether membership reflection for an
auxiliary map suffices to construct C satisfying (1).

## A finite carrier with two tests

Take k = 4 plus the number of ∀ in Φ. The next section gives a fixed
finite closed D for k. Membership in D is Π[k], meaning k alternating
predicate blocks starting universally, with a first-order matrix,
relative to U. A single graph can reduce membership to D even as
the policy varies, provided the predicate is uniformly Π[k] in a
code and parameter for the policy and gives the same answer on all
its presentations. Define

    K(A) = ∀X.(X→A→A)→(X→A)→Φ(X)→A
    T    = ∀A.(D→A→A)→K(A)→A.

J is Π[k] too. For all legal a, candidates A and graphs h,l, require

    ¬W(a,A)  or  ∃d,y. D(d) and A(y) and ¬A(h d y)
             or  ¬K(A)(l)  or  A(t[a] h l).

D occurs **positively** in the failure of the h test. Its leading
universal block joins the outer one. The negated K test begins
existentially with at most one further block per ∀ of Φ. Menu
certificates join the corresponding block since W is Σ[1]. Here and
below [pairing and choice](predicate-choices.md#language-and-classes)
allow both graph quantifiers within each class. For example
∀x ∃Q can choose one predicate whose x sections supply all witnesses.
Here U stays free throughout the calculation. These operations are
uniform given a Σ[1] definition of W. This gives a fixed raw
closed graph φ with D(φ x) iff J(x) on every x at every policy in scope.
Use it only in the first map of the constructor.

    C p[a] h l = l[T] (λx.h (φ x)) (λx.x[a] h l) p.

For p in Φ(J), instantiate l at T with J. Both maps pass by definition.
For (1) take the label e and injective disjoint nonempty
[records](../formal/FrontierResearch/Halving/Pack.lean), using

    h d y = in(d)             l[X] f r v = out(X,f,r,v)
    f₀ x = h (φ x)            u x = x[e] h l.

We record the actual tag argument. Thus u(C v) = out(T,f₀,u,v) for
every v by graph βη. This proves injectivity and excludes C v = ⊥.
Choose A containing exactly ⊥, the in(d) for d passing D, and all out
records **except** out(T,f₀,u,v) for v in S. These graphs were fixed
before choosing A. All comparisons are in the predicate. The graph
operations only copy fields or evaluate arguments.

Now h passes and C p passes, but u(C p) fails A. Therefore l fails.
Projection and separation of codes force the offending call to be at T,
with f₀,u and some v in S. Its candidate Q has v ∈ Φ(Q). For x ∈ Q,
f₀ x ⊥ ∈ A gives D(φ x), hence x ∈ J. Also u x ∈ A, excluding **all**
C(S). This proves (1).

## One fixed D for all formulas of this complexity

First move the [bounded chain and signed report](global-uniform.md#a-bounded-chain-with-a-missing-limit)
to structural tags. Write O = ∀Z.Z. Use

    Step(R) = ∀X.(X→R)→(X→R)→((X→O)→R)→R
    B       = ∀R.R→Step(R)→R          L = O→B.

In that proof use code(e) at each type application to the numerical
default tag, including the tests on O. The chosen two-element candidates
and the prefix answer are available there. The observer witnessing failure ignores
its hidden tag and works for every candidate. The only fact it needs
about v ∈ O is v[e] = ⊥, by the bottom-only choice. This gives the
same passing wₙ and w⁺ with wₙ increasing below w⁺ and union w∞ failing B.

Every x ∈ G occurs as o[⊤] for some o ∈ O. Return x on seeing the
ground token, otherwise ⊥. No structural code contains ground, since
each key has a nonempty domain and cannot entail ground by
[view](../formal/FrontierResearch/Model.lean). This is a raw observation
at the greatest graph, independent of all type substitutions.

Use the [single signed report](global-uniform.md#diagonal-control)
in o[⊤] for two varying inputs t,u. At a conflicting bit or a token
in either input marked absent give w⁺. Include wₙ for every available
prefix of n bits whose positive tokens occur in both inputs. Union
these outputs. Each token needs only finitely many positive tests, so
[abstraction](../formal/FrontierResearch/Tags/Meaning.lean) gives a
closed graph diff(t,u). Only an exact full report of t = u gives w∞.
Consequently diff(t,u) passes L iff t ≠ u, and always lies below λo.w⁺.

Compile a fixed first-order formula to a type and a graph depending
on its graph arguments. Passing means truth.

* For an arbitrary predicate use a type variable X and the nonempty tagged
  record #x at input x. It reads the predicate x ↦ X(#x).
  Every subset occurs at e. The tag keeps the bottom bit free of data.
  For membership in the candidate itself, use x directly at X.
* Negation of t at U uses λv.diff(t,v) at U→L. For the negation of
  a conjunction of t at U and u at V use
  λv w.diff(pack(t,u),pack(v,w)) at U→V→L. Both follow by testing
  every passing input. For instance λv.diff(diff(x,y),v) at L→L
  passes iff no member of L equals diff(x,y), exactly when x = y.
  Negated conjunction suffices for all finite Boolean combinations.
* For universal graph quantification take an argument o:O and use
  o[⊤] for the variable. For universal predicate quantification use
  ∀X and ignore the tag. All choices at other tags still give subsets.
* Application, constants and pairing are graph operations. Marked
  naturals are selector codes. Test for a natural by requiring that
  at least one selector key fires, no two fire and the graph equals
  the union of the codes whose keys fire. A positive event is tested
  by emitting a fixed marker and comparing with ⊥. Arithmetic and
  parsing relations on marked naturals use a union of finite key
  tests for their true tuples. The type code operation on numerical
  syntax likewise returns the specified code at each valid index.
  These tests cover the fixed vocabulary, with invalid inputs guarded.

For fixed k use the [single certificate matrix](predicate-choices.md#one-first-order-matrix-for-the-lower-bound)
K₀ of C108. Its input z packs the formula code, graph parameters and
argument. Add one predicate symbol for U, with its atomic clause
reading U by a free type variable Z on tagged inputs. No graph has to
encode U or compute its answers.
Its k predicates include in the last one, beside the last data
predicate, a satisfaction table indexed by subformula and assignment.
The first-order clauses force truth at every entry by induction on
syntax. Require root truth when k is even and falsity when k is odd.
For any data predicates the genuine table exists. Thus

    ∀X₁ ¬∀X₂ ¬ ... ∀Xₖ ¬K₀(X₁,...,Xₖ,z)

represents every Π[k] predicate relative to U. In particular for odd k
a malformed table cannot witness falsity. Compile this **fixed**
expression as above, obtaining Vₖ(Z). The input formula changes z alone.

For the upper bound on **arbitrary** Vₖ inputs, first name O and B by
two universally quantified predicates, guarding by agreement with
their definitions on all graphs. O is Π[1]. In B, ∀R starts a
universal block. A failure of Step(R) chooses X existentially and
requires h:(X→O)→R. Failure of X→O selects a graph and a failure
of O. Thus all remaining predicate choices are existential and B is
Π[2]. In each case a menu certificate joins its label's choice.

For S equal to O or B and name N the guard is
∀x. (¬N(x) ∨ S(x)) ∧ (N(x) ∨ ¬S(x)). The two clauses fit ∀∃∀ by
using blocks 1,2 for S and 2,3 for its negation. Swapping these
placements fits ∃∀∃ too. Graph quantification preserves both classes.
With the names fixed the compiled matrix uses only arrows and variables.
The k prefix binders alternate under negation. Their W witnesses join
their respective blocks. Quantify both names universally in block one
and imply this test from both guards. The names are unique and exist.
This proves the upper bound without assuming a truth predicate.

### How one graph handles different menus

A graph v can encode any Σ[1] menu definition with its graph parameters.
For each assignment to Z put U(x) = Z(#x). Write M(v,U)(b,Q) for the
menu guessed by v with this parameter. Use a fixed
existential predicate block with a first-order matrix, putting the
satisfaction table for this definition alongside its witnesses as above.
Include Q(⊥) and legal b in the test. Malformed codes can give empty
menus. The **actual** W(b,Q) can be queried inside the compiler
without knowing its definition. Use a type binder with its actual label

    ∃(c,X) allowed. code(c) = b and ∀x. X(x) ↔ Q(x).

Negate a universal to express this existential. Read the supplied
tag graph and use X directly. Here b ranges over structural code
graphs and Q is an arbitrary subset carried by a separate tagged
variable. The equality checks only the restrictions to G.

Compile ∀b,Q. W(b,Q) ↔ M(v,U)(b,Q) to a type E(Z) with test a(v).
For arbitrary E inputs, after naming O,B, each path sees at most the
binder for Q and one binder for either the actual choice or the
guessed certificate. Hence E and its complement fit level four.
The two directions matter even when the guesses differ at just one tag.

For any uniform Π[k] condition H(v,U,x), let r(v,x) test it at Vₖ(Z) using
the formula prompt for H. Put

    D = ∀Z.O → E(Z) → (Vₖ(Z)→L) → L
    φ(x)[c] o = NAND(a(v), neg(r(v,x)))      where v = o[⊤].

Here NAND and neg are the operations above. The test says that for
**every** matching (v,U), H(v,U,x) holds. Every policy in scope has
at least one such presentation, available at e. For arbitrary D inputs,
Vₖ occurs positively and E negatively. The new ∀Z joins the leading
universal block. Indeed the implication from the E test contributes
¬E, and failure at Vₖ→L contributes ∃y. Vₖ(y) ∧ ¬L(u y).
Thus D still fits Π[k] relative to the parameter defining
the actual policy. This parameter is fixed even as the guess Z varies.
Now take H(v,U,x) to be membership in the displayed T with M(v,U)
throughout. E,Vₖ,D and T are fixed before forming this formula.
It uses the structural interpretation with the guessed menus, even
inside E and Vₖ. On matching codes it gives exactly J.

## Why the left inverse fails

The outer NAND makes every φ x lie below the same
passing d⁺[c] o v u s = w⁺. If a graph ψ passed D→T and ψ(φ x) = x
on all raw x, monotonicity would give ψ d⁺ = ⊤ by taking x = ⊤.
Yet ⊤ fails J at e on the bottom-only answer with h,l bottom.

Here is the exact difference for the [open law](../sources/mendler.md).
With φ a free variable of type T→D the displayed C is a System F term.
The following **closed** iterator satisfies I[Y] g (C p) = g[T] (I[Y] g) p
by βη on free Y,g,p.

    I[Y] g t = t[Y] (λd a.a) (ΛX.λf r p.g[X] r p).

If ψ were supplied as well, take A to be the Church pair
(T→T) × (T→Y) with projections π₁,π₂. Use

    h d b = ⟨λ_.ψ d, π₂ b⟩
    l[X] f r p = ⟨id, λt.g[X] jₜ (λx.π₂(r x) (jₜ x)) p⟩
        where jₜ x = π₁(f x (r x)) t
    R[Y] g t = π₂(t[A] h l) t.

At C p, jₜ x becomes ψ(φ x). Contracting this to x would give both id
and the exact recursive call on x. Using t again as the default for
that inner call leaves an unwanted dependence on the parent. The
contraction is an extra premise, impossible for the reduction above.
This does not exclude another recursor.

[Finite controls](../experiments/global-feedback/isolation.py) with
`python3.12 -B` check 4,096 signed reports, 1,024 conjunction tests,
all Boolean matrices on two to four bits, 65,536 pairs of policies,
147,456 finite witness checks and the conditional equations at P, G, H
and identity. They do not decide the unbounded claim. The open
question is how to force a decoder on **all** inputs or exclude it
uniformly. Menus without such a relative Σ[1] definition are outside this argument.
