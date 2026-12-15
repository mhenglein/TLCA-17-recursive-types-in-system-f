# A single typed observation of the full step

15 December 2026 · 17-ARBITRARY · [claim](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7732841810) · local c36225e0d37c390c13831bdb49b95c0541f250e6, main c7fd7f8.

## Route

The [terminal test](global-omission.md) can use a raw map storing one missing token for each previous approximation. Even the Joint and Binary constructors exhibit this response. Replace the entire graph space by actual typed open terms. Require a **single list** on the carrier, fixed independently of the payload, returning the exact step on all payloads. Include the correct first map and the actual recursive program. A list witnessing the result just on a chosen input could simply contain that input. Test this issue first. The ultimate target is an exclusion of every closed finite carrier at one fixed positive body, or a uniform construction. An implication between two existence statements alone does not settle it.

At an arbitrary type A over a fresh variable Y use terms of that type in a fixed context modulo explicit βη. An elimination list from A to Y is a finite succession of legal term and type applications, with all supplied terms in that context and all types over Y. Take the predicates at A to be arbitrary intersections of tests avoiding a fixed set of answers at Y on such lists. The substitution proof is as for the graph policy, now with typed lists.

At the free g of the open equation first forbid only g[T] id (R[Y] g) p on a free p. A failed g application must supply exactly the indicated arguments by neutral inversion. This can force a list taking C p to that result, but its arguments could use p. For example in the standard iterator at the reader, put K(B)=∀X.(X→B)→P(X)→B, M=∀B.K(B)→B and C p[B] s=s[M] (λx.x[B] s) p. On the target e=g[M] (λx.x[Y] g) p both [Y] g and [Y] (ΛX.λr.λq.e) give the same answer. The second entirely ignores the head's payload.

Try using a free payload with infinitely many named child projections. Demand that a test rejecting its constructor but accepting every child must obtain the final payload from the head. Compile just the finite projection tests actually used, retaining one unrestricted tail. Check the projections by open normalization and test control cases. Seek independent readback, and pivot after the exploration limit.

## A fixed positive body with a uniform observation

Use the existing open case operation of [C046](../research/claims/C046.md) on the **closed** type

    N=∀A.((∀B.(B→A)→(A→B)→B→A)→A)→A.

Write o:N, s:N→N and J:∀B.B→(N→B)→N→B for its zero, successor and case. The equations J[B] a f o = a and J[B] a f (s n) = f n hold on variables. We only need this open case operation. An initial alternative generalized the two reader programs to labelled streams with tail, but C046 permits ordinary functions as the entire stream. Set

    O(X) = ∀B.B→(X→B)→B,        D(X) = N→O(X).
    K(Y) = ∀X.(X→T)→(X→Y)→D(X)→Y.

O here denotes option. Write none and some v for its usual two introductions. X in D crosses two arrow domains. No encoding of a natural number as an open Scott sum is assumed.

**Conditional normal form.** Suppose there are closed C:D(T)→T and R:∀Y.K(Y)→T→Y on an arbitrary finite closed T satisfying the full open law. Then on the **same T and D** there are closed C′,R′ satisfying the law and a single typed elimination list Σ from T to Y in the context of Y and g:K(Y) only, such that

    (C′ p) · Σ   =βη   g[T] id (R′[Y] g) p                      (1)

on independent open Y,g,p. In particular Σ does not use p, a variable for its encoding, an auxiliary inhabitant or an extra step. The displayed recursive argument is the actual R′ at g. This statement does **not** identify R′[Y] g with λt.t·Σ on a free t.

In fact for the original C,R there is a fixed finite sequence of closed elements of T, with prefixing operation F:D(T)→D(T), and a list Δ under just Y,g such that

    (C (F p)) · Δ   =βη   g[T] id (R[Y] g) (F p).              (2)

The prefix can be dropped under the open law. For any X, to add x:X to a reader v:D(X) put push x v = J[O(X)] (some x) v. This has head some x at o and value v n at s n, on arbitrary n. Write drop_X for dropping the length of F by precomposition with that many successors. Thus drop_T (F p) =βη p. Put

    C′ p = C (F p),
    g′[X] j r q = g[X] j r (drop_X q),
    R′[Y] g = R[Y] g′.

The old full law gives the new one directly. Substitute g′ in Δ to obtain Σ and (1). It remains to establish (2).

### A term model with extra forbidden answers

Work in context Y, g:K(Y), y:Y and distinct variables pⱼ:D(T) for j=0,1,…,ω. Every term uses finitely many names. Use the βη classes and lists from the route above. The numeral ī is s applied i times to o. Write r=R[Y] g. Define a set B of answers of type Y by **finite derivations** with one base and one rule.

    e = g[T] id r pω       belongs to B.

    If (C pᵢ) · Ω belongs to B, then so does
    (pⱼ ī)[Y] y (λa:T.a·Ω)        for i<j ≤ ω.                 (3)

Here Ω is any typed list from T to Y in the context. The variable a is fresh for Ω. These are conditions on classes at the final atom only. There is **no new conversion rule** on subterms. In particular no reduction at any pⱼ is added. Write x ⊥ Ω if x·Ω is outside B.

At each type A over Y, allow any predicate of the form

    {x:A | for every Ω in L, x ⊥ Ω}

for any set L of lists from A to Y, including the empty set. At Y the predicate outside B is allowed via the singleton empty list. Interpret an arrow by testing all passing arguments, and a universal by testing every instance type over Y and every allowed predicate there. Use the actual type application in the term, irrespective of the predicate. Assignment to a variable consists of its actual type and an allowed predicate there.

These interpretations are allowed. At an arrow prepend each passing argument to the codomain lists. At a universal prepend the chosen instance type to the lists for the body for each choice of predicate. The lists are typed even under impredicative substitution. Interpretation commutes with substitution by induction on the type expression, with fresh binders in the universal case. Consequently a typed term with passing substitutions for its free variables passes. Use β at the two introductions and the defining tests at eliminations, including permission of the calculated type argument interpretation at type application. Here substitution of ambient terms is simultaneous. There is no assertion that B is stable under further substitution. Let L_T denote the interpretation of the closed T.

### The separating list

Each pⱼ passes D(L_T), by induction on j up to and including ω. Otherwise unfold its test at a passing N argument n, some answer assignment, a passing zero z and passing branch k, then take a defining list Γ of that assignment witnessing failure. The term

    (pⱼ n)[A] z k · Γ

belongs to B. It has neutral head pⱼ. At the atomic final result, a βη conversion between neutral heads forces equal head variables, type arguments and argument classes, by the [typed-endpoint comparison](../sources/child-transform.md#normal-forms). This uses the types of the two endpoints even for the repository's raw annotated conversion. Thus this is a conclusion of (3), with this j, A=Y, Γ empty, n=ī, z=y and k convertible to λa.a·Ω. The predicate selected at that Y need not itself be the predicate outside B. Nevertheless its test by **the empty list** is active here. By induction C pᵢ passes L_T, so k (C pᵢ) passes the assigned predicate. This contradicts the premise of (3). This also covers j=0, when no such conclusion exists.

Now C pω passes L_T. Since r (C pω) = e, g fails the step test for answer Y outside B. A failing step application has head g, so only the base of B can witness failure. By neutral inversion its arguments are T,id,r,pω up to conversion. Thus there is an allowed Q at T with

    Q ⊆ L_T,       r sends Q outside B,       pω passes D(Q).

In particular C pω is outside Q. But every C pᵢ for finite i belongs to Q. Indeed for each defining list Ω of Q the term λa:T.a·Ω sends Q outside B. The variable y is outside B. Apply pω at ī, then Y with predicate outside B, and those two arguments. The numeral passes N by closed typing. The answer lies outside B, so (3) implies (C pᵢ)·Ω lies outside B. This holds at every defining list.

Take a defining list Ψ of Q rejecting C pω. Thus

    (C pω)·Ψ ∈ B,          (C pᵢ)·Ψ ∉ B for every finite i.      (4)

The list can at this stage use pω. The inclusion via identity records the full law but the separation just proved did not need the inclusion.

### Separating the two origins

Choose one finite derivation of the first assertion in (4). Read it backwards, from that answer down through the premises of (3) to e. Give the pω in C pω a fresh name h, and every pω in Ψ a different fresh name l. At each node merging h,l back into pω must give the original answer. Until the last node proceed as follows.

Normalize at Y. Identifying two variables cannot create a β redex or an η redex in a normal form, after fresh renaming of binders. The head at a rule conclusion is therefore the prescribed pⱼ or, if j=ω, one of h,l. The numeral, type operand and y are unchanged. Read the continuation in long form at T→Y. After merging it is λa.a·Ω. Before merging it must already be λa.a·Ω′ with the same list shape. The list contains no free a, since such an occurrence would survive the merger. The rule has **just one** continuation argument. Two copies that were required to agree only after merging would not suffice. Continue with (C pᵢ)·Ω′, now merging to the next node. This construction records the lifted sequence without claiming that split answers themselves belong to B.

At e the split normal form must be g[T] id r h or g[T] id r l. Here r is independent of every payload name and there is just one occurrence in the short target. Choose a finite n larger than all finite indices involved and fresh for the displayed terms. If the last argument were l, replace h by pₙ and l by pω throughout. This yields a genuine derivation of (C pₙ)·Ψ in B, since every changed head inequality still has i<n. This contradicts (4). So the last argument is h. Replace h by pω and l by pₙ. We have obtained a derivation of (C pω)·Ψ′ in B where Ψ′ does not use pω.

### Compiling the finite derivation

Let nil:D(T) be the constant none. For finite j up to n form uⱼ by prefixing C u₀,…,C uⱼ₋₁ in that order to nil, with u₀=nil. Let F p prefix C u₀,…,C uₙ to p. In the last derivation replace each finite pⱼ by uⱼ and pω by F p, with p fresh. All these substitutions are into terms, not into claims about the interpretation.

Every rule (3) now gives ordinary βη equality to its premise. The numeral reads some (C uᵢ) since i<j, and the selected continuation applies C uᵢ to the substituted list. Equality of the first and last answers gives (2), except for y. Eliminate y by substitution of g[T] id r nil. The remaining list is typed under just Y,g, since substituting into Ψ′ introduced no p. This proves (2) and hence (1). The finite prefix contains fixed **closed** child terms. In particular none contains p, even as an argument of a projection which would erase it.

### Lean test question

Do the concrete C046 de Bruijn terms support both compilation steps at **every** prefix length, with arbitrary raw entries, an arbitrary raw tail and an open index? In particular specializing the existing case theorem must not capture a free variable of a compiled child.

**Pass.** Lean v4.33.1 via `lake env lean --stdin` from formal/ on c36225e, one thread. The reports for `read` and `after` used propext, Classical.choice, Quot.sound. Here a is the element type, instantiated in the argument above by O(T), and the list contains the already wrapped some entries. This uses the existing `OpenResidual.first` and `OpenResidual.next`, the closed-term substitution lemmas from Stream and cancellation of weakening from Packing. The declarations prove raw Conv for open terms with no separate typing hypothesis. Typing of the choice operation is `OpenResidual.chooseTyped`. The term model, the splitting of occurrences and (1) are not Lean theorems from this test.

<details>
<summary>Prefix check input</summary>

```lean
import FrontierResearch.OpenResidual.Bridge
import FrontierResearch.Packing.Word
namespace F17.Prefix17
open Tm OpenResidual
def push (a : Ty) (x p : Tm) := app (app (inst choose a) x) p
def num : Nat → Tm
  | 0 => zero
  | n+1 => app succ (num n)
def advance : Nat → Tm → Tm
  | 0, v => v
  | n+1, v => app succ (advance n v)
def pre (a : Ty) (l : List Tm) (p : Tm) := l.foldr (push a) p

theorem spec {x y : Tm} (a : Ty) (p : Conv x y) :
    Conv (x.putTy 0 a) (y.putTy 0 a) :=
  (Conv.betaTy _ _).symm.trans ((Conv.inst _ (.gen p)).trans (.betaTy _ _))

theorem casesOpen (a : Ty) (x p v : Tm) :
    Conv (app (push a x p) zero) x ∧
    Conv (app (push a x p) (app succ v)) (app p v) := by
  have go {f g} (h : Conv f g) :=
    (((spec a h).replace N ((v.liftAt 0).liftAt 0)).replace (.arr N a) (p.liftAt 0)).replace a x
  constructor
  · simpa [test,push,Tm.putTy,Ty.put,Tm.put,(Stream.typeFree chooseTyped).2,
      (Stream.typeFree zeroTyped).2,Stream.subst chooseTyped,Stream.subst zeroTyped]
      using go first
  · simpa [test,push,Tm.putTy,Ty.put,Tm.put,(Stream.typeFree chooseTyped).2,
      (Stream.typeFree succTyped).2,Stream.subst chooseTyped,Stream.subst succTyped]
      using go OpenResidual.next

theorem read (a : Ty) (l : List Tm) (p x : Tm) (i : Nat) (h : l[i]? = some x) :
    Conv (app (pre a l p) (num i)) x := by
  induction l generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at h
      subst y
      exact (casesOpen a x (pre a ys p) zero).1
    | succ i =>
      exact (casesOpen a y (pre a ys p) (num i)).2.trans (ih i h)

theorem after (a : Ty) (l : List Tm) (p v : Tm) :
    Conv (app (pre a l p) (advance l.length v)) (app p v) := by
  induction l with
  | nil => exact .refl
  | cons y ys ih =>
    exact (casesOpen a y (pre a ys p) (advance ys.length v)).2.trans ih

#print axioms read
#print axioms after
end F17.Prefix17
```

</details>

## What has and has not become uniform

The prefix can be shortened to the largest i+1 actually used at a rule with head h in the split sequence, or length zero if there is no such rule. Rule heads of finite rank have their own compiled streams. Their tails can even be arbitrary independent terms in a larger context. No evaluation of a tail is required at an earlier projection.

There is an important weak version of (1). Suppose one starts with an open split. On a variable input q, observe its first option by applying the decoder to C q, then at o,Y,y and a branch k:T→Y. The [single-use argument](global-projection.md#one-free-input-on-each-side) isolates a list obtaining (q o)[Y] y k, with other copies of q replaced by nil. Put A(p)=push (C nil) p and B(p)=push (C (A(p))) p. Drop one entry in g to make R′ as before. At B(p) and k=R′[Y] g the isolated list returns g[T] id (R′[Y] g) p by the open law on **A(p)**. This also gives (1) with the constructor C ∘ B, eliminating y as above. Its compulsory child C (A(p)) stores the very payload being recovered. This shortcut does not give (2). It explains why it matters that (2) uses a fixed prefix with no dependence on p.

**Controls.** The [open term probes](../experiments/global-projection/typed_lists.py) use the C046 programs and the existing explicit syntax checker. With Python 3.13.13, `python3 -B experiments/global-projection/typed_lists.py` passed 11 comparisons in 1,691 cached contractions (20,000 limit). They check all three reserved positions in a concrete prefix, the entire free tail, and the transformed step with an independent recursive argument. For Joint and Binary the actual iterator on a free t already has normal form t applied to a list independent of t. Changing the payload at the head changes its output. There is also a typed list with a constant handler which retains the old answer on a changed head. The checks separate these two possible origins on open variables.

This shows the inclusion Q ⊆ L_T needs further use. The same derivation of (2) with the first map erased applies to an iterator at this D. No first-map conclusion for the reader examples is implied. A single projection of an option at a fixed index on its own would not have provided the separation from **every** finite pᵢ in (4).

Independent review identified a risk in using abstract projections. A projection duplicating the continuation might see two different copies when the variables are split. Here the continuation is a single final argument of a free neutral, as required. Readback of the concrete proof checked the numerals and the context at each substitution, passage of the pⱼ, the use of a fresh finite index and independence of the compiled prefix. The result is an ordinary conditional proof.

**Open.** Can one force the recursive function returned in (1) itself to be an application list on an arbitrary t, while preserving the full open law? Equality with a list on constructor outputs does not establish the required equality at a variable.
