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

## A list recursor by changing the body

[Follow-up scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7733365992) · local 1ff5857, main rechecked at a02aa9f.

The distinction after (1) can be removed if the original assumption is strengthened to a solution for a **different** body. For any positive D set

    Z(X) = ∀A.(X→A)→A        η x[A] f = f x
    Z(j) z[A] f = z[A] (λx.f (j x))        E(X) = D(Z(X)).

Assume the full open law for E at an arbitrary finite closed T. Write C,R for this solution. For D at V=Z(T) use

    C⁺ p = η (C p)
    g⁺[X] j r q = g[Z(X)] (Z(j)) (λz:Z(X).z[Y] r) q
    R⁺[Y] g t = t[Y] (R[Y] g⁺).

Here q:E(X), j:X→T, r:X→Y. This recursor is a list at a free t. On C⁺ p its value is R[Y] g⁺ (C p), hence

    g[Z(T)] id (λz:Z(T).z[Y] (R[Y] g⁺)) p.

Both η laws occur in Z(id)=id. This gives the required equation with exactly R⁺[Y] g. A universal positive construction would therefore give solutions of this special shape. Ruling them out for all T at one D would suffice for a negative answer at E. This reduction alone gives no exclusion.

Can we start with the solution for D on T in this calculation? One approach would be to put

    C⁺ p = η (C (i p))
    g⁺[X] j r q = g[Z(X)] (Z(j)) (λz:Z(X).z[Y] r) (k[X] j q)

where the payload conversion obeys the following open equation.

    i : D(Z(T)) → D(T)           k : ∀X.(X→T)→D(X)→D(Z(X))
    k[T] id (i p) = p.                                             (5)

The equation at the one indicated type suffices. The question about (5) is deliberately stronger than asking whether (1) holds. It even permits the conversion back to read the first map.

## A variable that must be sent through the index

**Ordinary proof.** For closed I,T set D(X)=I→O(X) with O as above. Suppose (5) holds for closed terms. Then T retracts into I, allowing b:∀A.A. If I and T have closed inhabitants the retraction needs no b. This statement has no assumption on a recursor. The type I may support arbitrary polymorphic exchanges.

Use the typed term model above, now over a fresh B with variables

    p:D(Z(T)), n₀:I, z:Z(T), t:T, y:B, h:Z(T)→B, l:T→B.

The lists may end at **either T or B**, with the following forbidden answers at their respective types.

    T      t
    B      (p n₀)[B] y h,   h z,   z[B] l,   l t.                   (6)

Allow intersections of tests as before. In particular an empty list at T distinguishes t as a whole term. No use of (6) at an intermediate redex is allowed. The same fundamental lemma applies since the classes of tests are still closed under prefixing arguments and type operands.

Assign the total predicate to B. All context variables pass. At B the result of h and l is unrestricted. At I none of the forbidden heads is n₀. At T a test in the interpretation of the **closed** T always has a nonempty list, since T starts with an arrow or universal. An applied neutral t cannot be equal to the unapplied t at the same type, and has none of the B heads. If z failed, its test would have to give z[B] l with an empty residual list, so the assigned predicate at that instance of B tests the empty list. But l would have to send t to this predicate, contrary to (6). Similarly a failure of p would require h to send the passing z to a predicate testing the empty list. Thus in this context **every typed term of type T passes** the closed interpretation by typing.

Let Q at T be all terms except t, an allowed predicate included in the closed interpretation. Let P₀ at B test the empty list. Now l sends Q to P₀, so z fails Z(Q). Thus h sends Z(Q) to P₀, and p fails D(Z(Q)) at n₀,B,y,h. These are checks by neutral inversion, for instance l v is forbidden exactly when v=t. Applying the typing lemma to k at T,Q and the passing identity shows that q=i p must fail D(Q).


### Recovering a retraction from the failure

There are n:I, a type V over B with an allowed predicate P, a passing a′:V and f′:T→V sending Q into P, and a defining test Γ of P witnessing this failure. Normalize

    M = (i p n)[A] a f

at fresh A, a:A, f:T→A, **after** inserting n, which may use all the context variables. Write a prime for substitution of V,a′,f′. Then M′·Γ is forbidden.

An opacity fact used below is that if U:T in this context extended by A,a,f has U′=t, then already U=t. More generally this holds for any variable of a type free of A in the original context, including fresh variables introduced while checking its η expansion. Apply U to the fresh inputs of that expansion down to an atom. A head a or f cannot give that atom, as its result is the distinct atom A. Other heads remain neutral. The required head must therefore already be the indicated variable. Every type operand after substitution is a freshly introduced type variable. An operand containing A could not become that fresh name, as V was chosen before the introductions. So the corresponding argument types are free of A. Repeat on the supplied term arguments, which must specialize to the respective fresh variables and have the smaller types in the expansion. Abstract the inputs again. This argument does not need f′ or a′ to be independent of t.

If M has head a, then a′ fails P, impossible. If M=f U, then U′=t since f′ passes on Q. By opacity M=f t. Instantiating at T with an inhabitant and identity recovers t from n. The same conclusion will be used for other expressions at A with this test.

All other heads remain neutral. The final answer cannot be t at T. The bare head t has compound type T and cannot itself be M:A. An applied t would retain its arguments. Nor can a head h or l give the abstract A, since its final result is the fixed B. Thus there are two possibilities, according to the remaining forbidden heads. The required type application must already be present in M. The result at that application after the prescribed arguments is B with no further eliminations. Since M has type A, the type operand is A and Γ is empty.

* For head p, write M=(p u)[A] v w. Then w′=h. Apply w to the context variable z. Its specialization h z is forbidden, so at A the head can only be f. In fact a would fail the empty test, and h cannot give A. As before w z=f t. **Only now** replace p everywhere, including in n, by the constant function with value some z. The resulting M is f t. There is no assumption that f′ still passes after this replacement.
* For head z, write M=z[A] v. Then v′=l. At a fresh x:T, v x specializes to l x. Its head has to be f, since a′ does not contain x and l cannot give A. Write v x=f U. Identify x with t. Since l t is forbidden, U′[t/x]=t. Identification of variables cannot create redexes, so U′ is x or t. It cannot be t since f′ has no free x and f′ U′=l x. Opacity gives U=x, hence M=z[A] f. Now substitute η t for z throughout, obtaining f t again.

Take n after the indicated substitutions as the encoding, abstracting t. Specialize B to a closed inhabited type and replace spare variables by defaults. For inhabited I and T take a fixed index, a fixed return at Z(T), constant functions into B, a constant none for any still free p, and a fixed value a₀:T. Otherwise use b at the required types. In all cases the decoder is

    λv:I.(i p₀ v)[T] a₀ id

where p₀ is the resulting **fixed** payload, independent of t. In the p case z can be fixed, and in the z case p can be fixed. This proves the open retraction. In particular a large term n assembled using t need not factor through a proper subterm of I. The proof recovers the variable by applying the **entire** expression to n.


### The contradiction at N

A full solution for D at T gives D(T) ≤ T. Specialize R at D(T) with the step sending j,r,q to D(j) q, mapping the option by postcomposition of its branch. The action preserves identity by βη. Both N and T have closed inhabitants o and C nil. So at I=N, (5) would give **D(T) ≤ N**. This is impossible. The leading binder of N in the domain of D(T) has negative sign. Both binders in N have positive sign, at distances zero and two. This violates the [first transfer](global-composition.md#every-terminal-uses-the-whole-path).

Here is a separate Lean test question. Can the two binder signs in this last comparison be separated directly by varying the allowed predicates at one tag, with **no hypothesis on T or the two programs** besides the alleged closed split?

**Pass.** In the full menu, the graph sending n to n[b] ⊥ always returns bottom on passing N inputs by choosing the bottom-only predicate at b. Restrict the menu at this one wide tag to predicates containing the high graph. More graphs can pass N. One of them returns high there and bottom elsewhere. Its image now fails the option test at a different tag. Both fixed programs respect the two menus and their composite is the identity on the original graph, a contradiction. This tests precisely the last exclusion, independently of the term-model proof. Lean v4.33.1, one thread, from formal/ on local 1ff5857 using `lake env lean --stdin`. After making the tag and the variable lookup explicit in two rewrites the report for `F17.Index17.impossible` listed propext, Classical.choice, Quot.sound.

<details>
<summary>No split of N → Option(T) into N</summary>

```lean
import FrontierResearch.CarrierAmplification.Slot
import FrontierResearch.OpenResidual.Case
namespace F17.Index17
open Pure.Model Diagonal CarrierAmplification OpenResidual
open Tags (Can ap bot cb cp initial absD eval closedAbs closedAp finAp constFin)
open Tags.Boundary (finId)

def opt (t : Ty) := Ty.all (.arr (.var 0) (.arr (.arr (t.liftAt 0) (.var 0)) (.var 0)))
def line (t : Ty) := Ty.arr N (opt t)
def least : Can := ⟨fun y => y = bot,rfl⟩
def cut (b : Ty) : Policy := fun i q => i = b → q.holds Fibre.hi

theorem monotone {x b} (h : holds full N initial x) :
    holds (cut b) N initial x := by
  intro i o c _ u cu hu
  apply h i o c trivial u cu
  intro q cq hq
  apply hu q cq
  intro j a d _
  exact hq j a d trivial

def hitAt (b : Ty) (x : D) : D := fun t => x (key b) ∧ Fibre.hi t
def mark (b : Ty) := absD fun x => absD fun _ => hitAt b x
theorem finite (b) : Tags.Fin (fun x => absD fun _ => hitAt b x) := by
  intro x a
  change hitAt b x (cod a) → _
  rintro ⟨u,v⟩
  exact ⟨[key b],by simpa [Fits] using u,fun _ z => ⟨z _ (by simp),v⟩⟩
theorem marked (b) : Closed (mark b) := by
  apply closedAbs (finite b)
  intro x _
  apply closedAbs (constFin _)
  exact fun _ _ _ _ e v => ⟨v.1,Ent.trans v.2 e⟩
theorem runMark (b i) {u} (cu : Closed u) :
    ap (ap (mark b) (code i)) u = hitAt b (code i) := by
  rw [mark,eval (finite _) (show Closed (code i) from cp _),eval (constFin _) cu]
theorem fires (b) : hitAt b (code b) = Fibre.hi := by
  funext a
  simp [hitAt]
theorem legal (b) : holds (cut b) N initial (mark b) := by
  intro i _ q h u cu _
  rw [runMark _ _ cu]
  by_cases e : i = b
  · subst i
    rw [fires]
    exact h rfl
  · rw [show hitAt b (code i) = bot from by funext a; simp [hitAt,e,Tags.bot]]
    exact q.base

def see (b : Ty) (n : D) := ap (ap n (code b)) bot
def probe (b) := absD (see b)
theorem finSee (b) : Tags.Fin (see b) :=
  finAp (finAp finId (constFin _)) (constFin _)
theorem closedProbe (b) : Closed (probe b) :=
  closedAbs (finSee _) fun _ h => closedAp (closedAp h _) _
theorem old (t) {b : Ty} (o : b.ok 0) : holds full (line t) initial (probe b) := by
  intro n cn h
  have u : see b n = bot := h b o least trivial bot cb (basic _ _ _)
  rw [probe,eval (finSee _) cn,u]
  exact basic _ _ _

theorem restrictFails {t b e d} (w : wide e d b) :
    ¬ holds (cut b) (line t) initial (probe b) := by
  intro f
  have a : menu (cut b) e d := fun i no _ eq => False.elim (no (eq.symm ▸ w))
  have h : ap (ap (ap (ap (probe b) (mark b)) (code vv)) bot) bot = bot :=
    f _ (marked b) (legal b) vv validVV least (free a _) bot cb least.base bot cb (basic _ _ _)
  rw [probe,eval (finSee _) (marked b),see,runMark _ _ cb,fires,
    Fibre.hiAp (show Closed (code vv) from cp _),Fibre.hiAp cb,Fibre.hiAp cb] at h
  exact (show bot .ground from h ▸ (show Fibre.hi .ground from Ent.refl))

theorem impossible {t e d} (h : Embeds 0 (line t) N e d) : False := by
  obtain ⟨b,w⟩ := CarrierAmplification.fresh e d
  have a : menu (cut b) e d := fun _ no _ eq => False.elim (no (eq.symm ▸ w))
  have y := program (show menu full e d from fun _ _ _ => trivial)
    (fun _ z => z.2.2.1) h.code _ (closedProbe b) (old t w.1)
  have z := program a (fun _ z => z.2.2.2) h.decode _
    (closedAp (closedRaw I e) _) (monotone y)
  have lift (m s) (p : Has 0 [] m s) :
      val m (coded (base I)) (push (probe b) Stream.Raw.empty) = raw I m := by
    have k := upTm m 0 (probe b) (coded (base I)) Stream.Raw.empty
    rw [Stream.still p,insert_zero] at k
    exact k
  have eq := sound h.left (valid (base I)) (Stream.Raw.valid.pushD (closedProbe b))
  rw [val,val,val,lift _ _ h.decode,lift _ _ h.code] at eq
  change ap (raw I d) (ap (raw I e) (probe b)) = probe b at eq
  rw [eq] at z
  exact restrictFails w z
#print axioms impossible
end F17.Index17
```

</details>


## What if the translation also reads the recursive argument?

There is a stronger exclusion. Write K(D,T,B) for the step type above, indicating its body, carrier and answer. Let i be as in (5). Suppose instead of k there is an arbitrary closed term

    L : ∀B.K(D,Z(T),B) → K(D,T,B)

satisfying this equation with a **free** recursive argument l:T→B.

    L[B] g [T] id l (i p) = g[Z(T)] id (λz:Z(T).z[B] l) p.       (7)

Here and below L[B] g [T] means (L[B] g)[T]. There is no prescribed head for the translation at a generic X. Again T ≤ I follows. In particular this is impossible at N whenever D(T) ≤ T.

To prove this, add g to the context and forbid also the right side of (7) at B. The earlier context check still works, including passage of g at total B. In addition g passes as a step with answer P₀. Indeed a failure must be at exactly the new forbidden arguments by head inversion. For the predicate W at Z(T) in such an application, passage of p at D(W) implies z belongs to W. Otherwise h would send W to P₀, and (6) would give a failure of p. But the recursive argument on z gives z[B] l, which is forbidden. Thus the failure of g is impossible.

Apply L at B with this answer predicate, then at T,Q with id and l. The right side of (7) is forbidden, so again i p fails D(Q). The additional forbidden head cannot occur in the analysis of M since g ends at the fixed B. Default g along with the other variables, using a constant function returning a closed inhabitant of B after specialization. This proves the stronger exclusion.

Likewise a translation to K(D,T,B) from **K(E,T,B)** cannot have the generic equation with right side g[T] id l p. Use just that answer instead as the additional prohibition. In a failing application of g, the assigned W at T must contain t, since otherwise l takes W to P₀, z fails Z(W), and p fails E(W). But l t is forbidden.

This last version also rules out one case with the **actual** recursive argument. Suppose C′=C ∘ i and R′[B] g=R[B] (L[B] g) give a full solution for E from a full solution for D on T. Suppose the normal form of (L[B] g)[X] j r q has head g with first type operand S(X,B) mentioning X. The two laws give equality at X=T,j=id,r=R′[B] g,q=i p. Head inversion forces S(T,B)=T, hence S(X,B)=X by finite type size. Its last argument at generic X has type D(Z(X)). Specialize B to a closed inhabited type and g to a constant step. Supply r=(R′[B] g) ∘ j. The last argument now gives precisely k in (5). This argument leaves open a constant T operand and other heads before substitution. It does not turn a recursive program into a free variable.

## Reader controls with an actual ordinary split

The obstruction to (5) also works with either of the two readers replacing Z throughout (5).

    F(X) = ∀C.C→X           or           F(X) = Bool→X.

Use z:F(T) and write z·π for z[B] y or z true respectively. Drop the variables t,l. Take as forbidden answers

    T      z·π
    B      (p n₀)[B] y h,   h z

where p:D(F(T)) and h:F(T)→B. Again every variable passes at total B. The result of observing z at a reader input is tested at the closed T, so a nonempty list follows that observation. This cannot give the exact forbidden z·π. With Q excluding z·π, z fails F(Q) at the displayed input, taking the total predicate at B in the polymorphic case. As before i p must fail D(Q).

For M=f U we have U′=z·π. Replace z by the constant reader at fresh t:T throughout, including in n and the specializing witnesses. The specialized U now equals t, so opacity recovers f t in the abstract expression after the replacement. This gives T ≤ I. No replacement has been made in p. A head z could not give the forbidden z·π directly, since that full prefix ends at the compound T and M ends at the atom A.

For M=(p u)[A] v w we have w′=h and w z=f U with U′=z·π, as in the previous proof. But f′ (z·π)=h z is impossible. Normalize f′ applied to a fresh variable x:T. Substituting the neutral z·π for x cannot introduce a β redex. A use of x would retain the displayed reader application in the answer, whereas h z contains none. Use short η forms here, renaming bound variables fresh for the substitution. The type operand B, the free argument y or the closed true cannot become a freshly bound η argument. So f′ ignores x. This contradicts passage on Q at the empty test. Q contains for example z[B] (h z) or z false. These are distinct from the forbidden input by neutral inversion and the two Boolean normal forms.

For the actual Joint and Binary carriers U with the respective F, let C₀,d₀ be the existing reader constructor and decoder. There is an ordinary open retraction

    D(F(U)) ≤ D(U)           via D(C₀) and D(d₀).

It holds on an arbitrary reader of options by the open recovery law inside the continuation. But **no choice of i** can meet (5) with that F and T=U at I=N. Each U has a negative universal at K(B)=∀X.(X→B)→F(X)→B in the argument carrying the iterator. Count the five domains from the root of U through its handler, package, payload, iteration field and step. Thus U ≤ N is impossible by the same first transfer. This shows that ordinary recovery, even with the real open iteration law at U, does not justify the polymorphic conversion.

### Checks and remaining question

The expanded [probe](../experiments/global-projection/typed_lists.py) on Python 3.13.13 passed 22 checks in 1,887 cached contractions. It verifies the reductions immediately before and after using the hypothetical E law with C and R as free variables. It also tests both ordinary reader splits under D. At a generic X a decoder using d₀ after j has result D(F(U)), even though at j=id it returns exactly the input and has the desired type. The script compares those types explicitly. The sign checks inspect the two actual declarations. These computations prove neither the conversion obstruction nor the assumed E law.

Independent review checked the two answer types, identification of variables under η, (7) with a general L, and both reader variants. The p case was reordered to use the original passing f′ before any replacement of p. Checking the image of f′ after that replacement would require a further argument. The generic X case of the step translation above was suggested in review.

**Open.** The obstacle applies to a particular way to obtain a list recursor, across all possible carriers. The original law has its own recursive argument. Its equation need never be tested at the free l of (7). Can the translation specialize to the actual recursive program and use it to produce the missing function on all variable inputs? More generally, can the same test with two answer types be applied directly to a full law, without assuming a translation between bodies?
