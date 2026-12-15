# Testing the actual output by a single list

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7731612965) · local 465113d1dd2c121708c01e24bb9c0bc8bfac956c, main 958f328.

## Route

Use the full open equation of [C099](arbitrary-carrier.md) with arbitrary finite T and closed C,R. The first map at the step must be identity, its recursive argument must be the actual R at this step, and the last argument must be the original payload. Try to make omission of the constructor output impossible by asking for a single payload demanding the entire interpretation of T. Test the least predicate at once. If the test does not exploit finiteness of T, constrain the candidates by what an actual finite type can observe and require a single observation separating this output from all its children. Check substitution into open type expressions and the two reader controls. Seek a global contradiction or a construction, with independent readback and the normal pivot limit.

## A limit on positive demands

Fix the structural graph semantics and code assignments of [the exact step](exact-step.md). Work on the set G of entailment-closed graphs. A candidate is a subset containing bottom. Write D(X) for the interpretation of a fixed positive body at X with no other free variables, under one fixed permission policy. Positivity gives monotonicity in X. Use the actual interpretation J of a carrier with a full recursor, admitting the substitutions of the terms. Allow all answers at a spare tag for the moment.

For a single p in D(J) write w=C p. There must be a permitted Q at the literal code T with

    Q ⊆ J,           p ∈ D(Q),           w ∉ Q.                   (1)

In particular p belongs to D(J ∖ {w}). This last conclusion uses only monotonicity. Trying to force all of J by a positive condition on X must fail for the [raw least predicate](menu-diagonal.md#what-raw-graphs-can-already-do) M under unrestricted permission at its recursion label. In fact, if p belongs to D(M), take the first stage containing the marked constructor c(p) of that control. The stages start at bottom-only and the next is bottom together with c[D(previous)]. At limits take unions. This increasing chain stabilizes, and has union M by the usual induction on subsets closed under c. The constructor has a left inverse on all inputs and a nonbottom result. Thus the first stage in question is a successor, p passes at its predecessor and the predecessor omits c(p). This works even with internal quantifiers in the body. It rules out a contradiction just from the degree of closure demanded by a complicated fixed positive formula on an arbitrary predicate.

In particular, choosing a raw reader in order to enumerate the whole intended J cannot be assumed legitimate. Already a single function on a full graph input space need not exist by [the family diagonal](menu-diagonal.md#the-family-diagonal). Moving to countably many graph arguments does not solve the issue. A countably infinite set of graphs closed under all stream constructors for countable sequences of its own elements is impossible. Two distinct elements give continuum many distinct streams by dispatch on the private keys of countably many type codes. A countable restricted universe can be closed under the finitary term operations without being closed under those streams.

## A policy using only actual elimination lists

Keep the graph interpretation of terms. Write s for a finite list of type codes and term graphs, and x·s for application in order. For a fixed nonbottom graph e say a test fails when x·s=e. The empty list is permitted. For each legal label A, admit only candidates defined by avoiding e on some collection of finite lists. A candidate with the empty collection is total.

Here is a refinement indexed by the syntax of A itself. A permitted list at A must start with its entire written result spine. It supplies one legal closed type code at each universal, and any closed graph at each term argument, in order. After the terminal, allow an arbitrary finite tail of applications. At a variable stop before inspecting its actual instance. At a closed label there is at least one universal on the result spine. To use a test with empty list at an answer label one needs an exception. Take a fresh label c distinct from T with no proper closed subtree and wider than any compound operand of the programs. There permit the earlier unrestricted shape of lists, including empty. Its menu therefore includes the predicate excluding e alone. No type operation in the programs needs a special permission at c. More generally allowing all finite list lengths at c suffices even for its literal interpretation.

**Qualification about substitution.** At a label A that can be obtained by replacing a variable on the result spine by a closed label B, the prefix required at B must also be supplied. In particular the exception at c cannot simply be used at all such labels unchanged. A substitution of c for X in X→X, for example, might require a test at c→c consisting of a term graph alone. A safe formulation follows.

### A single stopping label

Fix any closed type c. Define paths A ⇝ c on **closed** types A by finite derivations only.

* At c one can stop. This is the only rule for a list of length zero.
* At U→V one can supply any closed graph and continue at V.
* At ∀Z.V one can supply the code of any closed type B and continue at V[B/Z].

One may continue even at c. There is no requirement that the intermediate types become smaller. For every label A use exactly the predicates

    Q_L = { x | for all s ∈ L, x·s ≠ e },         L ⊆ Paths(A,c).

The quantification is on G. Bottom passes since the empty graph applied to any graph is empty. All these permissions are fixed **before** interpreting any types, including T. They do not mention their own interpretations. There is no restriction on the size of L. The same works with any forbidden set of graphs excluding bottom in place of {e}.

This admits **all type substitutions**. Use induction on a type expression with a list of closed type assignments and permitted predicates. A variable already has such a presentation. For an arrow take the lists for the codomain and prepend each graph passing the domain. For a universal take the lists for its body under each permitted assignment and prepend the corresponding code. The resulting collections are sets of paths by the respective rules. The intersection of the tests is exactly the ordinary arrow or universal test. This proves admission at the actual substituted code even if that code has proper closed subtrees or equals the stopping label. No closure of the graph space under arbitrary negative comparisons is involved. Thus all typing obligations in the exact step are met as soon as its particular answer predicate is permitted at c.

### Proper domains in the tests

Choose c larger than T. Along any path starting at T the old leading universals and term arguments of T must all be supplied. One detail matters here. An intermediate substituted suffix could already equal c. Choose c to have **no proper closed subtree**, for example ∀B.B→…→B with enough arguments. An unfinished suffix with a substituted free occurrence then cannot equal c. Its closed substitution would be a proper closed subtree. A suffix with no substituted occurrences is a literal subtree of T, too small. Thus no stop is possible before the terminal variable of the original spine. The arrow steps before this point are real arguments at the indicated positions. The tail then starts at the actual type chosen for the terminal variable. A path through c does not require c to be the only chosen instance. If c is not required larger than T, these prefix conclusions are omitted.

## Consequence for the full equation

Let C,R be any proposed closed solution for fixed D and T, so on independent open inputs the exact rule gives

    R[Y] g (C p) = g[T] id (R[Y] g) p.

Choose c as above, use the [injective recording step](exact-step.md#result) g and put r=R[c] g. Fix **any** graph p₀. Put e = record(code(T),id,r,p₀), which is nonbottom, and use the path policy at this e. Nothing in the raw step, r, p₀ or e depends on that policy. Denote the interpretation of T now by J.

If w=C p₀ passes J then some L ⊆ Paths(T,c) has

    Q_L ⊆ J,      p₀ ∈ D(Q_L),      r⁻¹{e} ∩ Q_L = ∅.              (2)

Indeed the equation holds on all graphs so r w=e. The answer predicate avoiding e is permitted at c by the empty list. Thus g cannot pass the step. Its failed application must use the actual tag T and the arguments id,r,p₀, by injectivity. The first map, payload and recursive map give precisely (2). In particular if p₀ passes D(J), the hypothesis on w follows by typing.

For the fixed body P(X)=∀B.B→X write children(p)={p[B] z | B a closed type, z ∈ G}. This really is the entire set of required replies. At every label total is permitted, as witnessed by the empty **collection** of tests. Thus (2) gives, for every x with r x=e, some path s from T to c for which

    x·s=e,          y·s≠e for every y in children(p₀).             (3)

Take x=w in particular. It is one list for all children. With a forbidden family E of records of the same shape indexed by a set of payloads, if one corresponding constructor output passes, a single p in that family has every child in Q_L and each x with r x ∈ E has a list at which x·s ∈ E and all those children avoid E. The proof again projects the record from one failed step. There is no uniformity of the list over x.

### Lean test question

Does this path policy with an arbitrary answer predicate admit the actual substitutions in `ProperSubtree.accepts`, including a nonliteral match under an opened universal? Can it be used directly in `ExactStep.extract` for the library choice c=other(T), without granting every predicate at c? Test the substitution equation and the resulting path separator from the literal T in Lean through stdin. The prefix-length explanation uses a different c and is not a target of this check.

**Pass.** Lean v4.33.1, `lake env lean --stdin` in formal/ on 465113d with the pinned toolchain and one thread. `admission` and `separate` below checked with precisely propext, Classical.choice, Quot.sound in the axiom reports. An initial attempt needed qualification of Diagonal.extend. The test uses the equivalent separation formulation of permission. Given a predicate on closed graphs, take the collection of **all** paths passing every member. Any closed nonmember has one such path on which it fails. Conversely a family of tests immediately gives a separator. `separate` assumes the open law, the recursor typing and closedness of its type and T, plus one passing constructor output in the family. It does not assume positive D or constructor typing and does not itself establish that input premise. It uses the existing `ExactStep.Cut` including the body under both extended assignments. It neither infers a constructor from a list nor restricts each term argument of a separating list to a passing term.

<details>
<summary>Test input</summary>

```lean
import FrontierResearch.ExactStep.Cut
namespace F17.Omission17
open Pure.Model Diagonal ProperSubtree ExactStep
open Tags (Can extendAt ap initial closedAp cp)
open Interaction (recursion)

inductive Path (c : Ty) : Ty → List D → Prop where
  | stop : Path c c []
  | term {u v x s} : Closed x → Path c v s → Path c (.arr u v) (x :: s)
  | univ {a i s} : i.ok 0 → Path c (Ty.put 0 i a) s → Path c (.all a) (code i :: s)

def runList (x : D) : List D → D
  | [] => x
  | h :: s => runList (ap x h) s

def menu (c : Ty) (y : Can) : Policy := fun a q =>
  ∀ x, Closed x → ¬ q.holds x →
    ∃ s, Path c a s ∧ ¬ y.holds (runList x s) ∧
      ∀ z, Closed z → q.holds z → y.holds (runList z s)

theorem openBody {τ i} (l : legal τ) (o : Ty.ok 0 i) (a d) :
    Ty.put d i (fill τ a (d+1)) = fill (extend i τ) a d := by
  induction a generalizing d with
  | var j =>
    by_cases h : j < d
    · simp [fill,Ty.put,h,show j < d+1 by omega]
    by_cases hj : j = d
    · subst j; simp [fill,Ty.put,Diagonal.extend]
    simp only [fill, h, show ¬ j < d+1 by omega, ↓reduceIte]
    rw [Stream.putClosed (larger (l _) d), show j - d = j-(d+1)+1 by omega]
    rfl
  | arr _ _ p r => simp only [fill, Ty.put, p, r]
  | all a p => simp only [fill, Ty.put, Stream.liftClosed (larger o 0), p]

theorem admission (c y) : accepts (menu c y) (menu c y) := by
  intro τ σ l h a
  induction a generalizing τ σ with
  | var j => simpa [interp, holds, fill] using h j
  | arr a b _ ih =>
    intro x hx bad
    change ¬ ∀ u, Closed u → holds _ a σ u → holds _ b σ (ap x u) at bad
    obtain ⟨u,g⟩ := Classical.not_forall.mp bad
    obtain ⟨cu,g⟩ := Classical.not_imp.mp g
    obtain ⟨hu,nu⟩ := Classical.not_imp.mp g
    obtain ⟨s,ps,ns,ok⟩ := ih l h _ (closedAp hx u) nu
    exact ⟨u :: s,.term cu ps,ns,fun z hz f => ok _ (closedAp hz u) (f u cu hu)⟩
  | all a ih =>
    intro x hx bad
    change ¬ ∀ i : Ty, i.ok 0 → ∀ q, menu c y i q →
      holds (menu c y) a (extendAt 0 q σ) (ap x (code i)) at bad
    obtain ⟨i,g⟩ := Classical.not_forall.mp bad
    obtain ⟨o,g⟩ := Classical.not_imp.mp g
    obtain ⟨q,g⟩ := Classical.not_forall.mp g
    obtain ⟨w,g⟩ := Classical.not_imp.mp g
    have le : legal (extend i τ) := by
      intro j; cases j with
      | zero => exact o
      | succ j => exact l j
    have he : agrees (menu c y) (extend i τ) (extendAt 0 q σ) := by
      intro j; cases j with
      | zero => exact w
      | succ j => exact h j
    obtain ⟨s,ps,ns,ok⟩ := ih le he _ (closedAp hx (code i)) g
    rw [← openBody l o] at ps
    exact ⟨code i :: s,.univ o ps,ns,fun z hz f => ok _ (closedAp hz _) (f i o q w)⟩

theorem allow (c y) : menu c y c y :=
  fun _ _ h => ⟨[],.stop,h,fun _ _ k => k⟩

theorem separate {n f : Ty} {c r : Tm} {S : D → Prop}
    (o : n.ok 0) (of' : (recursion n f).ok 0)
    (law : Algebra.Law n c r) (hr : Has 0 [] r (recursion n f))
    {p} (cp' : Closed p) (sp : S p)
    (input : holds (menu (other n) (outside n r S)) n initial (ap (raw n c) p)) :
    ∃ v q, Cut (menu (other n) (outside n r S)) n f r S v q ∧
      ∀ z, Closed z → S z → ∃ s, Path (other n) n s ∧
        ¬ (outside n r S).holds (runList (ap (raw n c) z) s) ∧
        ∀ u, Closed u → q.holds u → (outside n r S).holds (runList u s) := by
  let W := menu (other n) (outside n r S)
  have ready : holds W (recursion n f) initial (raw n r) := by
    rw [fixed of' W initial (fun _ => outside n r S)]
    exact typed (admission _ _) (allow _ _) hr
  obtain ⟨v,q,cut⟩ := extract o law ready (allow _ _) cp' sp input
  exact ⟨v,q,cut,fun z cl sz => cut.allowed _
    (closedAp (closedRaw _ _) z) (cut.omits o law cl sz)⟩

#print axioms admission
#print axioms separate
end F17.Omission17
```
</details>

## Why permitting intersections matters

There is a strong positive control. Take a genuine iterator with its open equation on one of the two reader bodies, P or Bool→X. Use the same graph as at the recording step, with the identity field **inserted as a constant**. Thus g₀(t,u,p)=record(t,id,u,p). Use the actual iterator at g₀ for r and define e from that r. The failed step argument again gives a Q_L, with exactly the two requirements about the payload and r in (2). It does not give the inclusion in J. However, whenever the chosen payload passes D(J), one may simply **intersect Q_L with J**. Both are permitted on T. Their defining lists combine by union. The two readers preserve this intersection because only the final result uses the parameter, and Bool is independent of it. Thus (2) and (3) with these r and e hold as stated, including the inclusion, on the real Joint and Binary programs for every passing reader. For families of payloads the same reasoning works if all their members pass. It does not infer original input passage from output passage under arbitrary iteration. A separate typed left inverse does give that implication.

This is a limitation of the test, even though the first map was essential in extracting (2) from the full rule. The graph g₀ has no access to a typed identity on its hidden input. Its use of a fixed raw identity in the record imposes no such test on its arguments. Compare [the countable cover qualification for Joint](arbitrary-carrier.md) and [the intersection check on both readers](limit-choices.md).

## A common terminal answer for H

Assume the full open law with arbitrary finite closed T and closed typed C,R at

    H(X)=∀A.(∀U.(U→X)→(U→A)→P(U)→A)→A.

Refine the [countable relaxation test](limit-choices.md) to use the path policy. Use different rigid labels b,c, each with no closed proper subtree and larger than T and all written type operands of both programs. No nonvariable operand can specialize to either. A variable inside a pattern would introduce a closed proper subtree, and a closed literal is too small.

**Claim.** There is one graph p with w=C p and a policy admitting both programs with these properties.

1. w is an increasing union of passing carrier graphs but fails at T. There is a path s:T ⇝ c witnessing failure with **exactly** w·s=record(code(T),id,R[c] g,p). The prefix at T has genuine passing arguments and assigned predicates, though the tail need only be a path.
2. Restrict the **tuples** of labels used at the universals along the result spine of T to any proper subset, retaining all original argument and predicate tests on those tuples. Then p passes H with that relaxed carrier candidate. This holds in particular when fixing the first label used by s.
3. Let M test a graph at the whole leading spine of T with bottom at each term slot and every possible choice of types. From each resulting value with terminal type A require bottom after every path A ⇝ b. Then J ⊆ M and the **same p** passes H(L) for every candidate L not contained in M, even without permission for L.

### Arbitrarily many different replies

Fix Z₀=G ∖ M independently of the interpretation of T. Every closed A has some path to b by choosing b at each universal and bottom at the arrows and stopping at the resulting b. Thus the greatest graph belongs to Z₀, since it remains greatest on application. At b allow just the predicates {bottom,m} for separate nonbottom markers m₀ and m(z), z ∈ Z₀. Each predicate is closed under unions of increasing countable chains. Their intersection is bottom-only.

Instead of dispatch on an uncountable set of names, store z **in** m(z). Use the pairing of [the exact step](exact-step.md) with first field a structural code, different for the two kinds, and second field bottom for m₀ or z for m(z). For jₓ read the first field by projection and guard with the private key of each code. On these guards return respectively x and the second projection, taking the union of enabled replies on arbitrary inputs. Thus jₓ maps bottom to bottom, m₀ to x and m(z) to z. Projection and guarding use finite positive evidence jointly in the marker and x. Nothing checks M in this operation.

Form the raw graphs

    trial(x)[A] h = h[b] jₓ bottom bottom,       B(x) = C(trial(x)),
    w₀ = bottom,       wₙ₊₁ = B(wₙ),       w = ⋃ₙ wₙ,       p=trial(w).

These operations have finite dependence on x per token, so the chain increases and w=B(w). Thus p,w are fixed before choosing the remaining menus. Now fix the full recording g, r=R[c] g and e=record(code(T),id,r,p), independently of the interpretation of T.

### Two possible endpoints

At every label except b allow all intersections of the following two kinds of tests.

* Follow a path to b and require membership in one marker predicate.
* Follow a path to c and require avoidance of **just e**.

Paths may pass through either endpoint. An empty intersection gives total. In the substitution induction every expression under permitted assignments, including each internal subexpression, is an intersection of these two kinds. Even at b a permitted predicate has such a presentation, by the empty path. Arrows and universals only prepend. For a whole program operand this presentation gives permission unless its substituted label is b. A nonvariable match there was excluded, and a variable has permission directly. Do not infer admission of the literal b.

The interpretation J is contained in M. Apply at bottom terms and the indicated type choices. At the binder of the terminal variable with actual choice A ≠ b one can select the test for any path to b with any one marker predicate. Vary the marker to force bottom. When A=b, the marker predicates force bottom immediately, so that all continuations return bottom as well.
### The exact choice made by this payload

For any candidate L used at X one has

    p ∈ H(L)   iff   w ∈ L or L ⊈ M.                             (4)

For sufficiency choose m₀ if w ∈ L and otherwise choose m(z) with z ∈ L ∖ M. At that choice j_w passes from the marker predicate to L. Both remaining arguments are bottom. Thus every passing handler accepts that call. This direction works with x and trial(x) in place of w and p.

Conversely suppose w ∉ L and L ⊆ M. Use at the outer A of H the answer at c that excludes e. Give its handler the raw operation

    h(t,l,u,q) = record(code(T),id,r, λa s. s t l u q).

Here t is a graph, with type applications represented by ordinary graph application. The operation is definable by abstraction, application and the record constructor, hence preserves closedness and has finite dependence. At the tuple (code(b),j_w,bottom,bottom) it returns e. It returns e only at this tuple. Indeed project the last field, apply it to an arbitrary closed code and then the injective recording step g, and project the four components. But at precisely this tuple no permitted predicate at b makes j_w pass to L. Every allowed marker maps either to w or outside M. Consequently h passes the handler type, while p applied at c to h returns e. This proves (4) with **the same forbidden graph** that will be used for the full law.

By induction every wₙ passes J, using sufficiency at x=wₙ and typing of C. If w passed J, the failed-step argument proving (2) would give a permitted Q (now possibly using both kinds of tests) with Q ⊆ J ⊆ M with p ∈ H(Q) and w ∉ Q. This contradicts (4). Unfold a failed test on w along the result spine of T, fixing the very choices of labels, predicates and passing arguments from this failure. Its terminal predicate cannot be a marker predicate or fail by a list ending with a marker test. Application to a fixed list commutes with increasing countable unions, every wₙ passes the same test and every marker predicate is closed under these unions. Hence failure is by a list ending at c with value exactly e. Prepending the chosen prefix gives s in part 1. Every wₙ avoids e on this same s.

Finally fix any restriction in part 2 and choose an omitted tuple. There is a graph ignoring all term arguments and returning the greatest graph when every type argument presents the private key for its corresponding entry in the omitted tuple, bottom otherwise. These are finitely many positive guards. It satisfies the restricted tests, since every allowed tuple misses at least one such key. It fails M, by choosing the omitted tuple and completing the bottom test and a path to b. Thus the relaxed candidate escapes M. Apply (4). This proves the claim.

### Scope

These are ordinary arguments for arbitrary finite T, conditional on full recursion at H. They give one and the same p for **all** the stated relaxations. They do not show p passes H(J). On the contrary, (4) and failure of w exclude it. The missing step is a reason why the chosen terminal observation must still avoid e at w. The list already has a finite prefix of typed tests, but its supplied arguments can inspect the carrier at infinitely many labels during their own typing tests. Merely restricting the first universal used on this list does not restrict these dependencies.
### Checking the inner handler

Can the handler be realized by a closed graph whose equality to the outer record forces all four inputs, including **both** bottoms, for a general closed j? Lean v4.33.1 answered yes via stdin under the same conditions as above. Both `good` and `exactCall` used propext and Quot.sound. Here the first three fixed record fields are arbitrary graphs, assumed closed for `good`. The second test compares the result of actual application with a record whose last field uses the existing `CarrierAmplification.request`. Its two bottom arguments are the implicit third argument and the explicit last field. The formal test does not check continuum marker dispatch, the mixed policy, or the limit proof.

<details>
<summary>Handler check input</summary>

```lean
import FrontierResearch.CarrierAmplification.Slot
namespace F17.Omission17
open Pure.Model Diagonal ExactStep
open Tags (ap absD bot cb cp eval constFin finAp closedAbs closedAp)
open Tags.Boundary (finId)

def embed (t l u q : D) := absD fun _ => absD fun s => ap (ap (ap (ap s t) l) u) q
def answer (n i r t l u q : D) := record n i r (embed t l u q)
def handler (n i r : D) :=
  absD fun t => absD fun l => absD fun u => absD (answer n i r t l u)

theorem supported {t l u q : D → D} (n i r) (a : Tags.Fin t) (b : Tags.Fin l)
    (c : Tags.Fin u) (d : Tags.Fin q) :
    Tags.Fin (fun x => answer n i r (t x) (l x) (u x) (q x)) := by
  apply ExactStep.finite (constFin _) (constFin _) (constFin _)
  intro x k
  exact finAp (finAp (finAp (finAp (constFin _) a) b) c) d x (cod (cod k))

theorem one (n i r) :
    Tags.Fin (fun t => absD fun l => absD fun u => absD (answer n i r t l u)) :=
  fun x k => supported n i r finId (constFin _) (constFin _) (constFin _) x (cod (cod (cod k)))
theorem two (n i r t) :
    Tags.Fin (fun l => absD fun u => absD (answer n i r t l u)) :=
  fun x k => supported n i r (constFin _) finId (constFin _) (constFin _) x (cod (cod k))
theorem three (n i r t l) : Tags.Fin (fun u => absD (answer n i r t l u)) :=
  fun x k => supported n i r (constFin _) (constFin _) finId (constFin _) x (cod k)
theorem four (n i r t l u) : Tags.Fin (answer n i r t l u) :=
  supported n i r (constFin _) (constFin _) (constFin _) finId

theorem embedFin (t l u q) :
    Tags.Fin (fun s => ap (ap (ap (ap s t) l) u) q) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem good {n i r} (a : Closed n) (b : Closed i) (c : Closed r) :
    Closed (handler n i r) := by
  apply closedAbs (one _ _ _)
  intro t _
  apply closedAbs (two _ _ _ _)
  intro l _
  apply closedAbs (three _ _ _ _ _)
  intro u _
  apply closedAbs (four _ _ _ _ _ _)
  intro q _
  apply Halving.packClosed (Halving.packClosed a b)
  apply Halving.packClosed c
  apply closedAbs (constFin _)
  intro _ _
  exact closedAbs (embedFin _ _ _ _) fun _ h =>
    closedAp (closedAp (closedAp (closedAp h _) _) _) _

theorem exactCall {n i r t l u q b j} (a : Closed t) (d : Closed l)
    (f : Closed u) (k : Closed q) (v : Closed j) :
    ap (ap (ap (ap (handler n i r) t) l) u) q =
      record n i r (CarrierAmplification.request b j bot) ↔
    t = code b ∧ l = j ∧ u = bot ∧ q = bot := by
  rw [handler,eval (one _ _ _) a,eval (two _ _ _ _) d,
    eval (three _ _ _ _ _) f,eval (four _ _ _ _ _ _) k]
  constructor
  · intro e
    have z : embed t l u q = embed (code b) j bot bot := (fields e).2.2.2
    have p := congrArg (fun x => ap (ap x bot) step) z
    dsimp only [embed] at p
    rw [eval (constFin _) cb,eval (constFin _) cb,eval (embedFin _ _ _ _) closedStep,
      eval (embedFin _ _ _ _) closedStep,run a d f k,run (show Closed (code b) from cp _) v cb cb] at p
    exact fields p
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl
#print axioms good
#print axioms exactCall
end F17.Omission17
```

</details>

Independent readback checked path admission, the omission implication and the reader comparison, then the construction of M before the policy, the two positive guards, both directions of (4) and the use of a single fixed prefix on every approximant. The relaxation statement was strengthened on review from finite first-label sets to arbitrary proper sets of leading tuples. The latter uses one finite conjunction, independently of the size of the allowed subset.

**Open question.** Can one use the fact that one invocation at any leading tuple suffices for the failure, despite every proper restriction admitting the payload, to exclude a finite typed program? In particular, what part of the universal test must be passed on to an argument at a different label?
