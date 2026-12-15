# Can an active argument be removed at the leading application?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728954576) · local c34b0aa3a8e86f730e272ccf23e2d04c92e66918, main 54e98c5.

## Route

Assume a split Z(S) ≤ S with b:O and minimize the carrier by arrows then universals. Use [pruning](global-pruning.md) and the [single list](global-cps.md). When the isolated decoder supplies a leading argument which the encoder can already reconstruct, try deleting that argument by changing the encoder. Identify which private type choices prevent this. If the leading result has no further even use, try removing the wrapper containing its unique odd occurrence too. Seek an argument also when the leading result is mixed inside the arguments. Keep the open laws, test against the actual reader examples and private arguments, seek independent review and pivot at the exploration limit.

## Only one leading group

Write S in spine form with leading type binders B₁,…,Bₘ, leading term domains D₁,…,Dₙ and result variable A among the binders. Quantifiers can be put first using the elementary βη isomorphism moving a universal past an argument in which it is absent. Alternatively use any interleaving, introducing or supplying each slot in order. At full leading application let Dᵢ(W) mean the domain instantiated with all the preceding type operands, written as substitutions in the original Dᵢ.

The graph has vertices for the B's, including A, and for the D's. Join Dᵢ to each binder appearing free in Dᵢ. Include isolated vertices. Its components with type variables induce exactly the [groups](global-dependence.md#a-finite-graph-of-choices), with unused variables retained for now.

**Claim.** On a minimal closed S with Z(S) ≤ S in context b:O this entire graph is connected. In particular every leading argument mentions a leading binder. Any disconnected component can be deleted even if the iterated calculation visits all its arguments.

### Separating the type of the answer

For the moment take any split Z(U) ≤ S in this context on arbitrary finite closed U and S. Isolate one application of the encoder on a variable p:Z(U), with only Y, f:U→Y and b free in its list. This uses [the open isolation argument](global-projection.md#one-free-input-on-each-side), replacing the extra parameters by defaults at their respective types. The equation is

    (E p) [W] a₁ … aₙ · δ  =βη  p[Y] f.                           (1)

Write [W] for the leading operands interleaved as necessary. δ is the remaining elimination list on W at A. The term arguments aᵢ have types Dᵢ(W). Only one term argument of the whole list has the distinguished occurrence of f. It may be in δ. The other arguments may still use Y, for example in an internal type operand or in a term subsequently given a default.

Take a component outside A. Replace Y by a new free Y′ throughout its type operands W and terms aᵢ. If the distinguished f occurs there also replace it by a fresh f′:U→Y′. The result still has type Y. Every changed term has the corresponding changed type, no unchanged slot uses a changed operand and the tail at A is untouched.

Merging Y′ into Y and, if used, f′ into f recovers (1). Merging free type variables preserves and reflects normal form on this syntax. It cannot form a β redex, change the condition on a bound variable for η, or change an application into an abstraction. Rename all bound variables away from the two names. The same holds for merging the free term names. In particular the short normal form before merging has the literal shape p[C] g with C one of Y,Y′ and g one of f,f′. Since its type is Y, C must be Y. Typing then requires g=f.

If f was in the changed component its name is no longer available, a contradiction. So it can only be in the component of A or in the tail. For every other component the normal form before merging is already p[Y] f. We may therefore specialize Y′ to O there, simultaneously for the whole complement of the component of A. This makes **all** the discarded inputs independent of Y and f. This step uses the open conversion, including its type argument.

### Deletion

Let S′ keep only the component of A. To encode p at S′ introduce the retained type and term variables and use E p with those arguments, filling each removed type and term argument by the specialized choices just found. Their types use no retained binder. At the decoder use just the retained list followed by the original tail. By (1) this gives Z(U) ≤ S′.

Also S′ ≤ S. For insertion abstract all slots of S and feed the retained ones to the smaller variable. For projection supply O at the dropped universals and defaults at the dropped term inputs. Their composite on the smaller variable is the identity by βη. For U=S therefore

    Z(S′) ≤ Z(S) ≤ S′.

The first comparison is by mapping insertion and projection under Z. Any deletion contradicts minimality, first by number of arrows and then by number of universals. This proves the claim.


## Which connections are actually used?

One can test the leading declarations by keeping only **actual cancellations** between their occurrences. This changes the graph. The same binder can be used in different components without joining them. Work in (1), keeping a single occurrence of f before doing any of the following operations.

### The fully marked result

For each leading binder X introduce a distinct fresh type Pₓ, even when Wₓ=Y or when several actual operands are identical. At every occurrence of X in a leading term domain, use a separate free map

    uᵢ : Wₓ → Pₓ     for a positive occurrence,
    vⱼ : Pₓ → Wₓ     for a negative occurrence.

Give the final result one further v at A. Signs are relative to the domain. Use the [structural transport](global-cps.md#a-cancellation-test) from Dᵢ(W) to Dᵢ(P), reversing direction on entering arrow domains. On reaching a variable bound inside the domain use identity. Apply E p at the P's to these transported terms, then the outer v, then δ at W_A as before. The result has type Y.

Normalize using β and the extra rules vⱼ (uᵢ w) → w for the same X. Choose a full normalizing reduction, recording the pairs i,j actually used, even in later discarded arguments. These are rules just for this comparison. Every step is typed and specialization Pₓ=Wₓ with all the maps identities simulates each by one or more β steps.

Up to βη the normal result has one of the following forms.

    p[Y] f
    vⱼ (p[Pₓ] (λz:U.uᵢ (f z)))          with Wₓ=Y.                (2)

In particular there is **at most one exceptional binder** X. In the second form leave that X unmarked in the deletion argument below.

To prove this take the β and cancellation normal form before specialization. On specializing, delete saturated map applications by identity contractions. As in [the earlier comparison](global-cps.md#a-cancellation-test) this yields a β-normal term. In particular the argument of an applied v has atomic type P and is neutral. Its head cannot be a matching u. Peeling other v heads therefore reaches an ordinary neutral head. A bare unapplied map becomes an abstraction only in argument position or as a value. No further application of a saturated u at atomic P is possible. These observations also apply to bare operands W=Y.

In the specialized term no type application can disappear under η except application to a freshly bound type variable. A type argument containing P before specialization either becomes a compound, or becomes the **free** Y. The only possible such argument is the surviving operand at p. For completeness inspect a normal form expanded to its typed η tree, or equivalently traverse it at the required arrow and universal goals, applying a short neutral to the missing fresh arguments. Extra eliminations thus provided use just fresh bound variables as type arguments. At the root the surviving ordinary head after peeling v must be p. It has just one type argument and one term argument. If its type argument was Y the head already has type Y and there is no outer v. If it was Pₓ it gives atomic Pₓ and needs exactly one v of that binder to get Y. No Wₗ contains a P, so a further v cannot peel this result. The other possible ordinary heads cannot become p.

In the argument of p introduce z:U. The required specialized ordinary head is f, applied to z up to η. The local goal is Y or Pₓ respectively. There is no other type operand involving a P anywhere in this subtree and ordinary declarations, including those of the further η variables for z, are P-free. Thus there is no ordinary neutral with result P, even as a subterm making a further v possible. An applied v would require such a neutral by the peeling argument. At ordinary P-free goals no u can occur either, including a bare u whose type contains P. So in the first case the argument is f up to η. In the second the result at Pₓ must have one u of this binder around the same f z. This proves (2). This readback can use virtual η expansion with only the indicated P-free fresh inputs. In particular it need not introduce a fresh variable at type P as an artificial argument to a bare map.


### Deleting components even at a shared type

Use a vertex for each leading term argument and one vertex for the result together with δ. Say that the argument containing f is distinguished, using the result vertex if f occurs in δ. Give every u and v the vertex of its occurrence. Join vertices by each recorded cancellation, **except** at the exceptional binder of (2) if present. Keep the components of the result and the distinguished vertex. Retain every leading type binder, including the exceptional one. Delete every leading term argument in all other components.

**Claim.** This still gives Z(U) ≤ S′ for the resulting smaller carrier. The same insertion and projection as before give S′ ≤ S. In particular in a minimal solution each term argument lies in one of those two components.

If there is no exception, for now take one extra free type R in the encoder. Otherwise write R for the generic leading type at the exceptional slot. Use R for the answer type throughout the discarded data.

Here is the new encoder. Work under the retained generic leading binders Bₓ of S′ and all its retained term arguments. Use E p with the following actual operands in place of the P's.

* At an exceptional slot X take Bₓ. At this slot itself use identity in both directions, for both kept and deleted positions.
* At every other slot J take a Church pair of Bⱼ and Wⱼ(R). Use the first component for kept occurrences, including the final result, and the second for deleted ones. Use the projection for v and insertion into that component with default at the other for u.

The pair type of L,M is ∀C.(L→M→C)→C. Projection after its corresponding insertion is identity on every open input. At a retained argument apply the structural transport to the generic input. At a deleted one transport the indicated specialized aᵢ. Apply the v for the result to obtain the required generic answer B_A. These are well typed under the full leading introductions. All instantiations of E p are made **after** these introductions, whatever the original interleaving of slots.

Decode by keeping the old actual operands, retained arguments and tail in (1). At these operands Bⱼ becomes Wⱼ(Y), and an exceptional Bₓ becomes Y. In the case without an exception temporarily identify the free R with Y for this comparison. Thus the new computation realizes the marked term. Every recorded cancellation at a nonexceptional binder uses matching components, so is an ordinary βη equality. At the exceptional binder **all** maps are identities. The remaining v,u in (2), if present, are identities too. Hence the result is p[Y] f. Nothing requires the two projections to be mutually inverse on an arbitrary Church pair.

In the case without an exception separate R and Y again. The short normal form must already be p[Y] f by the free-name argument at type Y, since the two free type variables merge to give precisely that normal form. Thus we can take R=O in the encoder. This way of doing the specialization was suggested in independent review.

### Locating the residual endpoints

For **this** observation only put back the edges of recorded contractions at the exceptional binder as well. At every component C of the full contraction graph give the old input terms, type expressions in those inputs and W ends of their occurrence maps their own answer Y_C. Include the tail and the final result map at the output vertex. Give f the corresponding type at its one occurrence. Keep the P's fixed. This is typed at the output component's answer. Each recorded cancellation still has the same W at both ends. Thus one can replay the same reduction with the altered free names. Merging the names gives the old normal result. Conversely the normal result before merging has the same syntax up to the indicated free names, by reflection of normal form. For auxiliary contractions the two map names already determine whether the rule applies, and all used pairs are inside components.

In the direct case of (2), typing requires the output and distinguished argument to be together, since there is no bridge between their two answers. So in a minimal solution the full contraction graph is then connected. In the exceptional case the residual v must belong to the output component, and the residual u to the component of f. In particular adding an edge between these two vertices gives connectivity in a minimal solution. The plain identity at Z(U) illustrates why the two endpoints could be in different components before adding the edge.

## Changing the result binder

Suppose (2) is exceptional at X, **different from** the leading result binder A. So Wₓ=Y. Delete the vertex X in the original leading incidence graph. Suppose now the result and the distinguished argument lie in different components. In particular the distinguished argument is a leading one. Write D for the component of A and F for all others together. The term arguments in D and F share no type slot except possibly X. Use H for generic leading term variables. In grouped notation write

    S  = ∀X B_D B_F. D(X,B_D) → F(X,B_F) → A
    S′ = ∀X B_F. F(X,B_F) → X,

where B_D includes A, and the displayed letter D or F in an arrow means the entire list. The order stands for a permutation of independent slots, restoring the original interleaving on application. Assume **the comparison was normalized by exposing heads first**, contracting at the head including v(u w) before normalizing the arguments of an irreducible head. The first v at slot X from D on the head path is needed below.

**Claim.** Both Z(U) ≤ S′ and S′ ≤ S. Thus for U=S this is impossible at a minimal carrier. The change of result discards at least the binder A and in fact at least one term argument in D.

### The first return

Run the head evaluation at Y with the maps in place. At an applied v one may need to expose its argument at the atomic type P in order to perform a cancellation. In doing so keep this v and any trailing eliminations pending. Thus each current head goal is Y or a marker P. There is no need to descend under a binder. On encountering **any** applied v at X stop immediately on its head before trying to reduce its operand. There has to be such a head since the residual v in (2) would itself be one. Its result is atomic Y, so there is no trailing elimination and the current goal cannot be any P. In particular no other v is pending. The whole expression now has the form vⱼ w.

This first v at X must be from D. Give F a separate answer Y′ throughout its arguments and the W ends of their maps, with f at U→Y′. The changed initial expression is typed at Y. Every cancellation before the stopping point is at a binder **other than X**, so both ends are from the same side of the partition. The same steps work. If this v were from F the stopped expression would have type Y′, impossible. Since X differs from A, the map occurs in an actual term argument of D.

### Two projections

Define r:S→S′ under X,B_F and fresh inputs H_F. Apply the given S value with the indicated X and B_F, using H_F in the F positions. For B_D use the operands W_D(X) of the list. Supply the old arguments a_D with Y=X, then use the old tail with Y=X. These are independent of f. This gives the required answer X.

It follows already that Z(U) ≤ S′. Encode p by r(E p). Observe this by applying at Y,W_F(Y) and the old F arguments a_F(Y,f). Expanding r gives exactly (1).

For the other projection take z:S′ and define i(z):S. Under generic X,B_D,B_F,H_D,H_F write

    c = z[X,B_F] H_F : X.

Use E at a default p₀. At the leading slots of its S output use X and the generic B_D, but the old W_F(X) for B_F. Use a_F with Y=X and f given a default. In the D positions supply H_D after structural transport on X, using identity at all positive occurrences and **λ_:X.c** at all negative ones. The answer of this application already has the required type A.

Now r(i z) at the fresh X,B_F,H_F of S′ is the old marked head comparison, with Y=X and the following specializations.

* p and f have their defaults. In the old list the B_F slots get the old W_F(X) as usual. The fresh B_F,H_F of the new exterior occur in c.
* Each marker is replaced by its old operand. All the maps are identities except that every v at X from D is the indicated constant at c. Transport on the other occurrences is immaterial by βη.

Consequently every step up to the stopping point holds by ordinary conversion. No cancellation at X has yet been used. There the marked head returns c regardless of its operand. Abstracting over the fresh slots gives z by η. This proves S′ ≤ S. No search for the syntactic site of a last use and no change to only one execution of a repeated site are needed. The conclusion uses the whole earlier comparison ending at the fresh type. With a compound at X, a trailing elimination could defeat the stopping argument.

## Examples, evidence and scope

For the change of result take U=I=∀C.C→C with closed identity i. Write

    S = ∀A X.(X→A)→(A→X)→(I→X)→A
    E p[A,X] t s k = t (s (t (p[X] k))).

Use A=I→Y, X=Y, t y=λ_.y, s v=v i, k=f and tail application to i. The marked head comparison meets the result v at A, then the v at X from t. This first occurrence could cancel against the u coming from s. Instead stop there. In the full comparison the same t position is used a second time and yields the residual v. Here S′=Z(I). On insertion the generic k supplies z[X] k. Replacing both uses of t by the prescribed constant-input version succeeds. Using the old t and the default p₀ fails.

To test active deletion with a shared binder, let T(A)=I→A. Use a leading spine with A,B and three arguments

    h : (B→B)→A→A         g : B→B          k : (B→B)→I→A.
    E p[A,B] h g k = h (g ∘ g) (p[A] (k id)).

Here W_A=Y, W_B=T(Y), h q a=q (λ_.a) i, g=id and k q x=q (λ_.f x) i. The result is p[Y] f. The shared B is used for actual transport in both parts. The marked comparison has cancellations at B within g, between g and h in both directions, and within k. The exceptional slot A has a cancellation between the result and h and a residual pair between h and k. The new encoder deletes h,g and uses B×T(A) at the old B, using the two projections separately. The open equation still holds. Replacing the identity passed into the retained computation by a constant default fails.

For a direct result with two bare operands, take S=∀A B.(Z(I)→B)→(B→A)→A and E p[A,B] k h=h (k p). Use A=B=Y, k w=w[Y] f and h=id. Both maps on the result route cancel. No residual map is needed.

On local c34b0aa plus these changes, Python 3.13.13, `python3 -B experiments/global-projection/leading.py` (SHA-256 `9e50cc63669893bfaf49500d95f398149891760913a393d54a5a44ea6e5a3283`) passed 17 typed checks including Joint and Binary recovery and iteration, with 355 cached contractions against limit 20,000. The auxiliary contraction normalizer works on just these small examples and has no separate fuel counter. Its logs use argument normalization before map cancellation. The first example also uses a separate weak-head check of the stopping order. These are specific witnesses and failed controls. The general arguments use no search. Independent readers checked the two normal forms, specialization, projections and examples, and suggested the simpler fresh-name test and the non-result example. The general statements have no kernel verification. See the separate Lean check of one example below.

**Open.** For example, when the exceptional binder is the leading result, all term arguments in a minimal carrier must be connected to the distinguished one by actual cancellations at **other** binders. The present test permits exactly one such term with no other leading binders. Can descent also remove the argument that carries the continuation itself, even when a hidden type is chosen in that argument?

### Lean experiment on the switch

Question under the [updated exploration rules](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107) on main 2df31f1. Does the two-call example really give **both** open equations with the same projection r, also when the fresh smaller variable cannot be inspected? Ran the following input with `lake env lean --stdin` from `formal/` at local c34b0aa using Lean 4.33.1 (819816b2) and one thread. The imported checker has Git blob e13a6441a36b6abf18b58fcd5dc02a5fdb3bc6f8.

Here enc is E p at free index zero p:Z(I). The term insertZ is i(z) at free index zero z:Z(I) with b:O at index one. The X under the leading two universals has type index zero. In the two occurrences of the changed t under one more lambda, t is at term index three, z at four and k at one. The proof-producing check uses the actual inductives Has and Conv. The conversion proofs go to the displayed common expansion, then use the term and type η constructors. Lean accepted both theorems. The axiom reports were `[propext, Quot.sound]` for typed and `[propext]` for equations. No new axioms. This checks one concrete positive example **between different types** and gives no verification of the general switching argument.

```lean
import FrontierResearch.FiniteSpecialisation.Check
open F17 F17.Tm F17.FiniteSpecialisation.Check
namespace Switch17
def I : Ty := .all (.arr (.var 0) (.var 0))
def O : Ty := .all (.var 0)
def X : Ty := .var 0
def A : Ty := .var 1
def K : Ty := .arr I X
def ZI : Ty := .all (.arr K X)
def S : Ty := .all (.all (.arr (.arr X A) (.arr (.arr A X) (.arr K A))))
def unit : Tm := gen (lam X (var 0))
def run (t w : Tm) : Tm :=
  gen (gen (lam (.arr X A) (lam (.arr A X) (lam K
     (app t (app (var 1) (app t w)))))))
def enc : Tm := run (var 2) (app (inst (var 3) X) (var 0))
def insertZ : Tm := run
  (lam X (app (var 3) (app (inst (var 4) X) (var 1))))
  (app (inst (inst (var 4) ZI) X) (inst (var 4) K))
def r : Tm := lam S (gen (lam K
  (app (app (app (app (inst (inst (var 1) K) X)
    (lam X (lam I (var 1)))) (lam K (app (var 0) unit))) (var 0)) unit)))
set_option maxHeartbeats 600000
theorem typed : Has 0 [] r (.arr S ZI) ∧ Has 0 [ZI] enc S ∧ Has 0 [ZI, O] insertZ S :=
  ⟨sound (by rfl), sound (by rfl), sound (by rfl)⟩
def openEta : Tm := gen (lam K (app (inst (var 1) X) (var 0)))
theorem etaZ : Conv openEta (var 0) :=
  .trans (.gen (.eta K (inst (var 0) X))) (.etaTy (var 0))
theorem equations : Conv (app r enc) (var 0) ∧ Conv (app r insertZ) (var 0) := by
  constructor
  · exact .trans (norm 12 (app r enc)).property etaZ
  · exact .trans (norm 12 (app r insertZ)).property etaZ
#print axioms typed
#print axioms equations
end Switch17
```
