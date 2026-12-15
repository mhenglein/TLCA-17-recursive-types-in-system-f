# Which value survives at a public binding?

[Exact source](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/988501ac1bbb4b3364cc9a36d063fc9e07914399/notes/global-local-views.md) · [Probe files and dependencies](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/988501ac1bbb4b3364cc9a36d063fc9e07914399/experiments/global-projection) · Run the probe commands from the root of that pinned checkout. The historical branch contains other material outside this proof.

15 December 2026 · 17-ARBITRARY · [verification scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7739328678) on local 27d94ca316f48f382d9d02f1b758358f27572c7d, main d36aa20.

**Result of the boundary review.** I find both the local typing and the residual replacement valid under the stated hypotheses. A [separate reconstruction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7739836402) reaches the same negative answer as the [global argument](global-column-cuts.md) under the source interpretation. This is independent agreement on an ordinary proof. The project result remains subject to wider review. The ordinary proof, the Lean results on an abstract machine and on decorated System F syntax, and concrete probes have different scopes. The general monotonicity theorem is outside these Lean checks.

## The exact implication needed

Use Z(X)=∀A.(X→A)→A. A representation of μX.Z(X) at any finite System F type S has to give an open βη split of Z(S) into S. The proposed obstruction compares two types U and V at an arbitrary split U ≤ V. It follows the η tree of d(e p) at fresh p:U using names for the actual executions of bindings between encoder and decoder. One name can appear under many closures. After [separating accesses](global-column-cuts.md#separate-entries), it is **read** at most once across that tree. The programs can privately use any types.

Consider a branch through the exposure of a required head. A prefix ends just before choosing one of its arguments, the residual to be compared to a fresh x. In the [later-binder test](global-column-cuts.md#two-conservation-tests) there are additional parameters and adapters. At the prefix give every public term name read by then the value ⊥. On a syntactic read follow its saved expression in its own environment. At other names give the supplied value, checking at the public domain. Do this also for the initial supplies of the encoder programs. The [two-root counterexample](global-column-cuts.md#a-cancelling-pair-on-an-unentered-root) shows why these supplies matter.

The two necessary conclusions are different.

* **During the prefix**, in a play canonical on just one side, every private argument still meets a binder at its own local type, and all assignments on the verified side pass until an opposing test fails. This holds for **any** mask on public term bindings. It needs no single-read condition, nor equality between a masked value and its saved expression.
* **After the prefix**, unfold the residual in this same valuation, using fresh variables for the marked references. Its raw value must equal x. Here single use matters. The earlier bindings cannot be read in the remaining η traversal, even though they can occur under terms erased by β.

The first claim alone cannot justify the second. A shared binding read before and after the cut can have a perfectly legal second jump and a wrong answer after replacement.

## A local transition proof

### Keep a name at each public crossing

Use a separate chronological number for every type reception. Keep its receiving variable as a rigid free atom on that side. On the sending side keep the entire local operand, including any **earlier** reception names occurring inside it. Exterior introductions have fresh names too. Perform private type substitutions locally. At public term bindings keep distinct term names, including at the roots. The saved code at a public name is the argument expression with its earlier environment. A second field holds the value used when interpreting a term containing that name. These names can be kept even under lambdas by ordinary weakening. They need not be definitions in System F.

More explicitly, deal with a public type W by keeping its written syntax, its caller side and the assignments to its enclosing public type variables. Write Wₚ for W on side p under those assignments. At a slot referring to reception i, Wₚ uses the actual local operand if p supplied it, and its new atom otherwise. Under unopened quantifiers retain the bound indices. Fixed free marker names stay fixed. At a term argument in W reverse caller and callee on its written domain. Save this domain together with just the enclosing assignments in scope there. The position is the one **between** the two adapters. The parameter bound by the inner program after the domain adapter has been applied is local.

The following compression is useful. Treat the consumption of a whole **written public spine** as a single jump, recording all supplies and binder assignments in order inside that jump. Work from long terms and keep administrative reductions delayed. On the caller side a reference to that spine comes with its whole list of written eliminations. On the callee side the supplied long expression begins with the matching introductions. This is imposed by the expected written type before substituting the enclosing actual types. The adapters also expand the whole written spine. At ∀ they transfer the local operand and route the extra list entries. At an arrow they suspend the reverse domain adapters without inspecting either argument. At a written variable they return the local expression unchanged. This applies even at an atomic written domain, where the list can be empty. They leave any eliminations beyond that variable pending. The local adapter calls surrounding the jump reduce by private β. In the machine below, log these administrative term aliases by `Run.aliasAt`. This includes the inner parameter receiving the locally adapted form of a shared binding. Its argument is a lexical expression over earlier names and has the `localOK` property by local typing. Private type aliases are local substitutions. The shared binding itself is logged by `Run.supply`. These operations leave the current result site and pending stack intact, so all supplies and aliases can be recorded before the single `Run.jump`. With no marker, one may use the same description with empty lists.

Two points prevent a circular use of the private matching claim here. First, the original long derivation has a full written list at each occurrence of the public head, before any instantiation. An arrow or universal of a written prefix cannot disappear by substituting into a leaf. Substitution for a term variable restores a saved **closure**, so an operand is entered by a jump only when that occurrence becomes the head. Second, to arrange the stack before jumping at h, push its private tail **from the outside in**, stopping at the result of its written list. If a term with that prefix is itself an unevaluated argument, these pushes are made only on its later entry. The corresponding introduction inside the saved program need not yet be known. It is the next lemma that deals with it. A private name lookup leaves the site unchanged by the previous exact match. At a surviving exterior neutral leave its own prescribed list unpushed. The result is a fresh atom, so there is no further operation. For a selected child choose the terminal site by `Run.child`, take fresh names by `Run.given`, then push their telescope in reverse, taking each term argument by projection of the corresponding cell. Start the root by the same procedure with `Run.start`. This description of exterior steps and the explicit rule for aliases incorporate separate read-only reviews.

### The stack invariant

A site is a party together with a local type. A pending operation has a before and an after site, both on the party pushing it. For application they are A→B and B, with a saved operand at A. For type application they are ∀X.B and B[X:=L], with the same local L. Make an edge from each reception atom to the supplier's site for that operand. Follow edges only at the **top** of a type. A site other than a reception is a base, including the whole of any compound. Each new edge attaches a fresh vertex. Two bases joined by a walk are equal, including party, by [the forest lemma](global-column-cuts.md#what-lean-checked).

Keep a walk from the current local result site to the before site of the next pending operation. Keep one also from each after site to the next before site. An empty remaining stack imposes no such condition. Require each saved term operand to pass at its sending site if this is the verified party. Record a passing value for every binding received by this party.

1. Pushing a local operation inserts an identity link at the front. Its after site is the old result site by local typing.
2. At a public jump, evaluate the written prefix successively in both views. At ∀, substituting the operand in the supplied view and the fresh atom in the receiving view gives exactly the two views in the extended assignment. At an arrow keep the two result views. Thus both views reach the **same binder number** at the terminal variable of this spine, and the change in site is its edge in one direction or the other. Concatenate that edge with the old first link, keeping all saved operations. This uses no equality of the predicates at the ends of the edge. In the decorated prefix there is no jump to a terminal marker, since all selected marker positions are on a later type path.
3. When an introduction meets a pending private operation, its compound site and the before site are both bases. They must be identical. Hence the sorts agree as well. A term argument has the exact local domain of this binder. A type argument substitutes the same local operand into equal bodies. In both cases continue at the after site. There is no need to identify the interiors of two equal closed instantiations seen across a public boundary.
4. A required exterior argument starts a new pass at its own local type. Ancestor assignments are still available. Bindings in a discarded scope can be retained as unused names. A new name is supplied when a fresh exterior input is introduced.

This closed induction establishes the **syntactic** invariant independently of predicate choices. Start with all predicates total if using the formal machine below. It determines the actual local types of private bindings before using any semantic preservation property at those bindings. In particular two lookups at the same external code need not denote the same reception.

### Interpreting the very same run

Fix the side q being verified. Use [the raw model](global-column-cuts.md#a-small-semantics-for-the-two-tests). The interpretation of an arrow is an operation on two predicates. The interpretation of a universal is an operation on a function from predicates to predicates. More explicitly, it sends F to the predicate on r requiring r applied to the code of every closed tag L to pass F(P) for every P in the menu at L. This operation needs no other information about the free variables of the body. Free marker names have their prescribed predicates. At every reception use the chosen predicate for its atom. At an operand supplied by q require just the canonical choice, the predicate of that local operand. The paired pins of the game impose this for the fixed transfers. For free choices it can be played when the operand is supplied, since all the names in its local view already exist.

At a gate, the interpretation of W using the chosen public predicates agrees with that of W_q. Indeed at a free slot either q received it, so its atom has the chosen predicate, or q supplied it, when canonicity gives the equality. Unopened quantifiers give the same extension of the two interpretations by any predicate. No corresponding assertion about the opponent's local interpretation is needed. In particular this induction does not substitute a predicate for the interior of a compound.

For each argument expression at a local site use ordinary typing of that **lexical subterm**. It supplies a function of the earlier term assignments which passes for every passing local environment on q if authored by q. This is the premise called `localOK` below. To see the environment explicitly, order all earlier term bindings in reverse creation order. A free occurrence in the saved term uses the entry retained for that occurrence in its saved environment. Ignore any other entries. In a q expression these lookups are all of q bindings, including received names at their q types. An old name captured under different binders still has the same local type by weakening. Instantiate private type parameters in this judgement using the already determined local substitutions. Public reception atoms can be given their actual closed tags and their chosen predicates. The [width condition](global-column-cuts.md#a-small-semantics-for-the-two-tests) holds after choosing the selector later than the finite traversal. This proves the premise by the typing induction, even if none of the earlier values agrees with the code of an earlier jump.

Now append term assignments in chronological order. A marked public supply gives ⊥, which passes everywhere. At an unmarked supply from q, local typing gives passage and the gate equality transfers it to the test. At an unmarked supply to q, until opponent failure the test passes and the gate equality transfers it to the receiving variable. Private term operands pass when pushed, and the private match uses precisely that site at binding. A jump consults the reference for the **code**, carrying only the earlier names saved with it. No rule types the code by assuming that it denotes its replacement. Future computations using these names still have passing assignments. The same demonstration works for the other canonical side on a separate play. Simultaneous canonicity on both sides of a transfer would be an extra hypothesis.

In the common-child test there are no masks, and one can start after earlier canonical assignments. In the later-binder test mark exactly the entries already used through exposure of the neutral. Run the argument including the initial supplies. In either direction the conditional hypothesis about opposing tests is needed only up to the first failure. On a first failing supply by q, apply the invariant up to its preparation and the gate equality at that supply, a contradiction.


## Why the residual answer survives

At the cut retain the argument closure and its lexical environment, including any private operands captured from earlier calls. For this calculation merge the marker types and take the maps to be identities. Unfold earlier assignments from newest to oldest. When a public term binding i occurs, put a node

    ref i (saved argument, recursively unfolded) (fresh variable at its actual type)

at that occurrence. Earlier private assignments unfold ordinarily. A root input is also a public binding. Creation times decrease in saved expressions, so this is a finite System F syntax tree with extra binary nodes. Give the fresh variables value ⊥. The types in this tree are now **actual substituted types**, regardless of the possibly different local views used to prove the prefix property. Each node has two alternatives at the same type by ordinary substitution. Interpret a marked node by the fresh variable and any other node by the saved argument. Induction on creation time gives exactly the modified raw value of the residual, including through private assignments. Equal raw tags at the distinct marker names and identity values at the maps then give that same value before identification.

There is a direct way to lift the remaining unshared traversal to this decorated tree. Maintain the focus and the pending list, with every closure represented by its unfolding. Pushing an operation just changes the focus. At term β substitute the annotated operand through the body, keeping **both** branches of every node and shifting under either sort of binder. At type β do the same with its type operand. A lookup of an earlier private name is already incorporated by unfolding. A lookup of an earlier public name i is exactly removal of its node at the head, recording i, keeping any waiting operations. No other move looks under a node. A later binding created after the cut needs no node and uses ordinary substitution. These rules agree with delayed lookup by induction on the steps. In particular a substituted operand can duplicate a node, but forming such copies makes no read. On descent at a neutral use the corresponding argument unfolding. Under fresh exterior parameters lift both terms and append the corresponding fresh argument. These are exactly the constructors `Route`, `Args` and `Visit` below. The traversal reaching a variable at every prescribed head determines a visit to the original fresh x. At a type binder only marker-list variables, maps and defaults occur in the added list expressions. At an arrow the structural adapter is λz.adapt_result(v (adapt_domain z)), using its old subject v and z once each. At a leaf the subject is unchanged. Thus a lookup of an old operand is needed exactly at the simulated demand for it. There is no extra inspection of an old operand for a marker. At the extra exterior argument the list calculation uses only the carried entries and identities. Each public list entry on that path is introduced after the cut, so it needs no node.

Every read in this visit is therefore an actual read of a public reference made earlier. In the unrolled traversal no such read repeats an earlier **read**, and no two of them use the same binding. A first repeated address in the generated syntax could not be a body or function position without a prior repeat of its parent. An operand block is pushed once. It is either consumed at one β with fresh lookups into the block, or distributed once among the children of one surviving head. No rule stores a copy of the pending list. Exterior projection duplicates only insertions of a fresh neutral, since the paired insertion is entered only on p or on such a neutral. A suspended projection of one of its arguments is entered only at descent from that neutral. The list of public reads through the cut concatenated with this list has no duplicate. In the shape of the proof above this is where separation is necessary. The next check proves that the interpreted decorated residual is well typed and convertible to x. Hence its raw value is x. This uses neither an equality of the two local interpretations nor a converse from a raw semantic equation to typed conversion.

## What was checked in Lean

Both focused tests used Lean v4.33.1 with one thread, in formal/ by `lake env lean --stdin`. The exact inputs are below. No new library files. Exploratory versions first used a reserved identifier and then an incorrect argument order for term substitution. The latter gave the wrong β target and failed. The explicit `X.put 0 u b` below puts u into b. Only the final inputs count.

### Can a masked supply spoil a later private match or a verified supply?

The machine below admits any finite sequence of the indicated local operations. `Run` carries a proposition h logging the local supply property even at masked names, successful unmasked tests and equal private sites at *all* pops. It does not assume h. It needs local semantic typing of newly pushed arguments and supplies at their **sending** sites, canonicity on one side at type transfers, and successful unmasked tests when the opponent supplies. It may start new passes only with no pending operations. A public jump uses the saved label independently of its assigned value. The written shape W uses de Bruijn indices. `T.rx i` is an opaque received name and `T.free` includes fresh exterior names and fixed markers. Freshness in the actual run permits numbering the receptions as in the earlier forest test. Local type operands have no dangling bound indices. The suffix of the number assignment beyond the trace can be filled by free atoms.

`terminal` identifies the terminal on each side from the same written shape, older assignment and opening indices. `gateEq` proves the public predicate equality by structural induction. `preserve` proves h with validity of the possibly masked environment and the pending stack. `matchNext` gives both the party and the full local type **before** consuming the next operation whenever a constructor is exposed. It therefore also rules out a mismatch in the sort of that operation. The printed axiom lists were propext and Quot.sound for the private forest and terminal results, with Classical.choice also for gateEq, preserve and matchNext.

The scope is an abstract transition theorem. The input premise `localOK` concerns the expression in any passing assignment to the earlier slots. It does not assert that the actual environment passes. There is no checked extractor from a typed program to a `Run`, no implementation of the player's strategy or raw model in this input, and no use of a marked value as an operator implementing its saved jump. The bridge from syntax to the operations is the preceding ordinary argument.

<details>
<summary>Local transition input</summary>

```lean
import Init
namespace Roots17

-- The receiving atoms are numbered in creation order.
-- A base encodes a party and the full local syntax, including old names.
inductive View (Base : Type) where
  | base : Base → View Base
  | recv : Nat → View Base
open View
variable {Base : Type}

def Earlier (n : Nat) : View Base → Prop
  | .base _ => True
  | .recv k => k < n

inductive Walk (s : Nat → View Base) : View Base → View Base → Prop where
  | nil (v) : Walk s v v
  | link (n) : Walk s (.recv n) (s n)
  | sym {u v} : Walk s u v → Walk s v u
  | join {u v w} : Walk s u v → Walk s v w → Walk s u w

variable (s : Nat → View Base) (hs : ∀ n, Earlier n (s n))
def erase (h : ∀ n, Earlier n (s n)) (v : View Base) : Base :=
  match v with
  | .base b => b
  | .recv n => erase h (s n)
termination_by match v with | .base _ => 0 | .recv n => n+1
decreasing_by
  have lt := h n
  cases e : s n with
  | base b => simp
  | recv k => rw [e] at lt; exact Nat.succ_lt_succ lt

include hs in
theorem privateJoin (x y : Base) (path : Walk s (.base x) (.base y)) : x = y := by
  have keep (a b) (w : Walk s a b) : erase s hs a = erase s hs b := by
    induction w with
    | nil => rfl
    | link n => rw [erase]
    | sym _ ih => exact ih.symm
    | join _ _ ih jh => exact ih.trans jh
  simpa only [erase] using keep _ _ path
#print axioms privateJoin
end Roots17
namespace Boundary17
open Roots17
inductive T where
  | bound (i : Nat)
  | free (i : Nat)
  | rx (i : Nat)
  | arr (a b : T)
  | all (b : T)
abbrev L := Bool × T

def view : L → View L
  | (_, .rx i) => .recv i
  | x => .base x

inductive W where
  | var (j : Nat)
  | mark (i : Nat)
  | arr (a b : W)
  | all (b : W)

-- Input q has locally closed type, d is the outer binder being opened.
def sub (d : Nat) (q : T) : T → T
  | .bound j => if j = d then q else .bound j
  | .arr a b => .arr (sub d q a) (sub d q b)
  | .all b => .all (sub (d+1) q b)
  | t => t

abbrev Ids := Nat → Nat
def extendIds (i : Nat) (e : Ids) : Ids
  | 0 => i
  | n+1 => e n

structure Port where
  caller : Bool
  shape : W
  env : Ids

def original : W → Prop
  | .mark _ => False
  | .var _ => True
  | .arr _ b | .all b => original b

def locallyClosed (d : Nat) : T → Prop
  | .bound j => j < d
  | .arr a b => locallyClosed d a ∧ locallyClosed d b
  | .all b => locallyClosed (d+1) b
  | _ => True

theorem subClosed (t : T) (d : Nat) (q : T) (ok : locallyClosed d t) :
    sub d q t = t := by
  induction t generalizing d with
  | bound j => simp [sub, Nat.ne_of_lt (show j < d from ok)]
  | free | rx => rfl
  | arr a b ha hb => rw [sub,ha d ok.1,hb d ok.2]
  | all b hb => rw [sub,hb _ ok]

abbrev Pred (R : Type) := R → Prop

structure Ops (R : Type) where
  named : Nat → Pred R
  chosen : Nat → Pred R
  fn : Pred R → Pred R → Pred R
  poly : (Pred R → Pred R) → Pred R

variable {R : Type}
def add (v : Pred R) (e : Nat → Pred R) : Nat → Pred R
  | 0 => v
  | n+1 => e n

def interp (o : Ops R) (e : Nat → Pred R) : T → Pred R
  | .bound j => e j
  | .free n => o.named n
  | .rx i => o.chosen i
  | .arr a b => o.fn (interp o e a) (interp o e b)
  | .all b => o.poly fun v => interp o (add v e) b

def written (o : Ops R) (e : Nat → Pred R) : W → Pred R
  | .var j => e j
  | .mark n => o.named n
  | .arr a b => o.fn (written o e a) (written o e b)
  | .all b => o.poly fun v => written o (add v e) b

theorem stable (o : Ops R) (e f : Nat → Pred R) (t : T) (d : Nat)
    (h : locallyClosed d t) (same : ∀ j, j < d → e j = f j) : interp o e t = interp o f t := by
  induction t generalizing d e f with
  | free | rx => rfl
  | bound j => exact same j h
  | arr a b ha hb => rw [interp,interp,ha e f d h.1 same,hb e f d h.2 same]
  | all b hb =>
    simp only [interp]
    apply congrArg o.poly
    funext v
    apply hb _ _ (d+1) h
    intro j lt
    cases j with
    | zero => rfl
    | succ j => exact same j (Nat.lt_of_succ_lt_succ lt)

def meaning (o : Ops R) (l : L) := interp o (fun _ _ => True) l.2

structure Model (R : Type) where
  q : Bool
  bot : R
  o : Ops R
  univ : ∀ t, meaning o t bot
  port : Nat → Port
  src : Nat → L
  closed : ∀ i, locallyClosed 0 (src i).2
  canonical : ∀ i, (src i).1 = q → meaning o (src i) = o.chosen i
  past : ∀ i, Earlier i (view (src i))

variable (m : Model R)
def pass (a : L) (v : R) := a.1 = m.q → meaning m.o a v
def link (a b : L) := Walk (fun i => view (m.src i)) (view a) (view b)
def received (i : Nat) : L := (!(m.src i).1, .rx i)

-- The two views at the terminal of a public prefix, caller then callee.
inductive EndAt : L → L → Prop where
  | first (i) : EndAt (received m i) (m.src i)
  | second (i) : EndAt (m.src i) (received m i)

theorem bridge {a b} (e : EndAt m a b) : link m b a := by
  cases e with
  | first i => exact .sym (.link i)
  | second i => exact .link i

-- Environments point to actual receptions, in de Bruijn order.
def face (p : Bool) (i : Nat) : T := if (m.src i).1 = p then (m.src i).2 else .rx i

def paint (p : Bool) (e : Ids) (d : Nat) : W → T
  | .mark i => .free i
  | .var i => if i < d then .bound i else face m p (e (i-d))
  | .arr a b => .arr (paint p e d a) (paint p e d b)
  | .all b => .all (paint p e (d+1) b)

theorem paintStep (p : Bool) (e : Ids) (d i : Nat) (w : W) :
    sub d (face m p i) (paint m p e (d+1) w) =
      paint m p (extendIds i e) d w := by
  induction w generalizing d with
  | mark => rfl
  | var j =>
    simp only [paint]
    by_cases lt : j < d
    · simp [lt,show j < d+1 by omega,sub,show j ≠ d by omega]
    by_cases eq : j = d
    · subst j; simp [sub,extendIds]
    rw [if_neg (show ¬j < d+1 by omega), if_neg lt,
        show j - d = j - (d+1) + 1 by omega, extendIds]
    generalize face m p i = u
    unfold face
    split
    · apply subClosed
      have larger (t : T) (d k : Nat) (le : d ≤ k) (h : locallyClosed d t) :
          locallyClosed k t := by
        induction t generalizing d k with
        | free | rx => trivial
        | bound j => exact Nat.lt_of_lt_of_le h le
        | arr a b ha hb => exact ⟨ha _ _ le h.1, hb _ _ le h.2⟩
        | all b hb => exact hb _ _ (Nat.succ_le_succ le) h
      exact larger _ 0 _ (Nat.zero_le d) (m.closed _)
    · rfl
  | arr a b ha hb => simp only [paint,sub,ha,hb]
  | all b h => simp only [paint,sub,h]

-- op enumerates the opening's successive fresh type receptions.
def peel (p : Bool) (op : Ids) : W → T → T
  | .arr _ b, .arr _ t => peel p op b t
  | .all b, .all t => peel p (fun j => op (j+1)) b (sub 0 (face m p (op 0)) t)
  | _, t => t

def key (e op : Ids) : W → Nat
  | .var j => e j
  | .mark _ => 0
  | .arr _ b => key e op b
  | .all b => key (extendIds (op 0) e) (fun j => op (j+1)) b

theorem terminal (p : Bool) (e op : Ids) (w : W) (ok : original w) :
    peel m p op w (paint m p e 0 w) = face m p (key e op w) := by
  induction w generalizing e op with
  | mark => contradiction
  | var j => simp [paint,peel,key]
  | arr a b _ hb => exact hb e op ok
  | all b hb =>
    simp only [paint,peel,key]
    rw [paintStep m p e 0 (op 0) b]
    exact hb _ _ ok

def slot (id : Nat) (p : Bool) : L :=
  (p, paint m p (m.port id).env 0 (m.port id).shape)
def exitAt (id : Nat) (op : Ids) (p : Bool) : L :=
  (p, peel m p op (m.port id).shape (slot m id p).2)

theorem bothEnds (id : Nat) (op : Ids) (p : Bool)
    (orig : original (m.port id).shape) :
    EndAt m (exitAt m id op p) (exitAt m id op (!p)) := by
  simp only [exitAt,slot,terminal m _ _ _ _ orig]
  generalize key _ _ _ = i
  have f := EndAt.first (m:=m) i
  have s := EndAt.second (m:=m) i
  obtain ⟨q,t,e⟩ : ∃ q t, m.src i = (q,t) := ⟨_,_,rfl⟩
  cases p <;> cases q <;> simp [face,received,e] at f s ⊢
  all_goals first | exact f | exact s

-- A raw assignment and an arbitrary label for the saved code are distinct.
structure Cell (R : Type) where
  slot : L
  val : R
  code : Option Nat
abbrev Env (R : Type) := List (Cell R)
def good (g : Env R) := ∀ c ∈ g, pass m c.slot c.val
def localOK (g : Env R) (a : L) (f : List R → R) :=
  ∀ d : Env R, d.map Cell.slot = g.map Cell.slot → good m d → pass m a (f (d.map Cell.val))

inductive Frame (R : Type) where
  | app (p : Bool) (a b : T) (v : R)
  | inst (p : Bool) (b u : T)
def before : Frame R → L
  | .app p a b _ => (p,.arr a b)
  | .inst p b _ => (p,.all b)
def after : Frame R → L
  | .app p _ b _ => (p,b)
  | .inst p b u => (p,sub 0 u b)
def safe : Frame R → Prop
  | .app p a _ v => pass m (p,a) v
  | .inst .. => True

def stack (a : L) : List (Frame R) → Prop
  | [] => True
  | f :: fs => link m a (before f) ∧ safe m f ∧ stack (after f) fs

theorem slide {x y k} (e : EndAt m x y) (h : stack m x k) : stack m y k := by
  cases k with
  | nil => trivial
  | cons f fs => exact ⟨.join (bridge m e) h.1,h.2⟩

theorem onFace (p : Bool) (hp : p = m.q) (i : Nat) (a : Nat → Pred R) :
    interp m.o a (face m p i) = m.o.chosen i := by
  unfold face
  split
  next h =>
    exact (stable m.o a (fun _ _ => True) _ 0 (m.closed i) (by intro j hj; omega)).trans
      (m.canonical i (h.trans hp))
  next => rfl

def mix (e : Ids) (d : Nat) (a : Nat → Pred R) (j : Nat) :=
  if j < d then a j else m.o.chosen (e (j-d))

theorem paintSound (p : Bool) (hp : p = m.q) (w : W) (e : Ids) (d : Nat)
    (a : Nat → Pred R) :
    interp m.o a (paint m p e d w) = written m.o (mix m e d a) w := by
  induction w generalizing a d with
  | mark => rfl
  | var j =>
    simp only [paint,written,mix]
    split
    · rfl
    · exact onFace m p hp _ _
  | arr s t hs ht => simp only [paint,interp,written,hs,ht]
  | all b hb =>
    simp only [paint,interp,written]
    apply congrArg m.o.poly
    funext v
    rw [hb]
    apply congrArg (fun e => written m.o e b)
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [mix,add]

def gate (id : Nat) :=
  written m.o (fun j => m.o.chosen ((m.port id).env j)) (m.port id).shape

theorem gateEq (id : Nat) (p : Bool) (hp : p = m.q) :
    gate m id = meaning m.o (slot m id p) := by
  unfold gate meaning slot
  simp only [paintSound m p hp]
  apply congrArg (fun e => written m.o e (m.port id).shape)
  funext j
  simp [mix]

def callSide (id : Nat) := (m.port id).caller
def input (id : Nat) := slot m id (callSide m id)
def output (id : Nat) := slot m id (!(callSide m id))

inductive Run : Env R → L → List (Frame R) → Prop → Prop where
  | start (x) : Run [] x [] True
  | child {g x h} (r : Run g x [] h) (y) : Run g y [] h
  | given {g x k h} (r : Run g x k h) (a v) (ok : pass m a v) :
      Run (⟨a,v,none⟩::g) x k h
  | aliasAt {g x k h} (r : Run g x k h) (a : L) (f : List R → R)
      (ty : localOK m g a f) : Run (⟨a,f (g.map Cell.val),none⟩::g) x k h
  | supply {g x k h} (r : Run g x k h) (id : Nat) (f : List R → R)
      (mask : Bool)
      (ty : localOK m g (output m id) f)
      (opp : mask = false → (output m id).1 ≠ m.q → gate m id (f (g.map Cell.val))) :
      Run (⟨input m id,if mask then m.bot else f (g.map Cell.val),some id⟩::g) x k
        (h ∧ pass m (output m id) (f (g.map Cell.val)) ∧
          (mask = false → gate m id (f (g.map Cell.val))))
  | jump {g k h} (id : Nat) (op : Ids)
      (r : Run g (exitAt m id op (callSide m id)) k h)
      (orig : original (m.port id).shape)
      (saved : ∃ v, (⟨input m id,v,some id⟩ : Cell R) ∈ g) :
      Run g (exitAt m id op (!(callSide m id))) k h
  | push {g p b k h} (r : Run g (p,b) k h) (a) (f) (ty : localOK m g (p,a) f) :
      Run g (p,.arr a b) (.app p a b (f (g.map Cell.val))::k) h
  | pushTy {g p k h} (b u) (r : Run g (p,sub 0 u b) k h) :
      Run g (p,.all b) (.inst p b u::k) h
  | beta {g p a b q c d v k h}
      (r : Run g (p,.arr a b) (.app q c d v::k) h) :
      Run (⟨(p,a),v,none⟩::g) (p,b) k (h ∧ (p,a,b) = (q,c,d))
  | betaTy {g p b q d u k h} (r : Run g (p,.all b) (.inst q d u::k) h) :
      Run g (p,sub 0 u b) k (h ∧ (p,b) = (q,d))

theorem extend {g : Env R} {a v id} (hg : good m g) (hv : pass m a v) :
    good m (⟨a,v,id⟩::g) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact hv
  · exact hg c hc

theorem preserve {g x k h} (r : Run m g x k h) : good m g ∧ stack m x k ∧ h := by
  induction r with
  | start x => exact ⟨(by intro c hc; cases hc), trivial, trivial⟩
  | child _ _ ih => exact ⟨ih.1,trivial,ih.2.2⟩
  | given _ _ _ ok ih => exact ⟨extend m ih.1 ok,ih.2⟩
  | aliasAt _ _ _ ty ih => exact ⟨extend m ih.1 (ty _ rfl ih.1), ih.2⟩
  | @supply g x k h r id f mask ty opp ih =>
    have ok (n : mask = false) : gate m id (f (g.map Cell.val)) := by
      by_cases eq : (output m id).1 = m.q
      · rw [gateEq m id (!(callSide m id)) eq]
        exact ty _ rfl ih.1 eq
      · exact opp n eq
    refine ⟨extend m ih.1 ?_,ih.2.1,ih.2.2,ty _ rfl ih.1,ok⟩
    intro eq
    cases mask with
    | true => exact m.univ _
    | false => unfold input; rw [← gateEq m id (callSide m id) eq]; exact ok rfl
  | jump id op _ orig _ ih =>
    exact ⟨ih.1,slide m (bothEnds m id op _ orig) ih.2.1,ih.2.2⟩
  | push r a f ty ih =>
    exact ⟨ih.1,⟨.nil _,ty _ rfl ih.1,ih.2.1⟩,ih.2.2⟩
  | pushTy b u r ih => exact ⟨ih.1,⟨.nil _,trivial,ih.2.1⟩,ih.2.2⟩
  | @beta g p a b q c d v k h r ih =>
    have e : (p,T.arr a b) = (q,T.arr c d) :=
      privateJoin (fun i => view (m.src i)) m.past _ _ ih.2.1.1
    cases e
    exact ⟨extend m ih.1 ih.2.1.2.1,ih.2.1.2.2,ih.2.2,rfl⟩
  | @betaTy g p b q d u k h r ih =>
    have e : (p,T.all b) = (q,T.all d) :=
      privateJoin (fun i => view (m.src i)) m.past _ _ ih.2.1.1
    cases e
    exact ⟨ih.1,ih.2.1.2.2,ih.2.2,rfl⟩

theorem matchNext {g x f fs h} (r : Run m g x (f::fs) h)
    (compound : view x = .base x) : x = before f := by
  have e : view (before f) = .base (before f) := by cases f <;> rfl
  have w := (preserve m r).2.1.1
  unfold link at w
  rw [compound,e] at w
  exact privateJoin _ m.past _ _ w

#print axioms gateEq
#print axioms terminal
#print axioms preserve
#print axioms matchNext
end Boundary17
```
</details>

### Does erasing earlier reads preserve the typed residual answer?

Here `Checks` is ordinary typing extended by equally typed alternatives. `Route` allows β at the head with both kinds of operation pending and records a public read only at the head. `Visit` introduces fresh arguments of either sort or checks the whole neutral list. `Replay17.result` uses the actual `F17.Has` and `F17.Conv` of [SystemF.lean](../formal/FrontierResearch/SystemF.lean). For an annotated tree, a typing derivation, the type of the requested variable in the same context, a completed visit to the requested variable, and the stated no-duplicate condition, it proves typing of both endpoints and raw βη conversion after masking. The actual application chooses the domain in the η test from the exterior type. The theorem does not type each intermediate of a raw conversion. Its printed dependencies are propext and Quot.sound. The theorem does not construct the unrolling, the annotated term or its visit.

<details>
<summary>Residual input</summary>

```lean
import FrontierResearch.SystemF
namespace Replay17
open F17

inductive X where
  | var (i : Nat)
  | app (f u : X)
  | lam (a : Ty) (b : X)
  | inst (f : X) (a : Ty)
  | gen (b : X)
  | ref (id : Nat) (saved replacement : X)

def emit (kill : Nat → Bool) : X → Tm
  | .var i => .var i
  | .app f u => .app (emit kill f) (emit kill u)
  | .lam a b => .lam a (emit kill b)
  | .inst f a => .inst (emit kill f) a
  | .gen b => .gen (emit kill b)
  | .ref i s r => if kill i then emit kill r else emit kill s

namespace X
def liftTy (k : Nat) : X → X
  | var i => var i
  | app f u => app (f.liftTy k) (u.liftTy k)
  | lam a b => lam (a.liftAt k) (b.liftTy k)
  | inst f a => inst (f.liftTy k) (a.liftAt k)
  | gen b => gen (b.liftTy (k+1))
  | ref i s r => ref i (s.liftTy k) (r.liftTy k)

def putTy (k : Nat) (u : Ty) : X → X
  | var i => var i
  | app f x => app (f.putTy k u) (x.putTy k u)
  | lam a b => lam (Ty.put k u a) (b.putTy k u)
  | inst f a => inst (f.putTy k u) (Ty.put k u a)
  | gen b => gen (b.putTy (k+1) (u.liftAt 0))
  | ref i s r => ref i (s.putTy k u) (r.putTy k u)

def liftAt (k : Nat) : X → X
  | var i => var (if i < k then i else i+1)
  | app f u => app (f.liftAt k) (u.liftAt k)
  | lam a b => lam a (b.liftAt (k+1))
  | inst f a => inst (f.liftAt k) a
  | gen b => gen (b.liftAt k)
  | ref i s r => ref i (s.liftAt k) (r.liftAt k)

def put (k : Nat) (u : X) : X → X
  | var i => if i < k then var i else if i = k then u else var (i-1)
  | app f x => app (put k u f) (put k u x)
  | lam a b => lam a (put (k+1) (u.liftAt 0) b)
  | inst f a => inst (put k u f) a
  | gen b => gen (put k (u.liftTy 0) b)
  | ref i s r => ref i (put k u s) (put k u r)
end X

variable (m : Nat → Bool)
theorem la (x : X) (k) : emit m (x.liftAt k) = (emit m x).liftAt k := by
  induction x generalizing k <;> simp_all [emit,X.liftAt,Tm.liftAt]
  split <;> rfl
theorem lt (x : X) (k) : emit m (x.liftTy k) = (emit m x).liftTy k := by
  induction x generalizing k <;> simp_all [emit,X.liftTy,Tm.liftTy]
  split <;> rfl
theorem pt (x : X) (k a) : emit m (x.putTy k a) = (emit m x).putTy k a := by
  induction x generalizing k a <;> simp_all [emit,X.putTy,Tm.putTy]
  split <;> rfl
theorem pa (x : X) (k a) : emit m (X.put k a x) = Tm.put k (emit m a) (emit m x) := by
  induction x generalizing k a <;> simp_all [emit,X.put,Tm.put,la,lt]
  · split <;> first | rfl | split <;> rfl
  · split <;> rfl

def clean (s : List Nat) := ∀ i ∈ s, m i = false

inductive Route : X → X → List Nat → Prop where
  | still (x) : Route x x []
  | read (i s r) : Route (.ref i s r) s [i]
  | push {f g s} (u) : Route f g s → Route (.app f u) (.app g u) s
  | pushTy {f g s} (a) : Route f g s → Route (.inst f a) (.inst g a) s
  | beta (a b u) : Route (.app (.lam a b) u) (X.put 0 u b) []
  | betaTy (b a) : Route (.inst (.gen b) a) (b.putTy 0 a) []
  | seq {x y z s t} : Route x y s → Route y z t → Route x z (s++t)

theorem both {s t} (c : clean m (s++t)) : clean m s ∧ clean m t :=
  ⟨fun i h => c i (List.mem_append.mpr (.inl h)),fun i h => c i (List.mem_append.mpr (.inr h))⟩

theorem keeps {x y s} (step : Route x y s) (c : clean m s) :
    Conv (emit m x) (emit m y) := by
  induction step with
  | still => exact .refl
  | read i _ _ => simp only [emit,c i (by simp),Bool.false_eq_true,if_false]; exact .refl
  | push _ _ ih => exact .app (ih c) .refl
  | pushTy _ _ ih => exact .inst _ (ih c)
  | beta _ _ _ => rw [pa]; exact .beta _ _ _
  | betaTy _ _ => rw [pt]; exact .betaTy _ _
  | seq _ _ ih jh => exact .trans (ih (both m c).1) (jh (both m c).2)

mutual
  inductive Visit : X → Tm → List Nat → Prop where
    | fn {x y s} (a : Ty) :
        Visit (.app (x.liftAt 0) (.var 0)) (.app (y.liftAt 0) (.var 0)) s → Visit x y s
    | poly {x y s} :
        Visit (.inst (x.liftTy 0) (.var 0)) (.inst (y.liftTy 0) (.var 0)) s → Visit x y s
    | stop {x z y s t} : Route x z s → Args z y t → Visit x y (s++t)
  inductive Args : X → Tm → List Nat → Prop where
    | neutral (i) : Args (.var i) (.var i) []
    | term {u v x y s t} : Args u v s → Visit x y t → Args (.app u x) (.app v y) (s++t)
    | type {u v s} (a) : Args u v s → Args (.inst u a) (.inst v a) s
end

theorem replay {x y s} (h : Visit x y s) : clean m s → Conv (emit m x) y := by
  induction h using Visit.rec (motive_2 := fun u v t _ => clean m t → Conv (emit m u) v) with
  | fn a _ ih =>
    intro c
    have q := ih c
    simp only [emit,la] at q
    exact .trans (.symm (.eta a _)) (.trans (.lam a q) (.eta a _))
  | poly _ ih =>
    intro c
    have q := ih c
    simp only [emit,lt] at q
    exact .trans (.symm (.etaTy _)) (.trans (.gen q) (.etaTy _))
  | stop r _ ih => exact fun c => .trans (keeps m r (both m c).1) (ih (both m c).2)
  | neutral => exact .refl
  | term _ _ ih jh c => exact .app (ih (both m c).1) (jh (both m c).2)
  | type a _ ih c => exact .inst a (ih c)

theorem atCut {x i s} (old : List Nat) (h : Visit x (.var i) s)
    (once : (old ++ s).Nodup) : Conv (emit (fun j => decide (j ∈ old)) x) (.var i) := by
  apply replay _ h
  intro j hj
  have no : j ∉ old := fun prev => (List.pairwise_append.mp once).2.2 j prev j hj rfl
  simp [no]

inductive Checks : Nat → List Ty → X → Ty → Prop where
  | var {n} {g : List Ty} {i : Nat} {a} : g[i]? = some a → Checks n g (.var i) a
  | app {n g f x a b} : Checks n g f (.arr a b) → Checks n g x a → Checks n g (.app f x) b
  | lam {n g a b x} : Ty.ok n a → Checks n (a::g) x b → Checks n g (.lam a x) (.arr a b)
  | inst {n g f a b} : Checks n g f (.all b) → Ty.ok n a →
      Checks n g (.inst f a) (Ty.put 0 a b)
  | gen {n g x b} : Checks (n+1) (g.map (Ty.liftAt 0)) x b → Checks n g (.gen x) (.all b)
  | ref {n g x y a} (i) : Checks n g x a → Checks n g y a → Checks n g (.ref i x y) a

theorem typed {n g x a} (h : Checks n g x a) : Has n g (emit m x) a := by
  induction h with
  | var h => exact .var h
  | app _ _ f u => exact .app f u
  | lam h _ ih => exact .lam h ih
  | inst _ h ih => exact .inst ih h
  | gen _ ih => exact .gen ih
  | ref i _ _ s r => rw [emit]; split <;> assumption

theorem result {n g x a i s} (old : List Nat) (ty : Checks n g x a)
    (rhs : g[i]? = some a) (h : Visit x (.var i) s) (once : (old ++ s).Nodup) :
    let y := emit (fun j => decide (j ∈ old)) x
    Has n g y a ∧ Has n g (.var i) a ∧ Conv y (.var i) :=
  ⟨typed _ ty,.var rhs,atCut old h once⟩

#print axioms result
end Replay17
```
</details>

## From these two facts to the conservation tests

I checked both games against the [independent reconstruction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/09f94016d8fdcb7a003b1b9279c174c4eaf2b010/notes/global-frontier-review.md). Here are the checks that connect the local proof to the [signed equalities](global-column-cuts.md#two-conservation-tests).

* In the common-child game, fix the earlier prefix canonically. It precedes both fresh names, hence no varied predicate has been used in it. Continue with all gates of the segment. On descent into an exterior argument the two local types are the types of that argument at its introduction and at its required exterior head. An inherited type parameter keeps its own assignment on each side by lexical scope. For a new parameter the head operand is literally the fresh variable after actual substitution. Following its local assignments back through private substitutions and the fresh public names gives precisely its list of transfers. Thus the two interpretations at the selected domain use the endpoints of those lists even if the exterior binders were introduced at different passes.
* In the later-binder game, use the whole prefix and mask the old reads. Every new public marker argument is still in an unentered domain. An old gate's written domain after insertion may contain several such arguments. A transfer belongs to exactly one unentered gate, the first unentered address going down from its root. Earlier domains containing it have already been entered and their tests disappear. An unentered root is itself such a gate. These are all the tests used by the machine. In particular no earlier marked **value** supplies data needed to justify a private type match. A later computation can need the **expression** saved at that binding. The residual proof starts with the closure reached by that earlier jump.
* For either list, read from the establishing side. Its public supplies at positions 3,5,… are bare forwards of the previous reception, so canonical play needs equalities of 2 with 3, 4 with 5, and so on, plus the starting predicate at position 1. The other side requires 1 with 2, 3 with 4, and so on, plus the last endpoint. If the path is read backwards, the ordering reverses both supply roles and the adjacent positions, giving exactly the same rule from the new start. For the markers these are precisely the conditions for the maps on the verified side to pass when interpreted by identities. The other side need not type the same maps. No move made before a fresh name is introduced needs its predicate.
* In the forward play supply the [test value x](global-column-cuts.md#an-equality-test-at-an-arbitrary-domain) at agreeing rows. It passes, so the establishing party can meet every test. In backward play give the opposite party the mismatching rows. It need not accept x as a passing input. If the establishing party could win, no supply could fail against this strategy. The final argument is locally typed on that opposite party and must pass, although its raw value is precisely x by conversion or by the residual proof. This is impossible. The roles concern two possible plays, with the same raw values and the same external codes throughout.
* All raw argument values are fixed before playing. The only variable data of a test are predicates on its written free names. An instantiation may use other names privately, but its associated unpinned public predicate is quantified over a fixed menu. Thus an unrestricted quantifier on a choice can join only factors of its own component. Eliminate from the inside by disjunctive normal form for ∃ and conjunctive normal form for ∀. This is a finite operation on formulas, with no restriction on the sizes of the predicates. At a marked binding there is no test, including on syntactic lookup.
* Give each position in the chosen component a unit change with alternating sign by its index along the list, with zero changes elsewhere. Using the lower heights for the forward pins and the upper heights for the backward pins gives the two pairings. The starting heights agree, the final ones are the two signed totals. Increasing relabeling preserves these agreements. All changed pins increase by one before relabeling. The [finite-color overlap argument](global-column-cuts.md#why-the-weights-must-agree) yields the same bits at their factors in both games. Every other factor is unchanged. Hence differing signed totals are impossible. This also handles components with both signs and any number of zero changes.

This establishes the two uses of the boundary argument at the ordinary proof level. The independent proof uses infinite Ramsey for this last implication. Consecutive equal-colored windows suffice. No assertion that each individual transfer has nonzero weight in its component is used.

## A test with two different views of one type instance

Use I=∀B.B→B and its inhabitant i=ΛB.λx:B.x. Define

    K(A) = ∀Y.Y→A                 M = ∀T.I→I→I→T→T→T
    N(A) = ∀T.K(A)→T→A           U = ∀X.K(X)→X
    V = ∀A.M→M→K(A)→N(A)→A

    box_T(z) = ΛB.λf:T→B.f z
    δ[T] l j k t _ = ((l[I] j)[Z(T)] (box_T(k[T] t)))[T] id_T
    n_X[R] w z = w[R] z
    D h [X] x = h[X] δ δ x n_X
    run_A(m,v,w) = m[K(A)] i i i v w
    E p [A] m₁ m₂ a g =
      run_A(m₁, ΛR.λr:R.p[A] (ΛY.λy:Y.g[Y] (run_A(m₂,a,run_A(m₁,a,a))) y), a)
        [A] (b[A])

Here b:∀B.B supplies the ignored input. Each δ returns t. The composite is p by βη. The occurrence of m₁ in the spare argument survives in syntax at the cut before being erased. A deliberately shared control uses m₁ instead of m₂ in the live second call. Both pass the open equation, but early masking loses the answer on that control.

The two T instantiations have equal actual types K(X), retaining the fresh X of the exterior pass. On the decoder the pending application at Z(T) must use Z of **its own** received T. The two local views are distinct, even though both erase to Z(K(X)). On the encoder a pending application is at K of the reception of X. This is a test of the local names **inside** private compound operands in both directions.

On 27d94ca plus this check, run `python3 -Bu experiments/global-projection/local_views.py` (Python 3.13.13, SHA-256 `fa3eee2e515646b04e2bb04187013aba9b62ca59d3c19f7df1de615b2f7744c6`). Fixed inputs, 20,000 cached contractions and 50,000 head-machine steps per traversal as limits. An early run imported the box function from the wrong file. The corrected run passed six open comparisons with 1,625 cached contractions. The probe reuses the syntax, type inference, traversal bookkeeping and replacement utilities of the prior controls. It calculates local types at the match independently by inferring each lexical expression and substituting the stored local views.

| case | private matches | public matches | nonempty public spines | private matches with waiting tail | of those using received names | lost residuals |
|---|---:|---:|---:|---:|---:|---:|
| separated | 18 | 36 | 12 | 6 | 4 | 0 |
| shared | 18 | 36 | 12 | 6 | 4 | 1 |
| separated with markers | 273 | 39 | 12 | 6 | 4 | 0 |
| shared with markers | 273 | 39 | 12 | 6 | 4 | 1 |

The marker tests type the programs separately with disjoint map contexts, then check the merged traversal. The existing adapter puts five internal entries at each quantifier for this three-transfer path. The fifth is spare. Replacement uses a fresh variable per unfolded marked occurrence. In both separated cases one residual actually changes syntactically. The earlier reader controls exercise 40 private and 34 public matches at Joint and 46 private and 40 public at Binary. Each has six waiting tails and the same five losses under intentionally unsound masking with sharing. The [separated controls](global-column-cuts.md#explicit-copies-and-typed-marker-tests) pass. These computations do not evaluate quantified predicate games.

## Exact source boundary

A separate source review checked [Mendler's 1987 thesis, §3.1.1, printed pp. 26–28](https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf#page=40) and [Spławski and Urzyczyn, 1999, pp. 1–5 and 11](https://raw.githubusercontent.com/mietek/et-lang/e43a5a8f8e4a242319d9dc3f3a62d19bbcb863cb/doc/pdf/splawski-1999.pdf#page=3) against the [source records](../sources/README.md). Both files matched the recorded hashes. The 1987 proceedings text was available only as an abstract in this review. The thesis gives positivity by parity on p. 26, both β and η rules and unrestricted computation on p. 27, and the two-map recursor on p. 28. The 1999 paper gives the rule in §2.5. Its β-only result for the retract system is a separate claim. [TLCA 17](https://tlca.di.unito.it/opltlca/problem17.pdf) refers to 1987 recursion and does not specify an arbitrary notion of translation.

The minimum preservation requirement can be stated using two open terms. Put μ=μX.F(X), E(p)=in p, and D(y)=R[F(μ)] g_F y with the displayed identity-lifting step for Z or H. Then D[E(p)/y] converts to p by the full law at a variable and βη. If μ translates to S, it suffices that F(μ) translates to F(S), that the variable judgements and typing are preserved and that this substitution and this equation are preserved up to βη. Abstraction in the target gives the split. The usual fragment-preserving interpretation supplies this. In fact preservation under abstraction would already give the equation in the closed form λp.D(E p) = λp.p. Testing only closed payloads would not give that equation. Both Z and H have two domains above the parameter. This meets the source definition. Requiring no domain at all would pose a different, stricter problem.

For a body with a base constructor, take G(X)=∀A.A→(X→A)→A as in [C025](../research/claims/C025.md). At the same S put n=c(ΛA.λa k.a). The full law gives G(S) ≤ S by the step taking X,j,r,q to ΛA.λa k.q[A] a (λx.k(j x)). Insert z:Z(S) as ΛA.λa k.z[A] k and send h:G(S) to ΛA.λk.h[A] (k n) k. The composite is z on an arbitrary open input. This gives Z(S) ≤ G(S) with no auxiliary parameter beyond c itself. Two of the open comparisons above check this split and step for free S. Thus the same obstruction applies even when the source fixed point is inhabited. For the strict reader P(S)=∀B.B→S the word stays unchanged and the full question at P alone is open.

## Review and limit

Separate local readers checked the two bridges, including fresh η arguments, pending private operations, the distinction between a shared binding and a local alias and the use of actual types at replacement. The transition reviewer also inspected the added alias rule and the concrete probe. The source referee checked the two papers above and supplied the inhabited example. The [independent reconstruction on 09f9401](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7739836402) addresses the entire proposed obstruction. Its raw placeholder calculation is complementary to the typed alternatives tested here. The full proof remains ordinary mathematics. I found no outstanding counterexample or missing implication in this scope.

Both recorded Lean blocks match the successful inputs. `python3 scripts/check.py --experiments` passed 35 tests and E001–E004. The full formal gate and a fresh-clone run were not performed here. No kernel verification is claimed for the whole game, the extraction of typed runs from arbitrary terms, or the full obstruction.

**Next verification question.** Can one extract, from the same separated traversal of the actual marked programs, both a chronological run and a typed residual visit with the shared addresses used in the proof? A formalization should derive the local typing hypotheses on expressions from the syntax and relate their supplied values to the projections of the annotated residual. The two focused checks establish the implications once that extraction has been made.
