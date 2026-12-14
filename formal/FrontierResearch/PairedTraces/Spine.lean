import FrontierResearch.PairedTraces.Read

/-! A failed relation propagates down the result spine. All
requests in every term slot there must compare pairwise. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)

open TraceRelabeling (tm ty tmSlot tySlot size bottom require)

variable (k : Nat)

noncomputable def oneLabel : Reading forest forest :=
  view (fun i j => i = k ∧ j = k) (fun _ _ => False)

def validAt (k : Nat) (q : Node) := ¬ (oneLabel k).term q q

theorem rejectsLeaf (y : Nat) (q : Node) :
    ¬ (oneLabel k).term (leaf y) q := by
  intro t
  exact (leafLeft _ _ _ _).mp t

theorem mismatch {i j : Nat} (d : i ≠ k ∨ j ≠ k) (p q : Node) :
    (oneLabel k).term (require forest (single i) p) (require forest (single j) q) := by
  rw [require,require,(oneLabel k).poly,onSingles]
  rintro ⟨rfl,rfl⟩
  exact False.elim (d.elim (fun h => h rfl) (fun h => h rfl))

theorem guarded {u : Nat} (n : u ≠ k) {z : Node} (y : Nat) :
    validAt k (require forest (single k) (ask forest (require forest (single u) z) (leaf y))) := by
  unfold validAt
  rw [require,(oneLabel k).poly,onSingles,ask,(oneLabel k).arrow,onSingles]
  intro h
  exact rejectsLeaf k y _ (h ⟨rfl,rfl⟩ (mismatch k (Or.inl n) _ _))

theorem node {u : Nat} (n : u ≠ k) (x p : Node) (y) :
    validAt k (nextNode forest (single k) (single u) x (leaf y) p) :=
  guarded k n y

inductive Down : Node → Node → Prop where
  | start {q} : Down q q
  | term {q z} (a : Down q z) : Down q (tmSlot.result z)
  | type {q z} (a : Down q z) : Down q (tySlot.result z)

theorem clique {q : Node} (h : validAt k q) :
    cross (oneLabel k).term (tmSlot.arg q) (tmSlot.arg q) ∧ validAt k (tmSlot.result q) := by
  have u := (oneLabel k).arrow (tmSlot.arg q) (tmSlot.arg q) (tmSlot.result q) (tmSlot.result q)
  change (oneLabel k).term (tmSlot.code (tmSlot.arg q) (tmSlot.result q))
    (tmSlot.code (tmSlot.arg q) (tmSlot.result q)) ↔ _ at u
  rw [tmSlot.eta] at u
  exact ⟨Classical.byContradiction (fun n => h (u.mpr (fun v => False.elim (n v)))),
    fun v => h (u.mpr (fun _ => v))⟩

theorem chosen {q : Node} (h : validAt k q) :
    (∀ i, member i (tySlot.arg q) → i = k) ∧ validAt k (tySlot.result q) := by
  have u := (oneLabel k).poly (tySlot.arg q) (tySlot.arg q) (tySlot.result q) (tySlot.result q)
  change (oneLabel k).term (tySlot.code (tySlot.arg q) (tySlot.result q))
    (tySlot.code (tySlot.arg q) (tySlot.result q)) ↔ _ at u
  rw [tySlot.eta] at u
  have v : cross (oneLabel k).label (tySlot.arg q) (tySlot.arg q) :=
    Classical.byContradiction (fun n => h (u.mpr (fun a => False.elim (n a))))
  exact ⟨fun i e => (v i e i e).1,fun z => h (u.mpr (fun _ => z))⟩

theorem descend {q z} (h : validAt k q) (v : Down q z) : validAt k z := by
  induction v with
  | start => exact h
  | term _ a => exact (clique k a).2
  | type _ a => exact (chosen k a).2

end F17.PairedTraces
