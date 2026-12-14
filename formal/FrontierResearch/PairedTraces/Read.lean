import FrontierResearch.PairedTraces.Raw

/-! Read two trees in parallel. When the left index stops,
all remaining right demands at that slot become immaterial.
Only the left index is needed for well-foundedness. -/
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


variable (L : Rel Nat Nat)

noncomputable def labels (b : Prop) (i j : Nat) : Prop :=
  if _h : ty.s.result i < i then
    cross L (ty.s.arg i) (ty.s.arg j) → labels b (ty.s.result i) (ty.s.result j)
  else b
termination_by i

theorem labelRule (b : Prop) (i j) : labels L b i j ↔
    (cross L (ty.s.arg i) (ty.s.arg j) → labels L b (ty.s.result i) (ty.s.result j)) := by
  by_cases h : ty.s.result i < i
  · rw [labels,dif_pos h]
  obtain ⟨a,c⟩ := (ty.smaller i).resolve_left (fun u => h u.1)
  rw [a,c,labels,dif_neg h,labels,dif_neg h]
  exact ⟨fun s _ => s,fun s => s (nilLeft _ _)⟩

theorem rollLabels (b : Prop) (k l i j) :
    labels L b (ty.s.code k i) (ty.s.code l j) ↔ (cross L k l → labels L b i j) := by
  rw [labelRule,ty.s.left,ty.s.left,ty.s.right,ty.s.right]

variable (M : Rel Nat Nat)
noncomputable def read (n h i : Nat) (q : Node) : Prop :=
  if _o : tm.s.result n < n then
    cross (fun p s => if _k : size p < n then read (size p) p.1 p.2.1 s else False)
      (tm.s.arg n) (tmSlot.arg q) → read (tm.s.result n) h i (tmSlot.result q)
  else labels L (M h q.1) i q.2.1
termination_by n

noncomputable def test (p q : Node) : Prop := read L M p.2.2 p.1 p.2.1 q

theorem sameCross (k : Bag A) {r s : Rel A B} (h : ∀ x, member x k → ∀ y, r x y ↔ s x y)
    (l : Bag B) : cross r k l ↔ cross s k l := by
  constructor
  · exact fun a x e y o => (h x e y).mp (a x e y o)
  exact fun a x e y o => (h x e y).mpr (a x e y o)

theorem readRule (n h i q) : read L M n h i q ↔
    (cross (test L M) (tm.s.arg n) (tmSlot.arg q) →
      read L M (tm.s.result n) h i (tmSlot.result q)) := by
  by_cases a : tm.s.result n < n
  · have b : ∀ p, member p (tm.s.arg n) → size p < n :=
      ((tm.smaller n).resolve_right (fun g => by omega)).2
    rw [read,dif_pos a]
    refine imp_congr ?_ Iff.rfl
    apply sameCross
    intro p k y
    rw [dif_pos (b _ k)]
    rfl
  obtain ⟨k,e⟩ := (tm.smaller n).resolve_left (fun u => a u.1)
  rw [k,e,read,dif_neg a,read,dif_neg a]
  exact ⟨fun x _ => x,fun x => x (nilLeft _ _)⟩


theorem termRule (k l p q) :
    test L M (tmSlot.code k p) (tmSlot.code l q) ↔ (cross (test L M) k l → test L M p q) := by
  change read L M (tm.s.code k p.2.2) p.1 p.2.1 (tmSlot.code l q) ↔ _
  rw [readRule,tm.s.left,tm.s.right,tmSlot.left,tmSlot.right];rfl

theorem typeRule (k l n h i q) :
    read L M n h (ty.s.code k i) (tySlot.code l q) ↔ (cross L k l → read L M n h i q) := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases a : tm.s.result n < n
    · rw [readRule,readRule L M n h i q]
      have e : tmSlot.arg (tySlot.code l q) = tmSlot.arg q := rfl
      have r : tmSlot.result (tySlot.code l q) = tySlot.code l (tmSlot.result q) := rfl
      rw [e,r,ih _ a]
      exact ⟨fun f x y => f y x,fun f x y => f y x⟩
    rw [read,dif_neg a,read,dif_neg a]
    exact rollLabels L _ _ _ _ _

noncomputable def view : Reading forest forest where
  term := test L M
  label := L
  arrow := termRule L M
  poly k l p q := typeRule L M k l p.2.2 p.1 p.2.1 q

theorem leafLeft (x) (q : Node) : (view L M).term (leaf x) q ↔ M x q.1 := by
  change read L M 0 x 0 q ↔ _
  rw [read,dif_neg (Nat.not_lt_zero _),labels,dif_neg (Nat.not_lt_zero _)]

end F17.PairedTraces
