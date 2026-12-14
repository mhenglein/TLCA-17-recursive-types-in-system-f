import FrontierResearch.ChargedTests.Pad

/-! In every Boolean clause all the Y outputs are p. None
of them pays a tariff levied only at tokens other than p. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open FiniteSpecialisation.Relative (T)
open ExactResources (Grade)


def literal (w : Web) (p : w.D) (k : Bag w.L) (x : Bag w.D) (l : List (Bag w.D)) :=
  w.ty.code k (w.tm.code x (w.tm.code (bag (l.map (fun d => w.tm.code d p))) p))

def negative (w : Web) (p b : w.D) := ∃ k x l, b = literal w p k x l

def clause (w : Web) (p : w.D) (a b : List w.D) :=
  w.tm.code (bag a) (w.tm.code (bag (b.map (fun x => w.tm.code (single x) p))) (w.tm.code 0 p))

def validClause (w : Web) (p q : w.D) :=
  ∃ a b, q = clause w p a b ∧ (∀ x ∈ a, negative w p x) ∧ (∀ x ∈ b, negative w p x)

noncomputable def labelCost (w : Web) (v : w.D → Int) :=
  bill (freeRates w) B (standard w B) (front v (zeros w))

theorem cleanLiteral {p b} (v : w.D → Int) (h : v p = 0) (u : negative w p b) :
    labelCost w v b = 0 := by
  obtain ⟨k,x,l,rfl⟩ := u
  have z : weight (fun q => v (w.tm.result q) - weight (fun _ => 0) (w.tm.arg q))
      (bag (l.map (fun d => w.tm.code d p))) = 0 := by
    apply sumClean
    intro q t
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp t
    simp only [w.tm.right,h,labelZero,Int.sub_zero]
  simp only [labelCost,B,literal,bill,standard,w.ty.left,w.ty.right,w.tm.left,w.tm.right,
    freeRates,show front (fun _ : w.D => (0 : Int)) (front v (zeros w)) 1 = v from rfl,
    show front (fun _ : w.D => (0 : Int)) (front v (zeros w)) 0 = (fun _ => 0) from rfl,
    labelZero,Int.sub_zero,h,ite_self]
  simp only [labelZero,Int.sub_zero] at z
  rw [z];rfl

theorem cleanClause {p q} (v : w.D → Int) (h : v p = 0) (u : validClause w p q) :
    costU w v q = 0 := by
  obtain ⟨a,b,rfl,f,g⟩ := u
  have z : weight (fun q => v (w.tm.result q) - weight (labelCost w v) (w.tm.arg q))
      (bag (b.map (fun x => w.tm.code (single x) p))) = 0 := by
    apply sumClean
    intro q t
    obtain ⟨d,k,rfl⟩ := List.mem_map.mp t
    rw [w.tm.right,w.tm.left,weightOne,h,cleanLiteral v h (g _ k)]
    rfl
  have j : weight (labelCost w v) (bag a) = 0 := sumClean a (fun x k => cleanLiteral v h (f x k))
  simp only [costU,U,clause,bill,standard,w.tm.left,w.tm.right,weightZero,
    show front v (zeros w) 0 = v from rfl,h]
  unfold labelCost at z j
  rw [z,j]
  rfl

end F17.ChargedTests
