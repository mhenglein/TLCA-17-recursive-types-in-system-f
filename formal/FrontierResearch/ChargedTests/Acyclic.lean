import FrontierResearch.ChargedTests.Literals

/-! A concrete head web without term-result cycles. No padded
list of the proposed clauses can transport a rigid input here. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open FiniteSpecialisation.Relative (T)
open ExactResources (Grade)


open ExactResources (existsSlot counted integers naturals)
open MarkedObservations (Heads)

def numbered {A : Type} (s : Slot A Nat) : Slot A (Nat × Int × Nat) where
  code l p := (p.1,p.2.1 - 1,s.code l p.2.2)
  arg p := s.arg p.2.2
  result p := (p.1,p.2.1 + 1,s.result p.2.2)
  left l p := s.left l p.2.2
  right _ _ := Prod.ext rfl (Prod.ext (Int.sub_add_cancel _ _) (s.right _ _))
  eta _ := Prod.ext rfl (Prod.ext (Int.add_sub_cancel _ _) (s.eta _))

noncomputable def model : Heads where
  w := ⟨Nat × Int × Nat,Nat,
    numbered (Classical.choice (existsSlot (counted naturals (counted integers naturals)))),
    numbered (Classical.choice (existsSlot naturals))⟩
  name := Prod.fst
  stamp := 0
  onto i := ⟨(i,0,0),rfl⟩
  arr _ := rfl
  gen _ := rfl

def acyclic (w : Web) := ∀ p, w.tm.result (w.tm.result (w.tm.result p)) ≠ p
theorem distinct : acyclic model.w := by
  intro p h
  have e := congrArg (fun x : Nat × Int × Nat => x.2.1) h
  change p.2.1 + 1 + 1 + 1 = p.2.1 at e
  omega

theorem unequal (a : acyclic w) {p q} (u : validClause w p q) : q ≠ p := by
  rintro rfl
  obtain ⟨x,y,e,_⟩ := u
  apply a q
  exact (congrArg (fun t => w.tm.result (w.tm.result (w.tm.result t))) e).trans
    (by simp only [clause,w.tm.right])

theorem noEmptyPad (w : Web) (p) : ¬ rigid w V (wrapped w p 0) := by
  intro h
  have f := (h 0).mpr rfl
  unfold test V wrapped at f
  have a := (unrestricted _ _ _ _ _ (by rw [w.ty.left])).mp f (noneV w.D Int)
  rw [w.ty.right,addZero] at a
  have d : interp (market (freeRates w)) U (front (noneV w.D Int) (empty _ _)) (pad w p 0) 0 := by
    simp only [U,interp,pad,w.tm.left,w.tm.right,zeroSupply,addZero,oneSupply]
    intro _ _ _ _ i k
    exact False.elim k
  apply a 0
  rw [w.tm.left,oneSupply]
  exact d

theorem impossible (a : acyclic w) {p} (l : List w.D) (o : ∀ q ∈ l, validClause w p q) :
    ¬ rigid w V (wrapped w p (bag l)) := by
  cases l with
  | nil => exact noEmptyPad _ _
  | cons q l =>
    have u := unequal a (o q List.mem_cons_self)
    exact obstructed (fee w p) (by simp [fee])
      (Int.ne_of_gt ((away w p (q::l)).2 q List.mem_cons_self u))
      (sumClean _ (fun _ i => cleanClause _ (by simp [fee]) (o _ i)))

end F17.ChargedTests
