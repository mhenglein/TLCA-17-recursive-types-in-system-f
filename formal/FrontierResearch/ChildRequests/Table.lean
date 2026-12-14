import FrontierResearch.ChildRequests.Transport

/-! Every table entry of a bounded program at the first input has the same output at the redistributed input, even in the absence of a decoder. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

variable {s : Mode} {k n : Nat}

theorem noExtra {x y : A} {l} (h : supply (tagAt x (single y)) l 0) : l = 0 := by
  obtain ⟨u,rfl⟩ := listRep l
  cases u with
  | nil => rfl
  | cons a u =>
    rw [← ExactResources.consB,addSupply] at h
    obtain ⟨i,j,v,_,e⟩ := h
    exact False.elim (ExactResources.singleNe y
      (((oneSupply _ _ _).mp v).2.symm.trans (ExactResources.sumZero e).1))

theorem singleton (W : Web) (e : Tm) (p q y) :
    ExactResources.step W e (tagAt p (single y)) q (single y) ↔ table W e q (single p) := by
  constructor
  · rintro ⟨l,i,j,b,v,r⟩
    rw [ExactResources.zeroCost W b,zeroAdd] at r
    subst j
    obtain ⟨a,k,rfl,⟨rfl,_⟩,z⟩ := ExactResources.distinguish v
    rw [noExtra z,addZero] at b
    rwa [ExactResources.zeroCost W b] at b
  intro u
  exact ⟨_,0,single y,u,(oneSupply _ _ _).mpr ⟨rfl,rfl⟩,zeroAdd _⟩

theorem replace {e : Tm} (c : e.bound 0) (v : limited s n e) (t : Trial W s) (h : n < k) (q) :
    table W e q (single (t.first k)) → table W e q (single (t.second k)) := by
  let a := single (t.first k)
  let x := tagAt (t.first k) a
  let y := tagAt (t.second k) a
  let ξ := empty W.L (Bag W.D)
  let ρ := empty W.D (Bag W.D)
  have p : Pair W t k 0 a (front x ρ) (front y ρ) :=
    ⟨rfl,rfl,by rintro (_|j) w; exact False.elim (w rfl); exact fun _ _ => id⟩
  have b := transport v h ξ p
  have f (z) : val W e ξ (front z ρ) = raw W e :=
    ExactResources.independent W c (by simp)
  simp only [val,f,head] at b
  rw [← singleton W e _ _ (t.first k),← singleton W e (t.second k) _ (t.first k)]
  exact b q a

theorem noSplit {a b e d} (h : Embeds 0 a b e d) (t : Trial W s) (n : Nat) :
    ¬limited s n e := by
  intro g
  obtain ⟨q,u,v⟩ := necessary h t (n+2)
  exact v (replace h.code.bound g t (by omega) q u.1)

end F17.ChildRequests
