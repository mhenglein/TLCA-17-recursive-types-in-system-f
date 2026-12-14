import FrontierResearch.StagedRequests.Change

namespace F17.StagedRequests
open Growth
open Diagonal (code)
open Tags (count)

def easy : Ty → Prop
  | .var _ => True
  | .arr a b => check upper true a ∧ easy b
  | .all b => easy b

theorem support {W : Policy} {t σ m y} (g : easy t) (p : ¬ holds W t σ m y) :
    ∃ u : List Ty, u.length ≤ count t ∧ ∀ i, i ∉ u → (∀ q, W i q ↔ options q) →
      ¬ holds (small W i) t σ m y := by
  induction t generalizing m σ y with
  | var => exact ⟨[],Nat.le_refl _,fun _ _ _ h => p h⟩
  | arr a b _ ih =>
    have k : ∃ r, m ≤ r ∧ ∃ x, good x ∧ holds W a σ r x ∧ ¬ holds W b σ r (act y x) := by
      apply Classical.byContradiction
      intro bad
      exact p fun r e x v z => Classical.byContradiction fun t => bad ⟨r,e,x,v,z,t⟩
    obtain ⟨r,e,x,v,z,t⟩ := k
    obtain ⟨u,l,f⟩ := ih g.2 t
    exact ⟨u,l,fun i j h s => f i j h (s r e x v ((move (remove h) _ _ _ _).1 g.1 z))⟩
  | all b ih =>
    have k : ∃ r, m ≤ r ∧ ∃ j : Ty, j.ok 0 ∧ ∃ q, W j q ∧
        ¬ holds W b (extendAt 0 q σ) r (act y (diag (code j))) := by
      apply Classical.byContradiction
      intro bad
      exact p fun r e j o q h => Classical.byContradiction fun t => bad ⟨r,e,j,o,q,h,t⟩
    obtain ⟨r,e,j,o,q,h,t⟩ := k
    obtain ⟨u,l,f⟩ := ih g t
    refine ⟨j::u,Nat.succ_le_succ l,fun i a w s =>
      f i (fun z => a (List.mem_cons_of_mem _ z)) w (s r e j o q ⟨h,?_⟩)⟩
    exact fun v => False.elim (a (List.mem_cons.mpr (Or.inl v.symm)))

theorem combine {W : Policy} {is : List Ty} {t σ m y} (g : easy t)
    (v : is.Nodup) (many : count t < is.length)
    (h : ∀ i ∈ is, ∀ q, W i q ↔ options q)
    (s : ∀ i ∈ is, holds (small W i) t σ m y) : holds W t σ m y := by
  apply Classical.byContradiction
  intro p
  obtain ⟨u,r,f⟩ := support g p
  have sub : is ⊆ u := fun {i} j =>
    Classical.byContradiction (fun z => f i z (h i j) (s i j))
  exact Nat.not_lt_of_ge (Nat.le_trans (v.length_le_of_subset sub) r) many

end F17.StagedRequests
