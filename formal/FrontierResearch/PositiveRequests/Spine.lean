import FrontierResearch.PositiveRequests.Choice
import FrontierResearch.Joins.Transfer

/-! One large failure uses only finitely many tags on the result
spine. All other choices are handled by the off-spine judgments. -/
namespace F17.PositiveRequests
open Pure.Model Diagonal
open Tags (ap count extendAt)
open Joins (options small)

def check (m : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => Joins.check m true a ∧ check m b
  | .all b => check m b

theorem support {W : Policy} {l : List Ty} {t σ y} (d : l.Nodup)
    (g : check l.length t) (p : ¬ holds W t σ y) :
    ∃ u : List Ty, u.length ≤ count t ∧ ∀ i, i ∉ u → (∀ q, W i q ↔ options l q) →
      ¬ holds (small W i l) t σ y := by
  induction t generalizing σ y with
  | var => exact ⟨[],Nat.le_refl _,fun _ _ _ h => p h⟩
  | arr a b _ ih =>
    have k : ∃ x, Closed x ∧ holds W a σ x ∧ ¬ holds W b σ (ap y x) := by
      apply Classical.byContradiction
      intro bad
      exact p (fun x v z => Classical.byContradiction (fun t => bad ⟨x,v,z,t⟩))
    obtain ⟨x,v,z,t⟩ := k
    obtain ⟨u,r,f⟩ := ih g.2 t
    exact ⟨u,r,fun i m h s => f i m h (s x v ((Joins.move h d _ _ _).1 g.1 z))⟩
  | all b ih =>
    have k : ∃ j : Ty, j.ok 0 ∧ ∃ q, W j q ∧
        ¬ holds W b (extendAt 0 q σ) (ap y (code j)) := by
      apply Classical.byContradiction
      intro bad
      exact p (fun j o q h => Classical.byContradiction (fun t => bad ⟨j,o,q,h,t⟩))
    obtain ⟨j,o,q,h,t⟩ := k
    obtain ⟨u,r,f⟩ := ih g t
    refine ⟨j::u,Nat.succ_le_succ r,fun i m w s =>
      f i (fun a => m (List.mem_cons_of_mem _ a)) w (s j o q ⟨h,?_⟩)⟩
    exact fun e => False.elim (m (List.mem_cons.mpr (Or.inl e.symm)))

theorem transfer {W : Policy} {l is : List Ty} {t σ y} (d : l.Nodup)
    (g : check l.length t) (v : is.Nodup) (many : count t < is.length)
    (h : ∀ i ∈ is, ∀ q, W i q ↔ options l q)
    (s : ∀ i ∈ is, holds (small W i l) t σ y) : holds W t σ y := by
  apply Classical.byContradiction
  intro p
  obtain ⟨u,r,f⟩ := support d g p
  have sub : is ⊆ u := fun {i} m =>
    Classical.byContradiction (fun z => f i z (h i m) (s i m))
  exact Nat.not_lt_of_ge (Nat.le_trans (v.length_le_of_subset sub) r) many

end F17.PositiveRequests
