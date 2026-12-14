import FrontierResearch.RigidAnswer.Support

/-! Resolve type applications both before and after the constructor
has been tested. Only the recursor needs the hole condition. -/
namespace F17.RigidAnswer.Spikes
open Pure.Model Diagonal Polarity
open Tags (Can ap bot cb cp closedAp extendAt)
open Probes (spike)
open ProperSubtree (below)
open Returning (endsAt)

def pinned (b : Ty) (W : Policy) :=
  ∀ i q, W i q → ignores b i → ∀ x, q.holds x

def big (b n : Ty) (w : D) : Policy := fun i q =>
  (ignores b i → ∀ x, q.holds x) ∧
  (i = n → q.holds w ∨ ∃ j, available b n j ∧ q.holds (spike j))

theorem pins (b n w) : pinned b (big b n w) := fun _ _ y => y.1
theorem top (b n w i) : big b n w i topCan := ⟨fun _ _ => trivial,fun _ => .inl trivial⟩

variable {b n i : Ty} {w : D} {W : Policy} {τ : Assign}

theorem actual (p : Atom b) (l : legal τ) (u : pinned b W) (a d σ x)
    (s : sizeOf a < sizeOf b) (h : ∀ j, W (τ j) (σ (j+d)))
    (k : ignores b (fill τ a d)) : holds W a σ x := by
  induction a generalizing d σ x with
  | var j =>
    rw [fill] at k
    split at k
    · exact False.elim k
    next e =>
      have y := u _ _ (h (j-d)) k x
      rwa [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at y
  | arr a c _ r =>
    rw [Ty.arr.sizeOf_spec] at s
    exact fun _ _ _ => r d σ _ (by omega) h k
  | all a ih =>
    have y := Polarity.apart (d := d) p l s
    rw [Ty.all.sizeOf_spec] at s
    exact fun _ _ q _ => ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j) (k.resolve_left y)

def holes (b t : Ty) := ∀ u ∈ ProperSubtree.below t, u.ok 0 → ignores b u

theorem compare (p : Atom b) (l : legal τ) (u : pinned b W) (a d σ x)
    (s : sizeOf a < sizeOf b) (h : ∀ j, W (τ j) (σ (j+d)))
    (k : (∃ j, a = Ty.var j) → (fill τ a d).ok 0 → ignores b (fill τ a d))
    (m : holes b (fill τ a d)) :
    Polarity.read b W (fill τ a d) σ x ↔ holds W a σ x := by
  induction a generalizing d σ x with
  | var j =>
    rw [fill]
    split
    · rfl
    next e =>
      have y := k ⟨j,rfl⟩ (by rw [fill,if_neg e]; exact l _)
      rw [fill,if_neg e] at y
      have v := u _ _ (h (j-d)) y x
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at v
      exact iff_of_true (ignored y _ _ _) v
  | arr a c v z =>
    rw [Ty.arr.sizeOf_spec] at s
    rw [fill,Polarity.read,holds]
    refine forall_congr' fun y => forall_congr' fun cy =>
      imp_congr (v d σ y (by omega) h ?_ ?_) (z d σ _ (by omega) h ?_ ?_)
    · exact fun _ => m _ (by simp [fill,ProperSubtree.below])
    · exact fun t y => m t (by simp [fill,ProperSubtree.below,y])
    · exact fun _ => m _ (by simp [fill,ProperSubtree.below])
    · exact fun t y => m t (by simp [fill,ProperSubtree.below,y])
  | all a ih =>
    have y := Polarity.apart (d := d) p l s
    rw [Ty.all.sizeOf_spec] at s
    rw [fill,Polarity.read,holds,if_neg y]
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun q =>
      forall_congr' fun _ => ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j) ?_ ?_
    · exact fun _ => m _ (by simp [fill,ProperSubtree.below])
    · exact fun t z => m t (by simp [fill,ProperSubtree.below,z])

theorem keepEnd (τ : Assign) (a d) {j} (e : j < d) (k : endsAt j a) :
    endsAt j (fill τ a d) := by
  induction a generalizing d j with
  | var i =>
    simp [endsAt] at k
    subst i; rw [fill,if_pos e]; exact BEq.rfl
  | arr _ _ _ ih => exact ih d e k
  | all _ ih => exact ih (d+1) (Nat.succ_lt_succ e) k

theorem admits {a t σ} (k : endsAt 0 t) (v : pattern (.all t) a)
    (f : ∀ q, W i q → q = topCan) : holds W a σ (spike i) := by
  obtain ⟨z,ρ,l,y⟩ := v
  cases a with
  | var j => exact False.elim (z ⟨j,rfl⟩)
  | arr => contradiction
  | all a =>
    have e : endsAt 0 a := Probes.filledEnd l _ 1 (Nat.zero_lt_succ _) (by rwa [Ty.all.inj y])
    intro j _ q v
    by_cases h : j = i
    · subst j
      exact Probes.auto e (σ := extendAt 0 q σ) (f _ v) _ _
    rw [Probes.offTag h]
    exact basic _ _ _

end F17.RigidAnswer.Spikes
