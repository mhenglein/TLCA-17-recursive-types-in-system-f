import FrontierResearch.RigidAnswer.Rule
import FrontierResearch.Probes.Values

/-! A failure on the result path persists when one unused label
is limited to total. The choice of label follows the failure. -/
namespace F17.RigidAnswer.Spikes
open Pure.Model Diagonal Polarity
open Tags (Can ap bot cb cp closedAp extendAt)
open Probes (spike width)

def narrow (W : Policy) (i : Ty) : Policy := fun t q => W t q ∧ (t = i → q = topCan)

def limited (b : Ty) : Ty → Prop
  | .var _ => True
  | .arr a c => shape b true a ∧ limited b c
  | .all a => limited b a

theorem support {b W t σ x} (top : ∀ i, W i topCan) (s : limited b t)
    (h : ¬ read b W t σ x) :
    ∃ u : List Ty, ∀ i, i ∉ u → ¬ read b (narrow W i) t σ x := by
  induction t generalizing σ x with
  | var => exact ⟨[],fun _ _ => h⟩
  | arr a c _ ih =>
    have z : ∃ y, Closed y ∧ read b W a σ y ∧ ¬ read b W c σ (ap x y) :=
      Classical.byContradiction fun no => h (fun y cy v =>
        Classical.byContradiction fun k => no ⟨y,cy,v,k⟩)
    obtain ⟨y,cy,v,k⟩ := z
    obtain ⟨u,f⟩ := ih s.2 k
    refine ⟨u,fun i d g => f i d (g y cy ?_)⟩
    exact (change (V := narrow W i) (W := W) (fun _ _ r => r.1)
      (fun j => ⟨top j,fun _ => rfl⟩) b a σ y).1 s.1 v
  | all a ih =>
    rw [Polarity.read] at h
    split at h
    · exact False.elim (h trivial)
    next e =>
      have z : ∃ j, Ty.ok 0 j ∧ ∃ q, W j q ∧ ¬ read b W a (extendAt 0 q σ) (ap x (code j)) :=
        Classical.byContradiction fun no => h (fun j o q v =>
          Classical.byContradiction fun k => no ⟨j,o,q,v,k⟩)
      obtain ⟨j,o,q,v,k⟩ := z
      obtain ⟨u,f⟩ := ih s k
      refine ⟨j :: u,fun i d g => f i (fun m => d (List.mem_cons_of_mem j m)) ?_⟩
      rw [Polarity.read,if_neg e] at g
      exact g j o q ⟨v,fun y => False.elim (d (by simp [y]))⟩

def onPath (d : Nat) : Ty → Prop
  | .var _ => True
  | .arr a c => testable true d a ∧ onPath d c
  | .all a => onPath (d+1) a

theorem atLabel {b t d} (p : Atom b) (s : onPath d t)
    (e : Returning.endsAt (d-1) t) (hd : 0 < d) :
    limited b (fill (same b) t d) := by
  induction t generalizing d with
  | var i =>
    have l : i < d := by simp [Returning.endsAt] at e; omega
    rw [fill,if_pos l]; trivial
  | arr a c _ ih => exact ⟨Polarity.literal p s.1,ih s.2 e hd⟩
  | all a ih =>
    have y : Returning.endsAt (d+1-1) a := by
      rw [show d+1-1 = d-1+1 by omega]
      exact e
    exact ih s y (by omega)

def available (b n i : Ty) :=
  i.ok 0 ∧ rigid i ∧ b ≠ i ∧ n ≠ i ∧ ¬ ignores b i

theorem supply (b n : Ty) (c : Tm) (u : List Ty) :
    ∃ i, available b n i ∧ i ∉ u ∧ Probes.limit c < width i := by
  let k := width b + width n + Probes.limit c
  have z : ¬ Probes.supply k u.length ⊆ u := by
    intro e
    have m := (Probes.distinct _ _).length_le_of_subset e
    rw [Probes.size] at m
    omega
  have a : ∃ i ∈ Probes.supply k u.length, i ∉ u :=
    Classical.byContradiction fun h => z (fun {_} v => Classical.byContradiction fun y => h ⟨_,v,y⟩)
  obtain ⟨i,v,w⟩ := a
  obtain ⟨o,r,y⟩ := Probes.fresh v
  unfold k at y
  have p : b ≠ i := by intro e; subst i; omega
  have q : n ≠ i := by intro e; subst i; omega
  refine ⟨i,⟨o,r,p,q,?_⟩,w,by omega⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
  have f (l) : ¬ ignores b (Probes.line l) := by
    induction l with
    | zero => exact fun h => h
    | succ l ih => exact ih
  exact fun h => (h.resolve_left (Ne.symm p) |> f _)

end F17.RigidAnswer.Spikes
