import FrontierResearch.Rectangles.All

namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (ap codes apBot cb bot)

variable {m : Nat} {l : List Can}

theorem extraReady {c d} (r : ready c) (e : Extra m c d) : ready d := by
  induction e with
  | stop => exact r
  | more x y _ ih =>
    have s := (fixed (A := Unit) r.1).addPair.specialize ((),x) ((),y)
    exact ih ⟨s,Or.inl r.2⟩

theorem entry (ok : TableOK l) {i c} (a : allow m l i c) : ready c :=
  a.2.elim (ok.all _) (extraReady readyLeast)

theorem high (ok : TableOK l) (t : Ty) {ρ : Assignment} (s : ∀ j, ready (ρ j)) :
    holds (allow m l) t ρ (diag hi) := by
  induction t generalizing ρ with
  | var i => exact (s i).2
  | arr a b _ ih =>
    intro x g _
    rw [show act (diag hi) x = diag hi from funext fun j => hiAp (g j)]
    exact ih s
  | all b ih =>
    intro i c w
    rw [show act (diag hi) (diag (codes.get i)) = diag hi from funext fun _ => hiAp (codes.valid i)]
    apply ih
    intro j; cases j with
    | zero => exact entry ok w
    | succ j => exact s j

theorem complete (ok : TableOK l) (t : Ty) {ρ : Assignment} (s : ∀ j, ready (ρ j)) :
    ready (interp (allow m l) t ρ) :=
  ⟨smallType _ ok t (fun j => (s j).1), high ok t s⟩

end F17.Rectangles
