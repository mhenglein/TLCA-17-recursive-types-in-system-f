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

theorem diff (m l) (t : Ty) : ¬ holds (allow m l) t Instances.start (two hi bot) := by
  induction t with
  | var => exact fun h => h.elim (fun z => different z.1) (fun z => different z.2.symm)
  | arr _ _ _ ih =>
    intro h
    have e : act (two hi bot) (diag bot) = two hi bot := by
      funext j; cases j <;> first | exact hiAp cb | exact apBot _
    exact ih (e ▸ h _ (fun _ => cb) (basic _ _ _))
  | all _ ih =>
    intro h
    have a := h 0 least ⟨by unfold three; decide,.inr (.stop _ _)⟩
    have e : act (two hi bot) (diag (codes.get 0)) = two hi bot := by
      funext j; cases j <;> first | exact hiAp (codes.valid 0) | exact apBot _
    have id : extendAt 0 least Instances.start = Instances.start := by funext i; cases i <;> rfl
    rw [e,id] at a
    exact ih a

end F17.Rectangles
