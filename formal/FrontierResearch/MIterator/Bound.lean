import FrontierResearch.MIterator.Count

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

/-- A constant response reaches the answer variable unchanged. -/
theorem last {t : Ty} {ρ j x} (endAt : Returning.endsAt j t = true)
    (e : ρ j = bits) (k : ∀ u, good u → act x u = x) :
    holds full t ρ x ↔ bits.holds x := by
  induction t generalizing ρ j with
  | var i =>
    simp [Returning.endsAt] at endAt
    subst i
    rw [holds,e]
  | arr _ _ _ ih =>
    constructor
    · intro h
      have a := h (diag bot) (fun _ => cb) (basic _ _ _)
      rw [k (diag bot) (fun _ => cb)] at a
      exact (ih endAt e).mp a
    · intro h u g _
      rw [k _ g]
      exact (ih endAt e).mpr h
  | all b ih =>
    have atEach (c) := ih (ρ := extendAt 0 c ρ) (j := j+1) endAt e
    constructor
    · intro h
      have a := h 0 bits (zero _ _)
      rw [k (diag (codes.get 0)) (fun _ => codes.valid 0)] at a
      exact (atEach _).mp a
    · intro h i c _
      rw [k (diag (codes.get i)) (fun _ => codes.valid i)]
      exact (atEach _).mpr h

theorem masked {t} (h : Shape true t) (e : Returning.endsAt 0 t = true) :
    Nonempty (Window (.all t)) := by
  have env : Family (fun _ _ : Unit => σ) := fun _ => Rectangles.fixed bitsSmall
  refine maskedWith e (by simpa using transfer h) ((count h env).specialize () ()) ?_ ?_
  · exact (last (ρ := σ) (x := diag hi) e rfl
      (fun _ g => funext fun j => hiAp (g j))).mpr rfl
  · have k (u) (g : good u) : act (two hi bot) u = two hi bot := by
      funext j; cases j <;> first | exact hiAp (g _) | exact apBot _
    intro a
    have z : bit (Tags.point .ground) = bit bot := (last (ρ := σ) e rfl k).mp a
    simp at z

theorem exclude {t n c d} (h : Shape true t) (e : Returning.endsAt 0 t = true) :
    ¬ Embeds n (P (.all t)) (.all t) c d := by
  obtain ⟨w⟩ := masked h e
  exact w.exclude

/-- Under the two binders, index 0 is X and index 1 is A. -/
def body (f : Ty) := Ty.arr (step (.var 0) (.arr f (.var 1))) (.var 0)
def carrier (f : Ty) := Ty.all (body f)

theorem iterator {f n c d} (h : Body f) (e : sign true 0 f) :
    ¬ Embeds n (P (carrier f)) (carrier f) c d :=
  exclude (t := body f)
    (.arr (.call (.var _ _) (.arr (simple h _) (.var _ _))
      ⟨e,by simp [sign]⟩) (.var _ _)) rfl

end F17.MIterator
