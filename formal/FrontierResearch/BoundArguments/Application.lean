import FrontierResearch.BoundArguments.Sides

namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (Assignment extendAt ap)
open Instances (sign)
open Returning (endsAt)

variable {U V : Policy} {i b : Ty} {l : List Ty} {w : D}

theorem every {t σ j z} (e : endsAt j t) (h : σ j = top) (U V x) :
    side U V z t σ x := by
  induction t generalizing σ j x with
  | var k =>
    simp [endsAt] at e
    rw [side,e,h]; trivial
  | arr a b _ r => exact fun _ _ _ => r e h _
  | all t h' =>
    intro i _ q _
    exact h' (j := j+1) (σ := extendAt 0 q σ) e h _

theorem spikePass {a : Ty} (e : endsAt 0 b) (p : pattern (.all b) a) (w l i σ) :
    side (big (.all b) w l) (small (.all b) w l i) false a σ (spike i) := by
  obtain ⟨k,τ,h,y⟩ := p
  cases a with
  | var j => exact False.elim (k ⟨j,rfl⟩)
  | arr => contradiction
  | all c =>
    have r : endsAt 0 c := filledEnd h _ 1 (Nat.zero_lt_succ _) (by rwa [Ty.all.inj y])
    intro j _ q z
    by_cases d : j = i
    · exact every (σ := extendAt 0 q σ) r (z.2 d) _ _ _
    rw [offTag d]
    exact empty _ _ _ _ _

/-- Only recently bound variables can still be assigned the private label. -/
def avoids (i : Ty) (d : Nat) (τ : Assign) := ∀ j, d ≤ j → τ j ≠ i

theorem applyAt {a t τ σ f d} (e : endsAt 0 b) (v : i ∈ l) (r : rigid i)
    (o : legal τ) (h : agrees (big (.all b) w l) τ σ) (u : avoids i d τ)
    (sz : width a < width i) (z : ∀ j, a = Ty.var j → j < d → sign false 0 t)
    (p : side (big (.all b) w l) (small (.all b) w l i) false (.all t) σ f) :
    side (big (.all b) w l) (small (.all b) w l i) false (Ty.put 0 a t) σ
      (ap f (code (fill τ a 0))) := by
  let U := big (.all b) w l
  let V := small (.all b) w l i
  let q := upper U V a σ
  have lo (x) : side U V true a σ x → q.holds x :=
    let m := sandwich (U := U) (V := V) (fun _ _ g => g.1) a σ x
    m.2 ∘ m.1
  apply (BoundArguments.substitute (U := U) (V := V) t 0 a σ _ lo (fun _ k => k)).2
  by_cases hit : fill τ a 0 = i
  · have g : ∃ j, a = Ty.var j := Classical.byContradiction fun no =>
      Nat.ne_of_lt sz (congrArg width (r _ ⟨no,τ,o,hit⟩))
    obtain ⟨j,rfl⟩ := g
    have y : τ j = i := by simpa [fill] using hit
    have lt : j < d := Nat.lt_of_not_ge (fun k => u j k y)
    apply (mono (q := q) (r := top) (fun _ _ => trivial) U V false t σ 0 _).2 (z j rfl lt)
    exact p _ (filledClosed o _ _) top ⟨fun _ => .inl trivial,fun _ => rfl⟩
  apply p _ (filledClosed o _ _) q
  refine ⟨?_,fun y => False.elim (hit y)⟩
  by_cases g : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := g
    simpa [q,upper,side,fill] using h j
  exact fun y => .inr ⟨i,v,spikePass e ⟨g,τ,o,y⟩ _ _ _ _⟩

end F17.BoundArguments
