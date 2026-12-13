import FrontierResearch.Rectangles.Ready

namespace F17.Rectangles
open Pure.Model Square Fibre Instances

/-- Count direct arguments of the bound variable on the spine.
Other domains must be negative in that variable, or omit it. -/
inductive Spine : Nat → Nat → Ty → Prop where
  | positive {m j t} : sign true j t → Spine m j t
  | take {m j t} : Spine m j t → Spine (m+1) j (.arr (.var j) t)
  | skip {m j a t} : sign false j a → Spine m j t → Spine m j (.arr a t)
  | enter {m j t} : Spine m (j+1) t → Spine m j (.all t)

def receiver (m : Nat) (b : Ty) := sign false 0 b ∨ Spine m 0 b

def subset (c d : Can) := ∀ x, c.holds x → d.holds x

theorem Extra.grows {n c q} (u : Extra n c q) : subset c q := by
  induction u with
  | stop => exact fun _ h => h
  | more _ _ _ k => exact fun y h => k y (.inl h)

theorem remember {c d : Can} (s : small d) (a : subset c d) {x} (r : d.holds x) :
    subset (add c (x .a) (x .b)) d := by
  obtain ⟨R,_,e⟩ := s
  rintro y (h|⟨l,u⟩)
  · exact a _ h
  · apply (e _).mpr
    rw [l,u]; exact (e _).mp r

/-- Starting with the pairs already retained in c, up to m further
pairs from d suffice to test the body at d. The other variables,
including binders entered later, keep their assignments. -/
theorem Spine.cover {W : Policy} {m j t} (h : Spine m j t)
    {d : Can} (s : small d) {c} (a : subset c d) {ρ y}
    (tests : ∀ q, Extra m c q → subset q d → holds W t (extendAt j q ρ) y) :
    holds W t (extendAt j d ρ) y := by
  induction h generalizing c ρ y with
  | positive h =>
    exact (vary (W := W) a _ _ _ _).1 h (tests c (.stop _ _) a)
  | @take m j t _ ih =>
    intro x gx r
    have eq (q) : holds W (.var j) (extendAt j q ρ) x = q.holds x := by
      simp [holds,extendAt]
    rw [eq] at r
    apply ih (remember s a r)
    intro q e b
    apply tests _ (.more _ _ e) b x gx
    rw [eq]
    exact e.grows x (.inr ⟨rfl,rfl⟩)
  | @skip m j u t v _ ih =>
    intro x gx r
    apply ih a
    intro q e b
    exact tests q e b x gx ((vary (W := W) b u _ _ _).2 v r)
  | @enter m j t _ ih =>
    intro i q w
    rw [← next]
    apply ih a
    intro z e b
    rw [next]
    exact tests z e b i q w

/-- The same small tests justify the body at *any* ready relation,
even when no entry for the whole supplied instance is available. -/
theorem atReceiver {W : Policy} {m b} (h : receiver m b)
    {d : Can} (s : ready d) {ρ y}
    (all : ∀ q, q = total ∨ Extra m least q → holds W b (extendAt 0 q ρ) y) :
    holds W b (extendAt 0 d ρ) y := by
  rcases h with neg|p
  · exact (vary (W := W) (c := d) (d := total) (fun _ _ => trivial) b _ _ _).2
      neg (all total (.inl rfl))
  · exact p.cover s.1 (fun _ r => contains s r)
      (fun q e _ => all q (.inr e))

end F17.Rectangles
