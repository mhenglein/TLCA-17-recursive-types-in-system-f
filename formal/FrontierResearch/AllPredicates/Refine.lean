import FrontierResearch.BottomChild.Control

/-! The ordinary and extra predicates on an argument are tested together.
Only one positive tag requires identical choices at universal types. -/
namespace F17.Layered.Refine
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot apBot)

def holds (j : Nat) : Ty → Assignment → Assignment → D → Prop
  | .var i, _, δ, f => (δ i).holds f
  | .arr a b, π, δ, f => ∀ x, Closed x → low a π x → holds j a π δ x →
      holds j b π δ (ap f x)
  | .all b, π, δ, f => ∀ i X Y, (i = j+1 → X = Y) →
      holds j b (extendAt 0 X π) (extendAt 0 Y δ) (ap f (codes.get i))

theorem basic (j t π δ) : holds j t π δ bot := by
  induction t generalizing π δ with
  | var i => exact (δ i).base
  | arr a b _ hb => intro x _ _ _; rw [apBot]; exact hb _ _
  | all b hb => intro i X Y _; rw [apBot]; exact hb _ _

def pred (j : Nat) (t : Ty) (π δ : Assignment) : Can :=
  ⟨holds j t π δ, basic j t π δ⟩

theorem weaken (j t k r s π δ) :
    holds j (Ty.liftAt k t) (extendAt k r π) (extendAt k s δ) = holds j t π δ := by
  induction t generalizing k π δ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,holds,low,Tags.weaken,ha,hb]
  | all b hb => simp only [Ty.liftAt,holds,← Tags.next,hb]

theorem substitute (j t k u π δ) :
    holds j (Ty.put k u t) π δ =
    holds j t (extendAt k (lowCan u π) π)
      (extendAt k (pred j u π δ) δ) := by
  induction t generalizing k π δ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,pred]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb => simp only [Ty.put,holds,low,lowCan,Tags.substitute,ha,hb]
  | all b ih =>
    have w (r s) : pred j (u.liftAt 0) (extendAt 0 r π) (extendAt 0 s δ) = pred j u π δ := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _
    have z (π r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    simp only [Ty.put,holds,ih,w,z,Tags.next]

end F17.Layered.Refine
