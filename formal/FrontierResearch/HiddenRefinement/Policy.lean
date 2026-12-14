import FrontierResearch.AllPredicates.Sound
import FrontierResearch.SimultaneousRetractions.Package
import FrontierResearch.Layered.Admission

/-! An upper application observes the same lower graph in the ordinary
and refined interpretations. Only the upper policy will vary. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

abbrev refineAt := Layered.Refine.holds 1

abbrev Policy := Ty → Nat → Ty → Can → Can → Prop

def free (W : Policy) :=
  (∀ t d C q, W t 0 d C q) ∧ ∀ t d C q, W t 2 d C q → name d = C

def holds (W : Policy) : Ty → Assignment → Assignment → Assignment → D → Prop
  | .var i, σ, _, _, f => (σ i).holds f
  | .arr a b, σ, π, δ, f => ∀ x, Closed x → low a π x → refineAt a π δ x →
      ∀ y, Closed y → holds W a σ π δ y → holds W b σ π δ (run f x y)
  | .all b, σ, π, δ, f => ∀ t : Ty, t.ok 0 → ∀ i d C q, W t i d C q →
      holds W b (extendAt 0 q σ) (extendAt 0 (name d) π) (extendAt 0 C δ)
        (run f (codes.get i) (code t))

theorem basic (W t σ π δ) : holds W t σ π δ bot := by
  induction t generalizing σ π δ with
  | var i => exact (σ i).base
  | arr a b _ hb => intro x _ _ _ y _ _; rw [run,Tags.apBot,Tags.apBot]; exact hb _ _ _
  | all b hb => intro t _ i d C q _; rw [run,Tags.apBot,Tags.apBot]; exact hb _ _ _

def pred (W : Policy) (t : Ty) (σ π δ : Assignment) : Can :=
  ⟨holds W t σ π δ, basic W t σ π δ⟩

theorem weaken (W t k c r s σ π δ) :
    holds W (Ty.liftAt k t) (extendAt k c σ) (extendAt k r π) (extendAt k s δ) =
      holds W t σ π δ := by
  induction t generalizing k σ π δ with
  | var i =>
    funext f; simp only [Ty.liftAt,holds,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,holds,low,Tags.weaken,refineAt,Layered.Refine.weaken,ha,hb]
  | all b hb => simp only [Ty.liftAt,holds,← Tags.next,hb]

theorem substitute (W t k u σ π δ) :
    holds W (Ty.put k u t) σ π δ =
    holds W t (extendAt k (pred W u σ π δ) σ) (extendAt k (lowCan u π) π)
      (extendAt k (Layered.Refine.pred 1 u π δ) δ) := by
  induction t generalizing k σ π δ u with
  | var i =>
    funext f
    by_cases h : i < k
    · simp [Ty.put,holds,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,extendAt,pred]
      · simp [Ty.put,holds,extendAt,h,e]
  | arr a b ha hb =>
    simp only [Ty.put,holds,low,lowCan,Tags.substitute,refineAt,Layered.Refine.substitute,ha,hb]
  | all b ih =>
    have w (q r s) : pred W (u.liftAt 0) (extendAt 0 q σ) (extendAt 0 r π) (extendAt 0 s δ)
        = pred W u σ π δ := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _ _ _
    have z (π r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    have y (r s) : Layered.Refine.pred 1 (u.liftAt 0) (extendAt 0 r π) (extendAt 0 s δ)
        = Layered.Refine.pred 1 u π δ := by
      unfold Layered.Refine.pred; congr 1; exact Layered.Refine.weaken _ _ _ _ _ _ _
    simp only [Ty.put,holds,ih,w,z,y,Tags.next]

end F17.HiddenRefinement
