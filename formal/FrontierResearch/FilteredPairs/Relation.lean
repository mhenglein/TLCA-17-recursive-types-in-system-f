import FrontierResearch.PairLaw.Control

/-! Extra lower obligations for a fixed trial. The universal choice
stores an ordinary and a refined predicate as well as the primary and rows. -/
namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can Assignment codes extendAt ap bot cb cp)
open Diagonal (code)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

def filterPair (b d : Can) (q : Binary) : Binary :=
  ⟨fun x y => b.holds x ∧ d.holds x ∧ q.holds x y,b.base,d.base,q.base⟩

def allow (c : Tm) (j : Nat) (t : Ty) (i : Nat) (p : Can) (e : Column)
    (b d : Can) (q : Binary) :=
  policy c t i p e (filterPair b d q) ∧
  (i = j+2 → b = Cofinal.total ∧ d = name (large a))

def holds (c : Tm) (j : Nat) :
    Ty → Relations → Assignment → Table → Assignment → Assignment → D → D → Prop
  | .var i, σ, _, _, _, _, x, y => (σ i).holds x y
  | .arr a b, σ, π, δ, μ, ν, h, f =>
      ∀ x, Closed x → low a π x → test a δ x → low a μ x → Refine.holds 0 a μ ν x →
      ∀ y, Closed y → holds c j a σ π δ μ ν x y →
      holds c j b σ π δ μ ν (ap h x) (run f x y)
  | .all t, σ, π, δ, μ, ν, h, f =>
      ∀ u : Ty, u.ok 0 → ∀ i p e b d q, allow c j u i p e b d q →
      holds c j t (bind 0 q σ) (add p π) (more e δ) (add b μ) (add d ν)
        (ap h (codes.get i)) (run f (codes.get i) (code u))

theorem basic (c j t σ π δ μ ν) : holds c j t σ π δ μ ν bot bot := by
  induction t generalizing σ π δ μ ν with
  | var i => exact (σ i).base
  | arr _ _ _ ih =>
    intro x _ _ _ _ _ y _ _
    simp only [run,Tags.apBot]
    exact ih _ _ _ _ _
  | all _ ih =>
    intro t _ i p e b d q _
    simp only [run,Tags.apBot]
    exact ih _ _ _ _ _

def pred (c : Tm) (j : Nat) (t : Ty) (σ : Relations) (π : Assignment)
    (δ : Table) (μ ν : Assignment) : Binary :=
  ⟨holds c j t σ π δ μ ν,basic c j t σ π δ μ ν⟩

theorem weaken (c j t k q r s b d σ π δ μ ν) :
    holds c j (Ty.liftAt k t) (bind k q σ) (extendAt k r π) (insert k s δ)
      (extendAt k b μ) (extendAt k d ν) = holds c j t σ π δ μ ν := by
  induction t generalizing k σ π δ μ ν with
  | var i =>
    funext x y; simp only [Ty.liftAt,holds,bind]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb =>
    simp only [Ty.liftAt,holds,low,Tags.weaken,lift,Refine.weaken,ha,hb]
  | all b hb =>
    simp only [Ty.liftAt,holds,add,← shift,← Tags.next,← next,hb]

theorem substitute (c j t k u σ π δ μ ν) :
    holds c j (Ty.put k u t) σ π δ μ ν =
    holds c j t (bind k (pred c j u σ π δ μ ν) σ) (extendAt k (lowCan u π) π)
      (insert k (interp u δ) δ) (extendAt k (lowCan u μ) μ)
      (extendAt k (Refine.pred 0 u μ ν) ν) := by
  induction t generalizing k σ π δ μ ν u with
  | var i =>
    funext x y
    by_cases h : i < k
    · simp [Ty.put,holds,bind,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,bind,pred]
      · simp [Ty.put,holds,bind,h,e]
  | arr a b ha hb =>
    simp only [Ty.put,holds,low,lowCan,Tags.substitute,put,Refine.substitute,ha,hb]
  | all t ih =>
    have w (q r s b d) : pred c j (u.liftAt 0) (bind 0 q σ) (add r π)
        (more s δ) (add b μ) (add d ν) = pred c j u σ π δ μ ν := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have z (π r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    have e (s) : interp (u.liftAt 0) (more s δ) = interp u δ := by
      funext i
      exact z (δ i) (s i)
    have m (r s) : Refine.pred 0 (u.liftAt 0) (add r μ) (add s ν) = Refine.pred 0 u μ ν := by
      unfold Refine.pred; congr 1; exact Refine.weaken _ _ _ _ _ _ _
    simp only [Ty.put,holds,ih,w,m,z,e,add,shift,Tags.next,next]

end F17.Layered.PairLaw.Filtered
