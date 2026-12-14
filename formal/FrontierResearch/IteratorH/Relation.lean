import FrontierResearch.IteratorH.Base

/-! Adapt the two lower obligations in FilteredPairs to the H handler.
At a private label other than the selected one the extra ordinary
predicate is fixed. Its refined companion may also be total. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open PairLaw.Filtered (filterPair)
open Tags (Can Assignment codes extendAt ap bot cb cp)
open Diagonal (code)

def allow (W : PairLaw.Policy) (j : Nat) (t : Ty) (i : Nat) (p : Can) (e : Column)
    (b d : Can) (q : Binary) :=
  W t i p e (filterPair b d q) ∧
  (i = j+2 → b = Cofinal.total ∧ d = Tags.tiny) ∧
  (i ≠ 0 → i ≠ j+2 → b = p ∧ (d = p ∨ d = Cofinal.total))

def holds (W : PairLaw.Policy) (j : Nat) :
    Ty → Relations → Assignment → Table → Assignment → Assignment → D → D → Prop
  | .var i, σ, _, _, _, _, x, y => (σ i).holds x y
  | .arr a b, σ, π, δ, μ, ν, h, f =>
      ∀ x, Closed x → low a π x → test a δ x → low a μ x → Refine.holds 0 a μ ν x →
      ∀ y, Closed y → holds W j a σ π δ μ ν x y →
      holds W j b σ π δ μ ν (ap h x) (run f x y)
  | .all t, σ, π, δ, μ, ν, h, f =>
      ∀ u : Ty, u.ok 0 → ∀ i p e b d q, allow W j u i p e b d q →
      holds W j t (PairLaw.bind 0 q σ) (add p π) (more e δ) (add b μ) (add d ν)
        (ap h (codes.get i)) (run f (codes.get i) (code u))

theorem basic (W j t σ π δ μ ν) : holds W j t σ π δ μ ν bot bot := by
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

def pred (W : PairLaw.Policy) (j : Nat) (t : Ty) (σ : Relations) (π : Assignment)
    (δ : Table) (μ ν : Assignment) : Binary :=
  ⟨holds W j t σ π δ μ ν,basic W j t σ π δ μ ν⟩

theorem weaken (W j t k q r s b d σ π δ μ ν) :
    holds W j (Ty.liftAt k t) (PairLaw.bind k q σ) (extendAt k r π) (insert k s δ)
      (extendAt k b μ) (extendAt k d ν) = holds W j t σ π δ μ ν := by
  induction t generalizing k σ π δ μ ν with
  | var i =>
    funext x y; simp only [Ty.liftAt,holds,PairLaw.bind]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb =>
    simp only [Ty.liftAt,holds,low,Tags.weaken,lift,Refine.weaken,ha,hb]
  | all b hb =>
    simp only [Ty.liftAt,holds,add,← shift,← Tags.next,← next,hb]

theorem substitute (W j t k u σ π δ μ ν) :
    holds W j (Ty.put k u t) σ π δ μ ν =
    holds W j t (PairLaw.bind k (pred W j u σ π δ μ ν) σ) (extendAt k (lowCan u π) π)
      (insert k (interp u δ) δ) (extendAt k (lowCan u μ) μ)
      (extendAt k (Refine.pred 0 u μ ν) ν) := by
  induction t generalizing k σ π δ μ ν u with
  | var i =>
    funext x y
    by_cases h : i < k
    · simp [Ty.put,holds,PairLaw.bind,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,holds,PairLaw.bind,pred]
      · simp [Ty.put,holds,PairLaw.bind,h,e]
  | arr a b ha hb =>
    simp only [Ty.put,holds,low,lowCan,Tags.substitute,put,Refine.substitute,ha,hb]
  | all t ih =>
    have w (q r s b d) : pred W j (u.liftAt 0) (PairLaw.bind 0 q σ) (add r π)
        (more s δ) (add b μ) (add d ν) = pred W j u σ π δ μ ν := by
      unfold pred; congr 1; exact weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have z (π r) : lowCan (u.liftAt 0) (extendAt 0 r π) = lowCan u π := by
      unfold lowCan Tags.interp; congr 1; exact Tags.weaken _ _ _ _ _ _
    have e (s) : interp (u.liftAt 0) (more s δ) = interp u δ := by
      funext i
      exact z (δ i) (s i)
    have m (r s) : Refine.pred 0 (u.liftAt 0) (add r μ) (add s ν) = Refine.pred 0 u μ ν := by
      unfold Refine.pred; congr 1; exact Refine.weaken _ _ _ _ _ _ _
    simp only [Ty.put,holds,ih,w,m,z,e,add,shift,Tags.next,next]

end F17.Layered.IteratorH.Second
