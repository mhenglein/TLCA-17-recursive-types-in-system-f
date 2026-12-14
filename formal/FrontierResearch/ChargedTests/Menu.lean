import FrontierResearch.MarkedObservations.Result

/-! A price can constrain each occurrence separately. The empty
type argument admits arbitrary relations on tokens and costs. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web} {R : Type} [Cost R]

structure Menu (w : Web) (R : Type) where
  permits : Value w.L R → Value w.D R → Prop
  all : ∀ P, permits (noneV w.L R) P

def interp (m : Menu w R) : Ty → Env w.D R → Value w.D R
  | .var i, σ => σ i
  | .arr a b, σ => fun p r => ∀ u, supply (interp m a σ) (w.tm.arg p) u →
      interp m b σ (w.tm.result p) (r+u)
  | .all b, σ => fun p r => ∀ L P, m.permits L P → ∀ u, supply L (w.ty.arg p) u →
      interp m b (front P σ) (w.ty.result p) (r+u)

theorem weak (m : Menu w R) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Menu w R) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]

end F17.ChargedTests
