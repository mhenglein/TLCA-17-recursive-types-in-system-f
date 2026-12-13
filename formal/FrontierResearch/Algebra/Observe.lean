import FrontierResearch.Instances.Controls
import FrontierResearch.Mendler

/-! Test a type by a function that supplies its arguments, stopping
at the final variable. The relation there is a table entry. -/
namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)

def test (W : Policy) (t : Ty) (σ : Assignment) (q : Can) (k : Row) :=
  ∀ x, good x → holds W t σ x → q.holds (act k x)

def more (k a : Row) : Row :=
  fun j => absD (fun v => ap (k j) (ap v (a j)))
theorem moreGood {k : Row} (g : good k) (a) : good (more k a) :=
  fun j => closedAbs (finAp (constFin _) (cf _)) (fun _ _ => closedAp (g j) _)
theorem moreEval (k a) {x} (g : good x) :
    act (more k a) x = act k (act x a) :=
  funext fun j => eval (finAp (constFin _) (cf _)) (g j)

theorem actGood {x} (gx : good x) (a) : good (act x a) :=
  fun j => closedAp (gx j) _

/-- No counterexample is lost by testing results at tag zero. -/
theorem observe {W σ} (w : Tests W) (env : ∀ i, W 0 (σ i)) {t y} (gy : good y)
    (all : ∀ q, W 0 q → ∀ k, good k → test W t σ q k → q.holds (act k y)) :
    holds W t σ y := by
  induction t generalizing σ y with
  | var i =>
    have g : good (diag identity) := fun _ => closedAbs finId (fun _ h => h)
    have e {x} (gx : good x) : act (diag identity) x = x :=
      funext fun j => eval finId (gx j)
    have a := all _ (env i) _ g (fun _ gx h => by rwa [e gx])
    rwa [e gy] at a
  | arr u v _ ih =>
    intro x gx r
    apply ih env (actGood gy x)
    intro q m k g h
    rw [← moreEval k x gy]
    apply all q m _ (moreGood g x)
    intro z gz f
    rw [moreEval k x gz]
    exact h _ (actGood gz _) (f x gx r)
  | all b ih =>
    intro i c wi
    apply ih (σ := extendAt 0 c σ) _ (actGood gy _)
    · intro q m k g h
      rw [← moreEval k _ gy]
      apply all q m _ (moreGood g _)
      intro z gz f
      rw [moreEval k _ gz]
      exact h _ (actGood gz _) (f i c wi)
    · intro j; cases j with
      | zero => exact w.zero i c wi
      | succ j => exact env j

end F17.Algebra
