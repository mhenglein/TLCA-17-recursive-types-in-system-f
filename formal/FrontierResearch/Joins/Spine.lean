import FrontierResearch.Joins.Transfer

/-! Read the result of a handler with default remaining arguments.
The semantic handler for the large test simply returns its type tag. -/
namespace F17.Joins
open Pure.Model Diagonal
open Tags (extendAt bot cb cp ap absD constFin finAp eval closedAbs)
open Tags.Boundary (finId)
open Probes (top)
open Returning (endsAt)

def run : Ty → D → D
  | .var _, x => x
  | .arr _ b, x => run b (ap x bot)
  | .all b, x => run b (ap x (code vv))

theorem runFin (t) {f} (p : Tags.Fin f) : Tags.Fin (fun x => run t (f x)) := by
  induction t generalizing f with
  | var => exact p
  | arr _ _ _ ih | all _ ih => exact ih (finAp p (constFin _))

theorem runPasses {W : Policy} (h : W vv top) {j t σ x} (e : endsAt j t)
    (p : holds W t σ x) : (σ j).holds (run t x) := by
  induction t generalizing j σ x with
  | var i =>
    simp [endsAt] at e
    subst i
    exact p
  | arr a b _ ih => exact ih e (p bot cb (basic _ _ _))
  | all b ih => exact ih (j := j+1) e (p vv validVV top h)

def delay : Ty → D → D
  | .var _, y => y
  | .arr _ b, y | .all b, y => absD (fun _ => delay b y)

theorem delayFin (t) : Tags.Fin (delay t) := by
  induction t with
  | var => exact finId
  | arr _ _ _ ih | all _ ih => exact fun x a => ih x (cod a)

theorem delayClosed (t) {x} (hx : Closed x) : Closed (delay t x) := by
  induction t with
  | var => exact hx
  | arr _ _ _ ih | all _ ih => exact closedAbs (constFin _) (fun _ _ => ih)

theorem delayPasses {t j σ x} (e : endsAt j t) (p : (σ j : Tags.Can).holds x)
    (W) : holds W t σ (delay t x) := by
  induction t generalizing j σ with
  | var i =>
    simp [endsAt] at e
    subst i
    exact p
  | arr _ _ _ ih =>
    intro y h _
    rw [delay,eval (constFin _) h]
    exact ih e p
  | all _ ih =>
    intro s _ q _
    rw [delay,eval (constFin _) (show Closed (code s) from cp _)]
    exact ih (j := j+1) e p

theorem result (t x) : run t (delay t x) = x := by
  induction t with
  | var => rfl
  | arr _ _ _ ih => rw [run,delay,eval (constFin _) cb,ih]
  | all _ ih => rw [run,delay,eval (constFin _) (show Closed (code vv) from cp _),ih]

def echo (t) := absD (delay t)
theorem echoClosed (t) : Closed (echo t) := closedAbs (delayFin _) (fun _ h => delayClosed _ h)

theorem echoes (t i) : run t (ap (echo t) (code i)) = code i := by
  rw [echo,eval (delayFin _) (show Closed (code i) from cp _),result]

theorem echoPasses {u} (e : endsAt 1 u) (W σ) :
    holds W (.all u) (extendAt 0 palette σ) (echo u) := by
  intro i _ q _
  rw [echo,eval (delayFin _) (show Closed (code i) from cp _)]
  apply delayPasses e
  exact Or.inr ⟨i,rfl⟩

end F17.Joins
