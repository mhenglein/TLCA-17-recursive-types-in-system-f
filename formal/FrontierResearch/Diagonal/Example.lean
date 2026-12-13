import FrontierResearch.Diagonal.Carrier
import FrontierResearch.Truth.Recursor

namespace F17.Diagonal.Example
open Tm F17.Stream
open Instances (sign)
open Interaction (recursion)

/-- U = ∀A.(∀X.(A→X)→A→X)→A. -/
def step := Ty.all (.arr (.arr (.var 1) (.var 0)) (.arr (.var 1) (.var 0)))
def body := Ty.arr step (.var 0)
def U := Ty.all body
def applyArg := gen (lam (.arr (.var 1) (.var 0)) (lam (.var 1) (app (var 1) (var 0))))
def take := lam (.var 0) (var 0)
def maker := lam U (gen (lam step
  (app (app (inst (var 0) (.var 0)) take) (app (inst (var 1) (.var 0)) (var 0)))))
def alg := Ty.all (.arr (.arr (.var 0) U) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))
def reader := gen (lam alg (lam U (app (inst (var 0) (.var 0)) applyArg)))

theorem ok : U.ok 0 := by simp [U,body,step,Ty.ok]
theorem fits : bare U ∧ check true U := by
  simp [U,body,step,bare,check,safe,sign,Ty.ok]

theorem falseType (σ) : ¬ Truth.means U σ := by
  intro h
  exact h False (fun _ f x => f x)

theorem types : Has 0 [] maker (.arr U U) ∧ Has 0 [] reader (recursion U (.var 0)) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : step.ok 1 := by simp [step,Ty.ok]
  have arg (Γ) : Has 1 Γ applyArg step :=
    .gen (.lam ⟨Nat.lt_succ_self _,Nat.zero_lt_succ _⟩
      (.lam (Nat.lt_succ_self _) (.app (.var rfl) (.var rfl))))
  have unfoldU {Γ t} (h : Has 1 Γ t U) : Has 1 Γ (inst t (.var 0)) body := by
    have u := Has.inst (b := body) h a
    simpa [body,step,Ty.put,Ty.liftAt] using u
  constructor
  · apply Has.lam ok
    apply Has.gen
    simp only [List.map,liftClosed ok]
    apply Has.lam k
    have z : Has 1 [step,U] (var 0) step := .var rfl
    have e := z.inst a
    simp only [Ty.put] at e
    exact .app (.app e (.lam a (.var rfl))) (.app (unfoldU (.var rfl)) z)
  · have g : alg.ok 1 := by simp [alg,U,body,step,Ty.ok]
    simp only [recursion,liftClosed ok]
    exact .gen (.lam g (.lam (Stream.larger ok) (.app (unfoldU (.var rfl)) (arg _))))

theorem blocked {c r f} (p : Has 0 [] c (.arr U U))
    (v : Has 0 [] r (recursion U f)) : ¬ Algebra.Law U c r :=
  noRule ok fits.1 fits.2 p v

theorem church {c r a f} (p : Has 0 [] c (.arr a Six.natural))
    (v : Has 0 [] r (recursion Six.natural f)) : ¬ Algebra.Law Six.natural c r := by
  apply noRule _ _ _ p v <;> simp [Six.natural,Six.numeral,Ty.ok,bare,check]

end F17.Diagonal.Example
