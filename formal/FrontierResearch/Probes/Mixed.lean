import FrontierResearch.Probes.Example

/-! A single mixed binder lets an ordinary constructor look up
all the private responses. This is a counterexample to transfer. -/
namespace F17.Probes.Mixed
open Tm Diagonal
open F17.Stream (larger liftClosed)

/-- K(D) = ∀X.(∀B.B→X→B)→(X→D)→X→D. -/
def ask := Ty.all (.arr (.var 0) (.arr (.var 1) (.var 0)))
def K := Ty.all (.arr ask (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1))))
def N := Ty.all (.arr K (.var 0))

/-- Give x a constant handler at B, using the supplied default b. -/
def constant := gen (lam ask (lam (.arr (.var 0) (.var 1)) (lam (.var 0) (var 4))))
def read := gen (lam (.var 0) (lam N (app (inst (var 0) (.var 0)) constant)))
def recur := lam N (app (inst (var 0) (.var 0)) (var 1))
def C := lam N (gen (lam K (app (app (app (inst (var 0) N) read) recur) (var 1))))

theorem ok : N.ok 0 := by simp [N,K,ask,Ty.ok]

theorem boundary :
    bare N ∧ ¬ allowed N ∧ ¬ Diagonal.check true N ∧ Returning.endsAt 0 (.arr K (.var 0)) := by
  simp [N,K,ask,bare,Ty.ok,allowed,Probes.check,Diagonal.check,safe,Instances.sign,
    Returning.endsAt]

theorem falseType (σ) : ¬ Truth.means N σ :=
  fun h => h False (fun _ _ u x => u x)

theorem runN {k Γ m} (h : Has (k+1) Γ m N) :
    Has (k+1) Γ (inst m (.var 0)) (.arr K (.var 0)) := by
  have v := h.inst (show Ty.ok (k+1) (.var 0) from Nat.zero_lt_succ _)
  simpa [K,ask,Ty.put,Ty.liftAt] using v

theorem readHas (Γ) :
    Has 1 Γ read (.all (.arr (.var 0) (.arr N (.var 0)))) := by
  have a : Ty.ok 3 ask := by simp [ask,Ty.ok]
  apply Has.gen
  apply Has.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
  apply Has.lam (Diagonal.larger ok _)
  apply Has.app (runN (.var rfl))
  exact .gen (.lam a (.lam ⟨Nat.zero_lt_succ _,by simp [Ty.ok]⟩ (.lam (Nat.zero_lt_succ _) (.var rfl))))

theorem typed : Has 0 [] C (.arr N N) := by
  apply Has.lam ok
  apply Has.gen
  simp only [List.map,liftClosed ok]
  apply Has.lam (show K.ok 1 by simp [K,ask,Ty.ok])
  have k : Has 1 [K,N] (var 0) K := .var rfl
  have h := k.inst (larger ok)
  simp only [ask,K,Ty.put,liftClosed ok] at h
  exact .app (.app (.app h (readHas _)) (.lam (larger ok) (.app (runN (.var rfl)) (.var rfl))))
    (.var rfl)

end F17.Probes.Mixed
