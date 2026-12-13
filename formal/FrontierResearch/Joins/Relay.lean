import FrontierResearch.Joins.Bound

/-! Replace the direct B by P(B) = ∀Z.Z→B. A typed constructor can
now pass on a whole family of replies at once. -/
namespace F17.Joins.Relay
open Tm Diagonal
open F17.Stream (larger liftClosed)
open Interaction (recursion)

def query := Ty.all (.arr (P (.var 0)) (.arr (.var 1) (.var 0)))
def body := Ty.arr query (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def V := Ty.all body
def N := carrier body

def relay := gen (lam query (lam (.arr (.var 0) (.var 1))
  (lam (.var 0) (app (inst (var 4) (.var 0)) (var 0)))))
def read := gen (lam (P (.var 0)) (lam N (app (inst (var 0) (.var 0)) relay)))
def recur := lam N (app (inst (var 0) (.var 0)) (var 1))
def C := lam N (gen (lam V (app (app (app (inst (var 0) N) read) recur) (var 1))))

theorem ok : N.ok 0 := by simp [N,carrier,body,query,P,Ty.liftAt,Ty.ok]

theorem boundary : bare N ∧ ∀ m, ¬ Joins.check m true V := by
  simp [N,carrier,V,body,query,P,Ty.liftAt,Ty.ok,bare,Joins.check,direct,Instances.sign]

theorem falseType (σ) : ¬ Truth.means N σ :=
  fun h => h False (fun _ _ u x => u x)

theorem runN {k Γ m} (h : Has (k+1) Γ m N) :
    Has (k+1) Γ (inst m (.var 0)) (.arr V (.var 0)) := by
  have v := h.inst (show Ty.ok (k+1) (.var 0) from Nat.zero_lt_succ _)
  simpa [V,body,query,P,Ty.put,Ty.liftAt] using v

theorem readHas (Γ) :
    Has 1 Γ read (.all (.arr (P (.var 0)) (.arr N (.var 0)))) := by
  apply Has.gen
  apply Has.lam (show Ty.ok 2 (P (.var 0)) by simp [P,Ty.ok,Ty.liftAt])
  apply Has.lam (Diagonal.larger ok _)
  apply Has.app (runN (.var rfl))
  apply Has.gen
  apply Has.lam (by simp [query,P,Ty.ok,Ty.liftAt])
  apply Has.lam (by simp [Ty.ok])
  apply Has.lam (show Ty.ok 3 (.var 0) from Nat.zero_lt_succ _)
  have atZero {Δ} (v : Has 3 Δ (var 4) (P (.var 1))) :
      Has 3 Δ (inst (var 4) (.var 0)) (.arr (.var 0) (.var 1)) :=
    v.inst (show Ty.ok 3 (.var 0) from Nat.zero_lt_succ _)
  exact .app (atZero (.var rfl)) (.var rfl)

theorem typed : Has 0 [] C (.arr N N) := by
  apply Has.lam ok
  apply Has.gen
  simp only [List.map,liftClosed ok]
  apply Has.lam (show V.ok 1 by simp [V,body,query,P,Ty.liftAt,Ty.ok])
  have k : Has 1 [V,N] (var 0) V := .var rfl
  have h := k.inst (larger ok)
  simp only [V,body,query,P,Ty.put,liftClosed ok] at h
  exact .app (.app (.app h (readHas _)) (.lam (larger ok) (.app (runN (.var rfl)) (.var rfl))))
    (.var rfl)

def alg := Ty.all (.arr (.arr (.var 0) N) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))
def applyArg := gen (lam query (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (var 1) (var 0)))))
def reader := gen (lam alg (lam N (app (inst (var 0) (.var 0)) applyArg)))

theorem readerHas : Has 0 [] reader (recursion N (.var 0)) := by
  have arg (Γ) : Has 1 Γ applyArg V :=
    .gen (.lam (by simp [query,P,Ty.liftAt,Ty.ok]) (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
      (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl)))))
  have a : alg.ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger ok _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  simp only [recursion,Stream.liftClosed ok]
  exact .gen (.lam a (.lam (Stream.larger ok) (.app (runN (.var rfl)) (arg _))))


end F17.Joins.Relay
