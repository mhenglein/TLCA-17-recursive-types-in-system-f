import FrontierResearch.BooleanPairing.Proper

namespace F17.BooleanPairing
open Tm

/-- Ask for the empty type and recurse down the true child. -/
def zero := Ty.all (.var 0)
def down (t : Ty) := gen (lam (.arr (.var 0) (t.liftAt 0))
  (lam (.arr (.var 0) zero) (lam (F (.var 0))
    (app (var 1) (app (var 0) (bit 1))))))

theorem toEmpty {n t r} (h : Ty.ok n t) (hr : Has n [] r (.all (body t))) :
    Has n [] (app (inst r zero) (down t)) (.arr t zero) := by
  have z : Ty.ok n zero := Nat.zero_lt_succ n
  have a := Has.inst hr z
  have e : Ty.put 0 zero (body t) = .arr (alg t zero) (.arr t zero) := by
    simp [body,alg,Ty.put,Ty.liftAt,Ty.cancel,Ty.liftLift]
    <;> rfl
  rw [e] at a
  refine .app a (.gen (.lam ⟨Nat.zero_lt_succ n, Ty.up h 0⟩
    (.lam ⟨Nat.zero_lt_succ n,Nat.zero_lt_succ (n+1)⟩
      (.lam ⟨okB,Nat.zero_lt_succ n⟩ (.app (a := .var 0) (.var rfl)
        (.app (a := B) (.var rfl) ?_))))))
  exact .gen (.lam (Nat.zero_lt_succ (n+1)) (.lam (Nat.zero_lt_succ (n+1)) (.var rfl)))

end F17.BooleanPairing
