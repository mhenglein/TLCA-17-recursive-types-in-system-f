import FrontierResearch.Stream.Split

/-! A concrete successful pair with different position types.
Use one step of the usual encoding of a sum. -/
namespace F17.Stream.Example
open Tm

def M := Ty.all (.arr (.var 0) (.arr (.arr I (.var 0)) (.var 0)))
def z := gen (lam (.var 0) (lam (.arr I (.var 0)) (var 1)))
def s := lam I (gen (lam (.var 0) (lam (.arr I (.var 0)) (app (var 0) (var 2)))))
def h := lam cell (lam (seq I) (lam M
  (app (app (inst (var 0) cell) (var 2)) (var 1))))

theorem okI : I.ok 0 := by simp [I,Ty.ok]
theorem okM : M.ok 0 := by simp [M,I,Ty.ok]

theorem choose : Has 0 [] h (selector I M) := by
  have v : Has 0 [M,seq I,cell] (var 0) M := .var rfl
  have k : Has 0 [M,seq I,cell] (inst (var 0) cell) (.arr cell (.arr (seq I) cell)) :=
    .inst (b := .arr (.var 0) (.arr (.arr I (.var 0)) (.var 0))) v okCell
  exact .lam okCell (.lam ⟨okI,okCell⟩ (.lam okM (.app (.app k (.var rfl)) (.var rfl))))

theorem computation (k : Nat) (t : Tm) :
    Conv (app (app (app h (var 0)) (var k)) t)
      (app (app (inst t cell) (var 0)) (var k)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.liftAt]
  exact .refl

theorem caseData : Case I M z s h := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  have b : Ty.ok 1 (.arr I (.var 0)) := ⟨larger okI,a⟩
  refine ⟨okI,okM,.gen (.lam a (.lam b (.var rfl))),
    .lam okI (.gen (.lam a (.lam b (.app (a := I) (.var rfl) (.var rfl))))),choose,?_,?_⟩
  · apply Conv.trans (computation 1 z)
    apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    exact Conv.beta _ _ _
  · apply Conv.trans (computation 2 (app s (var 1)))
    apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    exact Conv.beta _ _ _

/-- Both positions are inhabited. A constant sequence exists for either. -/
theorem constant {m : Ty} (ok : m.ok 0) :
    Has 0 [] (lam m (E O)) (seq m) :=
  .lam ok ((Etyped (t := O) (n := 0) (Nat.zero_lt_succ 0)).append [m])

end F17.Stream.Example
