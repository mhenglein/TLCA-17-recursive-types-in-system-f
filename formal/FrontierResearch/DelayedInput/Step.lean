import FrontierResearch.DelayedInput.Payload

namespace F17.DelayedInput
open Pure.Model Tags Tm
open SelectedCalls (Sel zero validZero)
open SelectedAnswers (Y shift)

/-- The same comparison at an arbitrary step, abstracted outside.
    The free variables are h, p, Γ. Under the lambda they are g, h, p, Γ. -/
def full (t : Ty) :=
  lam (RAlg t Y) (app (app (app (inst (var 0) t) (inst ident t)) (var 1)) (var 2))

/-- ΛX.λf:X→T.λr:X→Y.λq:P X.r (q[X→Y] r). -/
def special (t : Ty) :=
  gen (lam (.arr Y (t.liftAt 0)) (lam (.arr Y (.var 1)) (lam (P Y)
    (app (var 1) (app (inst (var 0) (.arr Y (.var 1))) (var 1))))))

theorem specialTyped {n t} (ht : Ty.ok (n+1) t) :
    Has (n+1) [] (special t) (RAlg t Y) := by
  apply Has.gen
  refine Has.lam ⟨Nat.zero_lt_succ _,Ty.up ht 0⟩ ?_
  have ok : Ty.ok (n+2) (.arr Y (.var 1)) := ⟨Nat.zero_lt_succ _, by change 1 < n+2; omega⟩
  apply Has.lam ok
  refine Has.lam (Pok (show Ty.ok (n+2) Y from Nat.zero_lt_succ _)) ?_
  exact .app (a := Y) (.var rfl)
    (.app (Has.inst (b := .arr Y (.var 1)) (.var rfl) ok) (.var rfl))

theorem fullTyped {n t Γ} (ht : Ty.ok (n+1) t) :
    Has (n+1) (.arr t Y :: P t :: Γ) (full t) (.arr (RAlg t Y) Y) := by
  have hy : Ty.ok (n+2) (.var 1) := by change 1 < n+2; omega
  have ht' : Ty.ok (n+2) (.var 0) := Nat.zero_lt_succ _
  have ok : Ty.ok (n+1) (RAlg t Y) := ⟨⟨ht',Ty.up ht 0⟩,⟨ht',hy⟩,Pok ht',hy⟩
  apply Has.lam ok
  let Δ := RAlg t Y :: .arr t Y :: P t :: Γ
  have g : Has (n+1) Δ (var 0) (RAlg t Y) := .var rfl
  have z := Has.inst g ht
  simp [Ty.put,Ty.cancel,Ty.liftAt,P,Y] at z
  have f : Has (n+1) Δ ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  have u : Has (n+1) Δ (inst ident t) (.arr t t) := Has.inst f ht
  exact .app (.app (.app z u) (.var rfl)) (.var rfl)

theorem runSpecial (t) :
    ap (val (full t) zero env) (val (special t) zero zero) = point .ground := by
  have c := closedVal (special t) validZero validZero
  rw [full,val,eval (finVal _ (fixed zero) (change env)) c]
  let z := val (inst ident t) zero (push (val (special t) zero zero) env)
  have cz : Closed z := closedVal _ validZero (envValid.pushD c)
  change ap (ap (ap (ap (val (special t) zero zero) (tag t zero)) z) hval) payload = _
  rw [special,val,eval (finVal _ (change zero) (fixed zero)) (closedTag t validZero),
      val,eval (finVal _ (fixed _) (change zero)) cz,
      val,eval (finVal _ (fixed _) (change _)) (show Closed hval from cp _),
      val,eval (finVal _ (fixed _) (change _)) (show Closed payload from cp _)]
  exact fired t

/-- Even with the step available in full, fresh h cannot be replaced
    uniformly by selected answers. The step may be used repeatedly. -/
theorem unrestricted {n t Γ m} (ht : Ty.ok (n+1) t)
    (hm : Has (n+1) (P t :: Γ) m (.arr answers (.arr (RAlg t Y) Y))) :
    ¬ Conv (use t m) (full t) := by
  have e := usable hm
  have z : FitsAt choices 0 [] zero := by intro j a h; simp at h
  have w : Allowed codes legal zero := fun _ => ⟨0,.inl rfl,rfl⟩
  have p := typed (specialTyped ht) validZero validZero w z
  intro eq
  have q := e.2 0 (Nat.le_refl _) _ p
  rw [sound eq validZero envValid,runSpecial] at q
  exact (read Y choices).avoid q topGate

end F17.DelayedInput
