import FrontierResearch.Split

namespace F17
open Tm

/-- The type of a Mendler algebra for a type `t` and result type `y`.

The argument `t` and `y` are understood in the current type context.  The
bound variable at index zero is the algebra's abstract carrier. -/
def RAlg (t y : Ty) : Ty :=
  Ty.all (.arr
    (.arr (.var 0) (t.liftAt 0))
    (.arr (.arr (.var 0) (y.liftAt 0))
      (.arr (P (.var 0)) (y.liftAt 0))))

/-- The body under the result-type binder in Mendler's `R` type. -/
def RBody (t : Ty) : Ty :=
  .arr (RAlg (t.liftAt 0) (.var 0))
    (.arr (t.liftAt 0) (.var 0))

/-- The Church-style type of Mendler's `R` for the strictly positive `P`. -/
def RType (t : Ty) : Ty :=
  Ty.all (RBody t)

/-- `ΛX. λup. λrec. λx. ΛB. λb. up (x[B] b)`.

The second recursive-result argument `rec` is deliberately unused. -/
def mendlerStep (t : Ty) : Tm :=
  gen (lam (.arr (.var 0) (t.liftAt 0))
    (lam (.arr (.var 0) ((P t).liftAt 0))
      (lam (P (.var 0))
        (gen (lam (.var 0)
          (app (var 3) (app (inst (var 1) (.var 0)) (var 0))))))))

theorem Ty.liftLift (t : Ty) (j : Nat) :
    (t.liftAt j).liftAt j = (t.liftAt j).liftAt (j + 1) := by
  induction t generalizing j with
  | var i =>
    by_cases h : i < j
    · simp [Ty.liftAt, h] <;> omega
    · by_cases h' : i = j
      · simp [Ty.liftAt, h'] <;> omega
      · have h'' : ¬i + 1 < j + 1 := by omega
        simp [Ty.liftAt, h, h''] <;> omega
  | arr a b ha hb =>
    simp [Ty.liftAt, ha, hb]
  | all b hb =>
    simp [Ty.liftAt, hb (j := j + 1)]

theorem mendlerStepTyped {n t} (h : Ty.ok n t) :
    Has n [] (mendlerStep t) (RAlg t (P t)) := by
  unfold mendlerStep RAlg
  apply Has.gen
  apply Has.lam
  · exact ⟨Nat.zero_lt_succ n, Ty.up h 0⟩
  apply Has.lam
  · exact ⟨Nat.zero_lt_succ n, Ty.up (Pok h) 0⟩
  apply Has.lam
  · exact Pok (n := n + 1) (t := .var 0) (Nat.zero_lt_succ n)
  apply Has.gen
  apply Has.lam
  · exact Nat.zero_lt_succ (n + 1)
  apply Has.app (a := .var 1)
  · apply Has.var
    simp [Ty.liftAt]
    exact Ty.liftLift t 0
  · apply Has.app (a := .var 0)
    · apply Has.inst (b := .arr (.var 0) (.var 2))
      · apply Has.var
        simp [P, Ty.liftAt]
      · exact Nat.zero_lt_succ (n + 1)
    · apply Has.var
      simp [Ty.liftAt]

theorem Ty.put_P_var_zero (u : Ty) :
    Ty.put 1 u (P (.var 0)) = P (.var 0) := by
  simp [P, Ty.put, Ty.liftAt]

theorem RType_inst {t} :
    Ty.put 0 (P t) (RBody t) =
      .arr (RAlg t (P t)) (.arr t (P t)) := by
  unfold RBody RAlg
  simp [Ty.put, Ty.liftAt, Ty.cancel, Ty.liftLift, Ty.put_P_var_zero]

theorem R_specialize {n t r} (ht : Ty.ok n t)
    (hr : Has n [] r (RType t)) :
    Has n [] (app (inst r (P t)) (mendlerStep t))
      (.arr t (P t)) := by
  have hr' : Has n [] r (.all (RBody t)) := by
    simpa [RType] using hr
  have hs := Has.inst hr' (Pok ht)
  change Has n [] (inst r (P t)) (Ty.put 0 (P t) (RBody t)) at hs
  rw [RType_inst] at hs
  exact .app hs (mendlerStepTyped ht)

theorem mendler_embedding {n t r i} (ht : Ty.ok n t)
    (hr : Has n [] r (RType t))
    (hi : Has n [] i (.arr (P t) t))
    (law : Conv
      (app (app (inst r (P t)) (mendlerStep t)) (app i (var 0)))
      (app (app (app (inst (mendlerStep t) t) (inst ident t))
        (app (inst r (P t)) (mendlerStep t))) (var 0))) :
    Embeds n (P t) t i (app (inst r (P t)) (mendlerStep t)) := by
  refine ⟨Pok ht, ht, hi, R_specialize ht hr, ?_⟩
  unfold LeftInv
  apply Conv.trans law
  unfold mendlerStep
  apply Conv.trans (Conv.app
    (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [ident, Tm.put, Tm.putTy, Tm.liftAt, Tm.liftTy, Ty.put, Ty.liftAt]
  apply Conv.trans (Conv.gen (Conv.lam _ (Conv.app (Conv.betaTy _ _) .refl)))
  simp [Tm.putTy, Ty.put]
  apply Conv.trans (Conv.gen (Conv.lam _ (Conv.beta _ _ _)))
  apply Conv.trans (Conv.gen (Conv.eta _ (inst (var 0) (.var 0))))
  exact Conv.etaTy (var 0)

end F17
