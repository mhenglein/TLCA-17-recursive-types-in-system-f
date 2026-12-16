import Printed

/- Printed LICS 1987, p. 31, Section 2.1, Figure 1 and reduction 5.
   This separate test binds all three variables of the translated equation.
   De Bruijn indices for terms and types count separately from zero. -/
namespace Page31
open F17 F17.Tm
open TLCA17.Open
open F17.CarrierAmplification.Continuation (step reduce)
set_option autoImplicit false

-- The body uses a new A, so that the occurrence of X in Z(X) has index 1.
def body (t : Ty) : Ty := .all (.arr (.arr (t.liftAt 0) (.var 0)) (.var 0))
def stepType (s y : Ty) : Ty :=
  .all (.arr (.arr (.var 0) (s.liftAt 0))
    (.arr (.arr (.var 0) (y.liftAt 0)) (.arr (body (.var 0)) (y.liftAt 0))))
def recType (s : Ty) : Ty :=
  .all (.arr (stepType (s.liftAt 0) (.var 0)) (.arr (s.liftAt 0) (.var 0)))

theorem licensed : TLCA17.positive (body (.var 0)) ∧ ¬ TLCA17.strict (body (.var 0)) := by
  simp [TLCA17.positive, TLCA17.strict, TLCA17.test, body, Ty.ok, Ty.liftAt]

-- In the order Y, g, p. Mendler writes B, a and b.
def moveIn (e : Tm) := ((e.liftTy 0).liftAt 0).liftAt 0
def left (c r : Tm) :=
  app (app (inst (moveIn r) (.var 0)) (var 1)) (app (moveIn c) (var 0))
def right (s : Ty) (r : Tm) :=
  let t := s.liftAt 0
  let idAt := lam t (var 0)
  let call := app (inst (moveIn r) (.var 0)) (var 1)
  app (app (app (inst (var 1) t) idAt) call) (var 0)
def bindAll (s : Ty) (t : Tm) :=
  gen (lam (stepType (s.liftAt 0) (.var 0)) (lam (body (s.liftAt 0)) t))
def result (s : Ty) : Ty :=
  .all (.arr (stepType (s.liftAt 0) (.var 0)) (.arr (body (s.liftAt 0)) (.var 0)))

variable {n : Nat} {Γ : List Ty} {s : Ty} {c r : Tm}

-- Both lambda terms are typed. The identity is the literal monomorphic one.
theorem typed (os : s.ok n)
    (hc : Has n Γ c (.arr (body s) s)) (hr : Has n Γ r (recType s)) :
    Has n Γ (bindAll s (left c r)) (result s) ∧
    Has n Γ (bindAll s (right s r)) (result s) := by
  let t := s.liftAt 0
  let Δ := body t :: stepType t (.var 0) :: Γ.map (Ty.liftAt 0)
  have ot : t.ok (n+1) := Ty.up os 0
  have oz : (body t).ok (n+1) := ⟨⟨Ty.up ot 0, Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _⟩
  have og : (stepType t (.var 0)).ok (n+1) := by
    have k := Ty.up ot 0
    simp [stepType, body, Ty.ok, Ty.liftAt, k]
  have close : ∀ {m}, Has (n+1) Δ m (.var 0) → Has n Γ (bindAll s m) (result s) :=
    fun h => .gen (.lam og (.lam oz h))
  have k : Has (n+1) Δ (moveIn c) (.arr (body t) t) := by
    simpa [body, t, Ty.liftAt, Algebra.lift_lift s (Nat.le_refl 0)] using! underTwo hc s
  have u : Has (n+1) Δ (moveIn r) (recType t) := by
    simpa [recType, stepType, body, t, Ty.liftAt, Algebra.lift_lift s (Nat.le_refl 0),
      Algebra.lift_lift (s.liftAt 0) (Nat.zero_le 1)] using! underTwo hr s
  have y : (Ty.var 0).ok (n+1) := Nat.zero_lt_succ _
  have q : Has (n+1) Δ (inst (moveIn r) (.var 0))
      (.arr (stepType t (.var 0)) (.arr t (.var 0))) := by
    simpa [recType, stepType, body, Ty.liftAt, Ty.put, Algebra.lift_lift t (Nat.le_refl 0)]
      using Has.inst u y
  have g : Has (n+1) Δ (var 1) (stepType t (.var 0)) := .var rfl
  have p : Has (n+1) Δ (var 0) (body t) := .var rfl
  have call := Has.app q g
  have atS := Has.inst g ot
  simp [body, Ty.put, Ty.liftAt] at atS
  exact ⟨close (.app call (.app k p)),
    close (.app (.app (.app atS (.lam ot (.var rfl))) call) p)⟩

-- Check the print directly against the open theorem. Its polymorphic
-- identity contracts by one type beta step to the printed identity.
theorem direct (os : s.ok n) (wf : ∀ t ∈ Γ, Ty.ok n t)
    (hc : Has n Γ c (.arr (body s) s)) (hr : Has n Γ r (recType s)) :
    ¬ Conv (left c r) (right s r) := by
  intro h
  have idEq : Conv (inst ident (s.liftAt 0)) (lam (s.liftAt 0) (var 0)) := .betaTy _ _
  exact TLCA17.noMendler os wf hc hr (h.trans (.app (.app (.app .refl idEq.symm) .refl) .refl))

-- Challenge the need for separate preservation of an open equation.
-- Derive the contradiction straight from noRetraction.
theorem bound (os : s.ok n) (wf : ∀ t ∈ Γ, Ty.ok n t)
    (hc : Has n Γ c (.arr (body s) s)) (hr : Has n Γ r (recType s)) :
    ¬ Conv (bindAll s (left c r)) (bindAll s (right s r)) := by
  intro h
  apply noRetraction os wf hc (decoder os hr)
  unfold bindAll at h
  have applied := (Conv.betaTy _ (body s)).symm.trans
    ((Conv.inst (body s) h).trans (.betaTy _ (body s)))
  simp only [putTy] at applied
  have e := replaceOne (unlam (unlam applied)) (step s)
  simp only [left, right, moveIn, putTy, tv, undoT, Ty.cancel, put,
    vv _ _ (Nat.le_refl 0), undoV, Nat.zero_lt_succ, if_true, Ty.put] at e
  have idEq : Conv (inst ident s) (lam s (var 0)) := .betaTy _ _
  exact e.trans ((Conv.app (.app (.app .refl idEq.symm) .refl) .refl).trans (reduce s _))

-- Empty contexts give two closed terms of the same type.
theorem closed (os : s.ok 0)
    (hc : Has 0 [] c (.arr (body s) s)) (hr : Has 0 [] r (recType s)) :
    Has 0 [] (bindAll s (left c r)) (result s) ∧
    Has 0 [] (bindAll s (right s r)) (result s) ∧
    ¬ Conv (bindAll s (left c r)) (bindAll s (right s r)) :=
  ⟨(typed os hc hr).1, (typed os hc hr).2, bound os (by simp) hc hr⟩

-- The two operator types really can have closed terms.
-- At O = ∀A.A take c p = p[O] id and r[Y] g s = s[Y].
def O : Ty := .all (.var 0)
def c0 : Tm := lam (body O) (app (inst (var 0) O) (lam O (var 0)))
def r0 : Tm := gen (lam (stepType O (.var 0)) (lam O (inst (var 0) (.var 0))))

theorem control :
    Has 0 [] c0 (.arr (body O) O) ∧ Has 0 [] r0 (recType O) ∧
    ¬ Conv (bindAll O (left c0 r0)) (bindAll O (right O r0)) := by
  have k : O.ok 0 := Nat.zero_lt_succ 0
  have introTy : Has 0 [] c0 (.arr (body O) O) := by
    apply Has.lam (by simp [body, O, Ty.ok, Ty.liftAt])
    have p : Has 0 [body O] (var 0) (body O) := .var rfl
    exact .app (Has.inst p k) (.lam k (.var rfl))
  have recTy : Has 0 [] r0 (recType O) := by
    apply Has.gen
    apply Has.lam (by simp [stepType, body, O, Ty.ok, Ty.liftAt])
    apply Has.lam (show O.ok 1 from Nat.zero_lt_succ 1)
    exact Has.inst (a := .var 0) (b := .var 0) (.var rfl)
      (show (Ty.var 0).ok 1 from Nat.zero_lt_succ _)
  exact ⟨introTy, recTy, (closed k introTy recTy).2.2⟩

#print axioms licensed
#print axioms typed
#print axioms direct
#print axioms bound
#print axioms closed
#print axioms control
end Page31
