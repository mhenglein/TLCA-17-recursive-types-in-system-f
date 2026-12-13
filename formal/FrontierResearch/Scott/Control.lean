import FrontierResearch.Scott.Predecessor

/-! Reconstructing a value from the two branches passes both tests but
does not recover the original variable of sum type. -/
namespace F17.Scott
open F17.Stream Tm Pure.Model
open Tags (ap bot cb absD val eval)
open Positions (big bigClosed)

/-- λx:G(N).x[G(N)] b l. -/
def rebuild (n) := lam (G n) (app (app (inst (var 0) (G n)) (inZero n)) (inSucc n))

variable {n : Ty} (o : Ty.ok 0 n)
include o

theorem rebuildTyped : Has 0 [] (rebuild n) (.arr (G n) (G n)) := by
  have v : Has 0 [G n] (var 0) (G n) := .var rfl
  exact .lam (goodG o) (.app (.app (useG v (goodG o))
    ((zeroTyped o).append _)) ((succTyped o).append _))

theorem rebuildAt (t) :
    Conv (app (rebuild n) t)
      (app (app (inst t (G n)) (inZero n)) (inSucc n)) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp only [Tm.put,subst (zeroTyped o),subst (succTyped o)]
  exact .refl

theorem fixesZero : Conv (app (rebuild n) (inZero n)) (inZero n) :=
  (rebuildAt o _).trans (onZero n _ _ _)

theorem fixesSucc : Conv (app (rebuild n) (app (inSucc n) (var 0)))
    (app (inSucc n) (var 0)) :=
  (rebuildAt o _).trans (onSucc n _ _ _ _)

theorem notIdentity : ¬ Conv (app (rebuild n) (var 0)) (var 0) := by
  let k := absD (fun x => x)
  have ck : Closed k := Tags.closedAbs Tags.Boundary.finId (fun _ h => h)
  have a (u) (c : Closed u) : ap k u = u := eval Tags.Boundary.finId c
  intro h
  have q := Tags.sound ((rebuildAt o _).symm.trans h) Raw.valid (Raw.valid.pushD ck)
  change ap (ap (ap k bot) _) _ = k at q
  rw [a _ cb,Tags.apBot,Tags.apBot] at q
  have e := a _ bigClosed
  rw [← q,Tags.apBot] at e
  exact show bot .ground from e.symm ▸ (show big .ground from trivial)

theorem twoForms :
    Has 0 [] (rebuild n) (.arr (G n) (G n)) ∧
    Conv (app (rebuild n) (inZero n)) (inZero n) ∧
    Conv (app (rebuild n) (app (inSucc n) (var 0))) (app (inSucc n) (var 0)) ∧
    ¬ Conv (app (rebuild n) (var 0)) (var 0) :=
  ⟨rebuildTyped o,fixesZero o,fixesSucc o,notIdentity o⟩

omit o in
theorem unequal :
    Has 0 [] ident I ∧ I ≠ G I ∧ Case I (G I) (inZero I) (inSucc I) Example.h :=
  ⟨.gen (.lam (Nat.zero_lt_succ _) (.var rfl)),by decide,Example.caseData⟩

end F17.Scott
