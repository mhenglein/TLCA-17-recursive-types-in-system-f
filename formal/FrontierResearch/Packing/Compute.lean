import FrontierResearch.Packing.Selector

/-! The selector equations are on actual numerals. Its two payloads
and the continuation need not be closed, or even typable. -/
namespace F17.Packing
open Tm F17.Stream.Church F17.Stream

def push (r a s) := app (app (pushLine r) a) s

theorem firstRun (r a s) : Conv (run r a s zero) (app (seed r) a) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  exact Conv.beta _ _ _

variable {r : Ty} (v : Ty.ok 0 r)
include v

theorem exposed (a s n) :
    Conv (app (push r a s) n) (app (run r a s n) (pick r)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  simp only [run,Tm.put,subst (seedHas v),subst (stepHas v),subst (pickHas v)]
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  simp only [Tm.put,subst (seedHas v),subst (stepHas v),subst (pickHas v)]
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst (seedHas v),subst (stepHas v),subst (pickHas v)]
  exact .refl

omit v in
theorem runSucc (r a s n) : Conv (run r a s (num (n+1)))
    (app (app (step r) s) (run r a s (num n))) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  simp [Tm.put,(typeFree (numeral n)).1,still (numeral n)]
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  simp [Tm.putTy,(typeFree (numeral n)).2]
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  simp [Tm.put,subst (numeral n)]
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst (numeral n),run]
  exact .refl

omit v in
theorem initRead (r a k) :
    Conv (app (app (seed r) a) k) (app (app k a) zero) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,zero]
  exact .refl

def moreK (r) (s k : Tm) := lam (entry r) (lam N
  (app (app ((k.liftAt 0).liftAt 0) (app ((s.liftAt 0).liftAt 0) (var 0))) (app next (var 0))))

omit v in
theorem stepRead (r s p k) :
    Conv (app (app (app (step r) s) p) k) (app p (moreK r s k)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  have drop3 := putUnder s 3
  have drop2 := putUnder s 2
  simp [under] at drop3 drop2
  simp [Tm.put,subst Church.typed,moreK,drop3,drop2]
  exact .refl

omit v in
theorem advance (r s k e i) :
    Conv (app (app (moreK r s k) e) i) (app (app k (app s i)) (app next i)) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst Church.typed]
  exact .refl

def cellAt (a s : Tm) : Nat → Tm
  | 0 => a
  | n+1 => app s (num n)

omit v in
theorem fold (r a s n k) :
    Conv (app (run r a s (num n)) k) (app (app k (cellAt a s n)) (num n)) := by
  induction n generalizing k with
  | zero => exact (Conv.app (firstRun r a s) .refl).trans (initRead r a k)
  | succ n ih =>
    apply Conv.trans (.app (runSucc _ _ _ n) .refl)
    apply Conv.trans (stepRead r s _ k)
    exact (ih _).trans (advance r s k _ _)

theorem atNum (a s n) :
    Conv (app (push r a s) (num n)) (cellAt a s n) := by
  apply Conv.trans (exposed v _ _ _)
  apply Conv.trans (fold _ _ _ _ _)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put]
  exact .refl

end F17.Packing
