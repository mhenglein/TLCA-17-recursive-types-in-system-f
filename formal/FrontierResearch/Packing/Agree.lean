import FrontierResearch.Packing.Compute

/-! Only the first m closed indices will be read. We require ordinary
conversion at those positions, also after any number of fresh B,b pairs.
There is no rule turning this agreement into equality of the sequences. -/
namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

def up (s : Tm) := (s.liftTy 0).liftAt 0
def weaken (s : Tm) : Nat → Tm
  | 0 => s
  | m+1 => up (weaken s m)

theorem plus (s k) : weaken (up s) k = weaken s (k+1) := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg up h

@[simp] theorem weakenApp (s t k) : weaken (app s t) k = app (weaken s k) (weaken t k) := by
  induction k with
  | zero => rfl
  | succ _ h => rw [weaken,h]; rfl

theorem fixed {m t} (h : Has 0 [] m t) (k) : weaken m k = m := by
  induction k with
  | zero => rfl
  | succ _ e => rw [weaken,e,up,(typeFree h).1,still h]

def shift (r) := lam (line r) (lam N (app (var 1) (app next (var 0))))
def tailOf (r s) := app (shift r) s

theorem shiftHas {r} (v : Ty.ok 0 r) : Has 0 [] (shift r) (.arr (line r) (line r)) :=
  .lam (lineOk v) (.lam nOk (.app (a := N) (.var rfl)
    (.app (Church.typed.append _) (.var rfl))))

theorem atNext (r s i) : Conv (app (tailOf r s) (num i)) (app s (num (i+1))) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst Church.typed,num]
  exact .refl

def Agree (m : Nat) (s t : Tm) :=
  ∀ k i, i < m → Conv (app (weaken s k) (num i)) (app (weaken t k) (num i))

theorem agreeHead {m s t} (h : Agree (m+1) s t) : Conv (app s zero) (app t zero) :=
  h 0 0 (Nat.zero_lt_succ _)

theorem agreeTail {r m s t} (v : Ty.ok 0 r) (h : Agree (m+1) s t) :
    Agree m (tailOf r (up s)) (tailOf r (up t)) := by
  intro k i a
  simp only [tailOf,weakenApp,fixed (shiftHas v),plus]
  exact (atNext r _ i).trans ((h _ _ (Nat.succ_lt_succ a)).trans (atNext r _ i).symm)

theorem tailPush {r} (v : Ty.ok 0 r) (m a s) :
    Agree m (tailOf r (push r a s)) s := by
  intro k i _
  simp only [tailOf,push,weakenApp,fixed (shiftHas v),fixed (pushHas v)]
  exact (atNext r _ i).trans (atNum v _ _ (i+1))

end F17.Packing
