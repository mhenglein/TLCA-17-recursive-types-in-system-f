import FrontierResearch.SystemF
import FrontierResearch.Pure

namespace F17
open Tm

def erase : Tm → Pure.T
  | var i => .var i
  | app f x => .app (erase f) (erase x)
  | lam _ b => .lam (erase b)
  | inst f _ => erase f
  | gen b => erase b

@[simp] theorem erase_liftTy (t : Tm) (k : Nat) : erase (t.liftTy k) = erase t := by
  induction t generalizing k <;> simp_all [erase, liftTy]

@[simp] theorem erase_putTy (t : Tm) (k : Nat) (a : Ty) :
    erase (t.putTy k a) = erase t := by
  induction t generalizing k a <;> simp_all [erase, putTy]

theorem erase_lift (t : Tm) (k : Nat) : erase (t.liftAt k) = Pure.shiftAt k (erase t) := by
  induction t generalizing k with
  | var i =>
    by_cases h : i < k
    · simp [liftAt, erase, Pure.shiftAt, h, Nat.not_le.mpr h]
    · simp [liftAt, erase, Pure.shiftAt, h, Nat.le_of_not_gt h]
  | _ => simp_all [erase, liftAt, Pure.shiftAt]

theorem erase_put (t u : Tm) (k : Nat) :
    erase (put k u t) = Pure.substAt k (erase u) (erase t) := by
  induction t generalizing k u with
  | var i => simp only [put, erase, Pure.substAt]; split <;> first | rfl | (split <;> rfl)
  | _ => simp_all [erase, put, Pure.substAt, erase_lift, Pure.shift]

theorem erase_conv {t u : Tm} (h : Conv t u) : Pure.Conv (erase t) (erase u) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij
  | app _ _ ih ij => exact .app ih ij
  | lam _ _ ih => exact .lam ih
  | gen _ ih | inst _ _ ih => exact ih
  | beta a b u => rw [erase_put]; exact .beta _ _
  | betaTy b a => rw [erase_putTy]; exact .refl _
  | eta a f => simp only [erase, erase_lift]; exact .eta _
  | etaTy f => simp only [erase, erase_liftTy]; exact .refl _

/-- Closing just f in the erased equation f u = f v by the identity
    gives u = v. The substitution is made in the untyped calculus. -/
theorem collision {a : Ty}
    (h : Conv (app (inst (var 0) a) (var 1)) (app (inst (var 0) a) (var 2))) :
    Pure.Conv (.var 0) (.var 1) := by
  let id : Pure.T := .lam (.var 0)
  have e := Pure.Conv.app (.lam (erase_conv h)) (.refl id)
  have p := (Pure.Conv.beta _ id).symm.trans (e.trans (.beta _ id))
  exact (Pure.Conv.beta (.var 0) (.var 0)).symm.trans
    (p.trans (.beta (.var 0) (.var 1)))

end F17
