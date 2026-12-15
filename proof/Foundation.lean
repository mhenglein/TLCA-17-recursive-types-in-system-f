import Check

namespace F17
open Tm

def ident := gen (lam (.var 0) (var 0))

theorem Ty.up {t : Ty} {n : Nat} (h : t.ok n) (k : Nat) : (t.liftAt k).ok (n+1) := by
  induction t generalizing n k with
  | var i => simp only [Ty.ok] at h; simp only [liftAt, Ty.ok]; split <;> omega
  | arr a b ha hb => exact ⟨ha h.1 k, hb h.2 k⟩
  | all b hb => exact hb (n := n+1) h (k+1)

def LeftInv (d c : Tm) := Conv (app d (app c (var 0))) (var 0)

structure Embeds (n : Nat) (a b : Ty) (c d : Tm) : Prop where
  source : a.ok n
  target : b.ok n
  code : Has n [] c (.arr a b)
  decode : Has n [] d (.arr b a)
  left : LeftInv d c

end F17

namespace F17.Stream
open Tm

theorem liftClosed {a : Ty} {k} (ha : a.ok k) : a.liftAt k = a := by
  induction a generalizing k with
  | var i => simp [Ty.liftAt,show i < k from ha]
  | arr _ _ u v => simp only [Ty.liftAt,u ha.1,v ha.2]
  | all _ u => simp only [Ty.liftAt,u ha]

theorem putClosed {a : Ty} {k} (ha : a.ok k) (b) : Ty.put k b a = a := by
  induction a generalizing k b with
  | var i => simp [Ty.put,show i < k from ha]
  | arr _ _ u v => simp only [Ty.put,u ha.1,v ha.2]
  | all _ u => simp only [Ty.put,u ha]

theorem typeFree {k Γ t a} (h : Has k Γ t a) :
    t.liftTy k = t ∧ ∀ b, t.putTy k b = t := by
  induction h with
  | var => exact ⟨rfl,fun _ => rfl⟩
  | app _ _ u v => simp [Tm.liftTy,Tm.putTy,u.1,v.1,u.2,v.2]
  | lam h _ u | inst _ h u => simp [Tm.liftTy,Tm.putTy,u.1,u.2,liftClosed h,putClosed h]
  | gen _ u => simp [Tm.liftTy,Tm.putTy,u.1,u.2]

theorem closed {k Γ t a} (p : Has k Γ t a) {j} (e : Γ.length ≤ j) :
    t.liftAt j = t ∧ ∀ u, Tm.put j u t = t := by
  induction p generalizing j with
  | var h =>
    have w := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).choose e
    simp [Tm.liftAt,Tm.put,w]
  | app _ _ a b => simp [Tm.liftAt,Tm.put,(a e).1,(a e).2,(b e).1,(b e).2]
  | inst _ _ a => simp [Tm.liftAt,Tm.put,(a e).1,(a e).2]
  | lam _ _ a =>
    have r := a (j := j+1) (Nat.succ_le_succ e)
    simp [Tm.liftAt,Tm.put,r.1,r.2]
  | gen _ a =>
    have r := a (j := j) (by simpa using e)
    simp [Tm.liftAt,Tm.put,r.1,r.2]

theorem still {t a} (p : Has 0 [] t a) (j) : t.liftAt j = t :=
  (closed p (Nat.zero_le j)).1

theorem subst {t a} (p : Has 0 [] t a) (j u) : Tm.put j u t = t :=
  (closed p (Nat.zero_le j)).2 u

theorem larger {a : Ty} {k} (h : a.ok k) : a.ok (k+1) := by
  rw [← liftClosed h]
  exact Ty.up h _

end F17.Stream

namespace F17.Interaction

/-- f represents F(X) under Y and X, with X at index zero. -/
def recursion (n f : Ty) : Ty :=
  .all (.arr (.all (.arr (.arr (.var 0) ((n.liftAt 0).liftAt 0))
    (.arr (.arr (.var 0) (.var 1)) (.arr f (.var 1)))))
    (.arr (n.liftAt 0) (.var 0)))

end F17.Interaction

namespace F17.Algebra
open Tm

/-- Weaken under the fresh type variable Y and the two extra term
variables g (index 1) and x (index 0). -/
def under (m : Tm) := ((m.liftTy 0).liftAt 0).liftAt 0
def foldAt (r : Tm) := app (inst (under r) (.var 0)) (var 1)

/-- The open equation at a variable result type. No law for a
specialized decoder, or for the opposite composite, is required. -/
def Law (t : Ty) (c r : Tm) : Prop :=
  let u := t.liftAt 0
  Conv (app (foldAt r) (app (under c) (var 0)))
    (app (app (app (inst (var 1) u) (inst ident u)) (foldAt r)) (var 0))

end F17.Algebra

namespace F17.FiniteSpecialisation.Relative

def a := Ty.var 0
def b := Ty.var 1

end F17.FiniteSpecialisation.Relative
