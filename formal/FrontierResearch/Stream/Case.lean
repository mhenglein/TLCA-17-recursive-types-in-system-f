import FrontierResearch.Truth.Recursor

/-! Read a polymorphic argument from the head of a sequence.
The two types of positions need not coincide. -/
namespace F17.Stream
open Tm

def O := Ty.all (.var 0)
def cell := Ty.arr (P O) O
def seq (n : Ty) := Ty.arr n cell
def box (n : Ty) := Ty.arr (seq n) O
def selector (n m : Ty) := Ty.arr cell (.arr (seq n) (seq m))

/-- In the first equation the context is [a,f]. In the second it is [a,n,f].
All five typing premises are at the empty term and type contexts. -/
structure Case (n m : Ty) (z s h : Tm) : Prop where
  input : n.ok 0
  output : m.ok 0
  zero : Has 0 [] z m
  step : Has 0 [] s (.arr n m)
  choose : Has 0 [] h (selector n m)
  first : Conv (app (app (app h (var 0)) (var 1)) z) (var 0)
  next : Conv (app (app (app h (var 0)) (var 2)) (app s (var 1)))
    (app (var 2) (var 1))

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

theorem more {k Γ t a} (h : Has k Γ t a) : Has (k+1) Γ t a := by
  induction h with
  | var q => exact .var q
  | app _ _ u v => exact .app u v
  | lam q _ u => exact .lam (larger q) u
  | inst _ q u => exact .inst u (larger q)
  | gen _ u => exact .gen u

theorem okCell : cell.ok 0 := by simp [cell,P,O,Ty.liftAt,Ty.ok]
theorem okBox {n} (hn : Ty.ok 0 n) : (box n).ok 0 :=
  ⟨⟨hn,okCell⟩,Nat.zero_lt_succ 0⟩

/-- Every such box is false, even when there are no case operations. -/
theorem falseBox (n σ) : ¬ Truth.means (box n) σ := by
  intro t
  have a : Truth.means cell σ := (Truth.poly O σ).mp
  exact t (fun _ => a) False

end F17.Stream
