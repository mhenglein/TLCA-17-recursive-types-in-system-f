import FrontierResearch.Stream.Church

/-! The source is a word of pairs of type and term arguments.
The target is independent of the length of the word. -/
namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

def word (r : Ty) : Nat → Ty
  | 0 => r
  | m+1 => P (word r m)

def entry (r : Ty) := Ty.arr (P r) r
def line (r : Ty) := Ty.arr N (entry r)
def storeTy (r : Ty) := Ty.arr (line r) r

theorem nOk : Ty.ok 0 N := by simp [N,Ty.ok]
theorem wordOk {r} (a : Ty.ok 0 r) (m) : Ty.ok 0 (word r m) := by
  induction m with
  | zero => exact a
  | succ _ h => exact Pok h
theorem entryOk {r} (a : Ty.ok 0 r) : Ty.ok 0 (entry r) := ⟨Pok a,a⟩
theorem lineOk {r} (a : Ty.ok 0 r) : Ty.ok 0 (line r) := ⟨nOk,entryOk a⟩
theorem storeOk {r} (a : Ty.ok 0 r) : Ty.ok 0 (storeTy r) := ⟨lineOk a,a⟩

def total : Ty → Nat
  | .var _ => 0
  | .arr a b => total a + total b
  | .all b => total b + 1

theorem count {r} (a : Ty.ok 0 r) (m) :
    total (word r m) = total r + m ∧ total (storeTy r) = 3 * total r + 2 := by
  constructor
  · induction m with
    | zero => rfl
    | succ m h => simp [word,P,liftClosed (wordOk a m),total,h,Nat.add_assoc]
  · simp [storeTy,line,entry,P,liftClosed a,N,total]; omega

/-- Remove a fresh binding after weakening an arbitrary term. -/
@[simp] theorem dropTm (t : Tm) (k v) : Tm.put k v (t.liftAt k) = t := by
  induction t generalizing k v with
  | var i =>
    by_cases h : i < k
    · simp [Tm.put,Tm.liftAt,h]
    · simp [Tm.put,Tm.liftAt,h,show ¬ i+1 < k by omega,show i+1 ≠ k by omega]
  | _ => simp_all [Tm.put,Tm.liftAt]

@[simp] theorem dropTy (t : Tm) (k u) : (t.liftTy k).putTy k u = t := by
  induction t generalizing k u <;> simp_all [Tm.liftTy,Tm.putTy]

theorem cross (t : Tm) {i j : Nat} (h : i ≤ j) :
    (t.liftAt i).liftAt (j+1) = (t.liftAt j).liftAt i := by
  induction t generalizing i j with
  | var n => simp only [Tm.liftAt]; congr 1; (repeat' split) <;> omega
  | lam _ _ ih => exact congrArg _ (ih (Nat.succ_le_succ h))
  | _ => simp_all [Tm.liftAt]

def under (t : Tm) : Nat → Tm
  | 0 => t
  | i+1 => (under t i).liftAt 0

theorem boundary (t i) : (under t i).liftAt i = under t (i+1) := by
  induction i with
  | zero => rfl
  | succ i h =>
    change ((under t i).liftAt 0).liftAt (i+1) = (under t (i+1)).liftAt 0
    rw [cross _ (Nat.zero_le i),h]

theorem putUnder (t : Tm) (i u) : Tm.put i u (under t (i+1)) = under t i := by
  rw [← boundary t i,dropTm]

@[simp] theorem twice (t : Tm) (u) :
    Tm.put 1 u ((t.liftAt 0).liftAt 0) = t.liftAt 0 :=
  putUnder t 1 u

@[simp] theorem apart (t : Tm) (i j) : (t.liftAt i).liftTy j = (t.liftTy j).liftAt i := by
  induction t generalizing i j <;> simp_all [Tm.liftAt,Tm.liftTy]

end F17.Packing
