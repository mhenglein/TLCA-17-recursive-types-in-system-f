# Type substitution with colours on written binders

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Child
import BaseC

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Equality of coloured types retains old copies and all written ∀
    labels. The transfer list is a separate ledger, not part of equality. -/
inductive K where
  | idx (i : Nat)
  | old (i : Nat) (bit : Bool)
  | fresh (i : Nat) (bit : Bool)
  | arr (a b : K)
  | all (q : Bool) (body : K)

namespace K
def move (b : Bool) : K → K
  | .fresh i p => .fresh i (p ^^ b)
  | x => x

@[simp] theorem twice (p x) : move p (move p x) = x := by
  cases x <;> simp [move]

def allow (p : Bool) : K → Prop
  | .fresh _ q => q = p
  | _ => True

theorem send {p x} (h : allow p x) (q) : allow (p ^^ q) (move q x) := by
  cases x <;> simp_all [allow,move]

def scopeAt (k : Nat) : K → Prop
  | .idx i => i < k
  | .arr x y => scopeAt k x ∧ scopeAt k y
  | .all _ x => scopeAt (k+1) x
  | _ => True

theorem raise {x : K} {i j} (h : scopeAt i x) (le : i ≤ j) : scopeAt j x := by
  induction x generalizing i j with
  | idx => exact Nat.lt_of_lt_of_le h le
  | arr _ _ a b => exact ⟨a h.1 le,b h.2 le⟩
  | all _ _ b => exact b h (Nat.succ_le_succ le)
  | _ => trivial

@[simp] theorem moved (k p x) : scopeAt k (move p x) = scopeAt k x := by
  cases x <;> rfl

def plug (k : Nat) (a : K) : K → K
  | .idx i => if i = k then a else .idx i
  | .arr s t => .arr (plug k a s) (plug k a t)
  | .all q t => .all q (plug (k+1) a t)
  | t => t

theorem fixed {t : K} {k} (h : scopeAt k t) (a : K) (j) (hj : k ≤ j) :
    plug j a t = t := by
  induction t generalizing j k with
  | idx n => simp [scopeAt] at h; simp [plug, show n ≠ j by omega]
  | arr s t l r => simp [scopeAt] at h; simp [plug,l h.1 _ hj,r h.2 _ hj]
  | all q b t => simp [plug,t h (j+1) (by omega)]
  | _ => rfl

abbrev Env := Nat → K
def safe (s : Env) := ∀ i, scopeAt 0 (s i)
def read (q : Bool) (s : Env) (k : Nat) : Ty → K
  | .var i => if i < k then .idx i else s (i-k)
  | .arr a b => .arr (read q s k a) (read q s k b)
  | .all b => .all q (read q s (k+1) b)
abbrev at0 (q s) := read q s 0

theorem well {s} (h : safe s) (q k) (d : Ty) : scopeAt k (read q s k d) := by
  induction d generalizing k with
  | var i =>
    simp only [read]
    split
    · assumption
    · exact raise (h _) (Nat.zero_le _)
  | arr _ _ l r => exact ⟨l k,r k⟩
  | all _ b => exact b (k+1)

theorem openRead {s} (h : safe s) (q) (a : K) (k : Nat) (d : Ty) :
    plug k a (read q s (k+1) d) = read q (add s a) k d := by
  induction d generalizing k with
  | arr x y l r => simp [read,plug,l,r]
  | all x ih => simp [read,plug,ih]
  | var i =>
    by_cases e : i < k
    · simp [read,plug,e,show i < k+1 by omega,show i ≠ k by omega]
    by_cases f : i = k
    · subst i; simp [read,plug,add]
    · have d : i-k = (i-(k+1))+1 := by omega
      simp only [read,if_neg e,if_neg (show ¬i < k+1 by omega),d,add]
      exact fixed (h _) a k (Nat.zero_le _)

theorem liftRead (q) (s : Env) (a : K) (k : Nat) (d : Ty) :
    read q (add s a) k (d.liftAt k) = read q s k d := by
  induction d generalizing k with
  | arr _ _ l r => simp [read,Ty.liftAt,l,r]
  | all _ ih => simp [read,Ty.liftAt,ih]
  | var i =>
    by_cases h : i < k
    · simp [read,Ty.liftAt,h]
    · simp [read,Ty.liftAt,h,show ¬ i+1 < k by omega,show i+1-k=i-k+1 by omega,add]

theorem lifted (p) (s : Env) (j k) (a : Ty) :
    read p s (j+k) (lifts j k a) = read p s j a := by
  induction a generalizing j with
  | var i =>
    by_cases h : i < j
    · simp [read,lifts,h,show i < j+k by omega]
    · simp [read,lifts,h,show i+k-(j+k)=i-j by omega]
  | arr _ _ l r => simp [read,lifts,l,r]
  | all _ ih => simp [read,lifts,show j+k+1=j+1+k by omega,ih]

theorem substRead (p) (s : Env) (u : Ty) (k) (d : Ty) :
    read p s k (Ty.put k (lifts 0 k u) d) = read p (add s (at0 p s u)) k d := by
  induction d generalizing k with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,read,h]
    by_cases e : i = k
    · subst i; simpa [Ty.put,read,add,at0] using lifted p s 0 k u
    · simp only [Ty.put,read,if_neg h,if_neg e,if_neg (show ¬ i-1 < k by omega),
        show i-k=i-1-k+1 by omega,add]
  | arr _ _ l r => simp [Ty.put,read,l,r]
  | all _ ih => simp [Ty.put,read,FirstPass.succ,ih]

theorem instRead (p) (s : Env) (u d : Ty) :
    at0 p s (Ty.put 0 u d) = at0 p (add s (at0 p s u)) d := by
  simpa [FirstPass.zero,at0] using substRead p s u 0 d

end K
end Colour117
````
