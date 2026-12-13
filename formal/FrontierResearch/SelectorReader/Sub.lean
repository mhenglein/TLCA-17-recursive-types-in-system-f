import FrontierResearch.SelectorReader.Code

/-! Structural codes commute with substitution even when a raw
environment can supply several conflicting tokens for one variable. -/
namespace F17.SelectorReader
open Pure.Model

theorem skip (u : Ty) (ξ d v) : reads (u.liftAt d) (d+1) ξ v ↔ reads u d ξ v := by
  induction u generalizing d v with
  | var i =>
    by_cases h : i < d
    · simp [Ty.liftAt,reads,h,show i < d+1 by omega]
    · simp [Ty.liftAt,reads,h]
  | arr a b p q => cases v <;> simp [Ty.liftAt,reads,p,q]
  | all b p => cases v <;> simp [Ty.liftAt,reads,p]

def shift (u : Ty) : Nat → Ty
  | 0 => u
  | d+1 => (shift u d).liftAt d

theorem sameCut (u : Ty) (d i) (h : i ≤ d) :
    (shift u d).liftAt i = shift u (d+1) := by
  induction d generalizing i with
  | zero => rw [show i = 0 by omega]; rfl
  | succ d ih =>
    rw [show shift u (d+1+1) = (shift u (d+1)).liftAt (d+1) by rfl]
    have move (j : Nat) (p : j ≤ d+1) :
        (shift u (d+1)).liftAt j = (shift u (d+1)).liftAt 0 := by
      induction j with
      | zero => rfl
      | succ j r =>
        have step := Ty.liftLift (shift u d) j
        rw [ih j (by omega)] at step
        exact step.symm.trans (r (by omega))
    exact (move i h).trans (move (d+1) (by omega)).symm

theorem raised (u : Ty) (ξ d v) :
    reads (shift u d) d ξ v ↔ reads u 0 ξ v := by
  induction d with
  | zero => rfl
  | succ d ih => rw [shift,skip,ih]

theorem upMatch (t : Ty) (d j x ξ v) :
    reads (t.liftAt (j+d)) d (insert j x ξ) v ↔ reads t d ξ v := by
  induction t generalizing d v with
  | var i =>
    simp only [Ty.liftAt]
    by_cases a : i < d
    · simp [show i < j+d by omega,reads,a]
    by_cases b : i < j+d
    · simp [b,reads,a,Pure.Model.insert,show i-d < j by omega]
    · simp [b,reads,a,Pure.Model.insert,show ¬i+1 < d by omega,show ¬i+1-d < j by omega,
        show i+1-d ≠ j by omega,show i+1-d-1 = i-d by omega]
  | arr a b p q => cases v <;> simp [Ty.liftAt,reads,p,q]
  | all b p => cases v <;> first | exact Iff.rfl | exact p (d+1) _

theorem subMatch (t u : Ty) (d j ξ v) :
    reads (Ty.put (j+d) (shift u d) t) d ξ v ↔
      reads t d (insert j (tag u ξ) ξ) v := by
  induction t generalizing d v with
  | var i =>
    by_cases a : i < d
    · simp [Ty.put,show i < j+d by omega,reads,a]
    by_cases b : i < j+d
    · simp [Ty.put,b,reads,a,Pure.Model.insert,show i-d < j by omega]
    by_cases c : i = j+d
    · subst i
      simp only [Ty.put,Nat.lt_irrefl,↓reduceIte,reads,a,Nat.add_sub_cancel,Pure.Model.insert,raised]
      exact ⟨fun h => ⟨okRead _ _ _ _ h,(lookup _ _ _ (okRead _ _ _ _ h)).mpr h⟩,
        fun h => (lookup _ _ _ h.1).mp h.2⟩
    · simp [Ty.put,b,c,reads,a,Pure.Model.insert,show ¬ i-1 < d by omega,
        show ¬ i-d < j by omega,show i-d ≠ j by omega,show i-1-d=i-d-1 by omega]
  | arr a b p q => cases v <;> simp [Ty.put,reads,p,q]
  | all b p =>
    cases v <;> simp only [Ty.put,reads,sameCut u d 0 (by omega)] <;> first | exact Iff.rfl | exact p (d+1) _

end F17.SelectorReader
