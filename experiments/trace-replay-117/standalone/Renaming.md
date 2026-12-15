# Keep the probe free

Weaken raw conversion by one term variable. This gives cancellation of a term abstraction and substitution at index 1 using the original β rules. The auxiliary structural lemmas come from [the existing typing proof](../../../formal/FrontierResearch/Algebra/Typing.lean) and [SupportSplit](../cert/SupportSplit.md), selected in [the assembler](assemble.py).

````lean
import Substitution

namespace TLCA17.Open
open F17 Tm Algebra

/-- Term weakening commutes with replacing an earlier variable. -/
theorem raisePut (m x : Tm) {j k} (h : j ≤ k) :
    (put j x m).liftAt k = put j (x.liftAt k) (m.liftAt (k+1)) := by
  induction m generalizing j k x with
  | var i =>
    by_cases a : i < j
    · simp [put,liftAt,a,show i < k by omega,show i < k+1 by omega]
    by_cases e : i = j
    · subst i; simp [put,liftAt,show j < k+1 by omega]
    by_cases d : i < k+1
    · simp [put,liftAt,d,e,a,show i-1 < k by omega]
    · simp [put,liftAt,d,e,a,show ¬i-1 < k by omega,
        show ¬i+1 < j by omega,show i+1 ≠ j by omega,show i-1+1=i by omega]
  | app _ _ f g => simp only [put,liftAt,f _ h,g _ h]
  | inst _ _ f => simp only [put,liftAt,f _ h]
  | lam _ _ f => simp only [put,liftAt,f _ (Nat.succ_le_succ h),vvv x (Nat.zero_le k)]
  | gen _ f => simp only [put,liftAt,f _ h,vvt]

theorem raise {m n : Tm} (e : Conv m n) (k : Nat) :
    Conv (m.liftAt k) (n.liftAt k) := by
  induction e generalizing k with
  | refl => exact .refl
  | symm _ ih => exact (ih k).symm
  | trans _ _ ih jh => exact (ih k).trans (jh k)
  | app _ _ ih jh => exact .app (ih k) (jh k)
  | lam t _ ih => exact .lam t (ih (k+1))
  | gen _ ih => exact .gen (ih k)
  | inst t _ ih => exact .inst t (ih k)
  | beta t b u =>
    rw [raisePut _ _ (Nat.zero_le k)]
    exact .beta t (b.liftAt (k+1)) (u.liftAt k)
  | betaTy b t =>
    rw [← tv]
    exact .betaTy (b.liftAt k) t
  | eta t f =>
    simp only [liftAt,← vvv f (Nat.zero_le k),Nat.zero_lt_succ,if_true]
    exact .eta _ _
  | etaTy f =>
    simp only [liftAt,← vvt]
    exact .etaTy _

theorem reinsert (m : Tm) (k : Nat) : put k (var k) (m.liftAt (k+1)) = m := by
  induction m generalizing k with
  | var i =>
    simp only [put,liftAt]
    split <;> split <;> first | rfl | omega | split <;> simp <;> omega
  | app _ _ l r => simp [put,liftAt,l,r]
  | inst _ _ ih => simp [put,liftAt,ih]
  | gen _ ih => simp [put,liftAt,liftTy,ih]
  | lam _ _ ih => simp [put,liftAt,ih]

theorem unlam {m n : Tm} {t} (e : Conv (lam t m) (lam t n)) : Conv m n := by
  have h := Conv.app (raise e 0) (Conv.refl (x:=var 0))
  have q := (Conv.beta t (m.liftAt 1) (var 0)).symm.trans
    (h.trans (Conv.beta t (n.liftAt 1) (var 0)))
  simpa only [reinsert] using q

/-- Replace the second variable, leaving the new test variable free. -/
theorem replaceOne {m n : Tm} (e : Conv m n) (x : Tm) :
    Conv (put 1 (x.liftAt 0) m) (put 1 (x.liftAt 0) n) :=
  unlam (t:=.var 0) (Conv.replace (.lam (.var 0) e) (.var 0) x)

end TLCA17.Open
````
