import FrontierResearch.Algebra.Law

/-! Type-check both sides of the exact open computation rule. -/
namespace F17.Algebra
open Tm

theorem lift_lift (u : Ty) {j k} (h : j ≤ k) :
    (u.liftAt k).liftAt j = (u.liftAt j).liftAt (k+1) := by
  induction u generalizing k j with
  | var i => simp only [Ty.liftAt]; split <;> split <;> split <;> simp <;> omega
  | arr u v a b => simp only [Ty.liftAt,a h,b h]
  | all b ih => exact congrArg Ty.all (ih (Nat.succ_le_succ h))

theorem lift_put (b u : Ty) {j k} (h : j ≤ k) :
    (Ty.put j u b).liftAt k = Ty.put j (u.liftAt k) (b.liftAt (k+1)) := by
  induction b generalizing k j u with
  | var i =>
    by_cases a : i < j
    · simp [Ty.put,Ty.liftAt,a,show i < k by omega,show i < k+1 by omega]
    by_cases e : i = j
    · subst i; simp [Ty.put,Ty.liftAt,show j < k+1 by omega]
    by_cases d : i < k+1
    · simp [Ty.put,Ty.liftAt,d,e,a,show i-1 < k by omega]
    · simp [Ty.put,Ty.liftAt,d,e,a,show ¬i-1 < k by omega,
        show ¬i+1 < j by omega,show i+1 ≠ j by omega,show i-1+1=i by omega]
  | arr u v a b => simp only [Ty.put,Ty.liftAt,a _ h,b _ h]
  | all b ih =>
    simp only [Ty.put,Ty.liftAt,ih _ (Nat.succ_le_succ h),lift_lift u (Nat.zero_le k)]

theorem freshType {n Γ m t} (h : Has n Γ m t) (k : Nat) :
    Has (n+1) (Γ.map (Ty.liftAt k)) (m.liftTy k) (t.liftAt k) := by
  induction h generalizing k with
  | var m => apply Has.var; simp [m]
  | app _ _ f x => exact .app (f k) (x k)
  | lam m _ b => exact .lam (Ty.up m _) (b k)
  | inst _ a f =>
    rw [lift_put _ _ (Nat.zero_le k)]
    exact .inst (f k) (Ty.up a _)
  | @gen n Γ b t _ ih =>
    apply Has.gen
    have e : (Γ.map (Ty.liftAt k)).map (Ty.liftAt 0) =
        (Γ.map (Ty.liftAt 0)).map (Ty.liftAt (k+1)) := by
      rw [List.map_map,List.map_map]
      exact congrArg (fun f => Γ.map f) (funext fun u => lift_lift u (Nat.zero_le k))
    rw [e]
    exact ih _

theorem unusedTerm {m k} (h : Tm.bound k m) : m.liftAt k = m := by
  induction m generalizing k with
  | var i => simp [Tm.liftAt,show i < k from h]
  | app _ _ f x => simp only [Tm.liftAt,f h.1,x h.2]
  | lam _ _ b | gen _ b | inst _ _ b => simp only [Tm.liftAt,b h]

theorem inContext {n m t} (h : Has n [] m t) (Γ) :
    Has (n+1) Γ (under m) (t.liftAt 0) := by
  have a : Has (n+1) [] (m.liftTy 0) (t.liftAt 0) := freshType h 0
  have e : (m.liftTy 0).liftAt 0 = m.liftTy 0 := unusedTerm a.bound
  rw [under,e,e]
  exact a.append Γ

theorem liftR (t : Ty) : (RType t).liftAt 0 = RType (t.liftAt 0) := by
  simp [RType,RBody,RAlg,P,Ty.liftAt,← Ty.liftLift,← lift_lift _ (Nat.zero_le 1)]

theorem applyR (t y) : Ty.put 0 y (RBody t) = .arr (RAlg t y) (.arr t y) := by
  simp [RBody,RAlg,Ty.put,Ty.liftAt,Ty.cancel,Ty.liftLift,Ty.put_P_var_zero]

def context (u : Ty) := [P u,RAlg u (.var 0)]

theorem bothTyped {t c r n} (ht : Ty.ok n t)
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t)) :
    let u := t.liftAt 0
    Has (n+1) (context u) (app (foldAt r) (app (under c) (var 0))) (.var 0) ∧
    Has (n+1) (context u)
      (app (app (app (inst (var 1) u) (inst ident u)) (foldAt r)) (var 0)) (.var 0) := by
  let u := t.liftAt 0
  let Γ := context u
  have a := inContext hr Γ
  rw [liftR] at a
  have b := Has.inst (b := RBody u) a (a := .var 0) (Nat.zero_lt_succ n)
  rw [applyR] at b
  have f : Has (n+1) Γ (foldAt r) (.arr u (.var 0)) := .app b (.var rfl)
  have d : Has (n+1) Γ (under c) (.arr (P u) u) := by
    have e : (P t).liftAt 0 = P u := by simp [P,u,Ty.liftAt,Ty.liftLift]
    have z := inContext hc Γ
    rw [Ty.liftAt,e] at z; exact z
  have g : Has (n+1) Γ (var 1) (RAlg u (.var 0)) := .var rfl
  have ok : u.ok (n+1) := Ty.up ht 0
  have s := Has.inst g ok
  have a' : Has (n+1) Γ ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  have i : Has (n+1) Γ (inst ident u) (.arr u u) := Has.inst a' ok
  have x : Has (n+1) Γ (var 0) (P u) := .var rfl
  simp [Ty.put,Ty.cancel,Ty.liftAt,P] at s
  exact ⟨.app f (.app d x),.app (.app (.app s i) f) x⟩

end F17.Algebra
