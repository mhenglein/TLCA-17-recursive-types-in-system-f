import Target

/- Structural rules used for the optional ambient-context test. -/

namespace F17
open Tm

theorem Has.append {n Γ t a} (h : Has n Γ t a) (Δ : List Ty) :
    Has n (Γ ++ Δ) t a := by
  induction h generalizing Δ with
  | var h =>
    apply Has.var
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]
  | app _ _ hf hx => exact .app (hf Δ) (hx Δ)
  | lam h _ hb => exact .lam h (hb Δ)
  | inst _ h hf => exact .inst (hf Δ) h
  | gen _ hb => apply Has.gen; rw [List.map_append]; exact hb _

end F17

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

end F17.Algebra

namespace TLCA17.Open
open F17 Algebra

-- Contract a type beta step in any open context.
theorem putOK (b : Ty) {j n x} (o : Ty.ok (n+1) b) (v : Ty.ok n x) (lt : j ≤ n) :
 Ty.ok n (Ty.put j x b) := by
 induction b generalizing j n x with
 | var i =>
   simp only [Ty.ok] at o
   simp only [Ty.put]
   split
   · simp [Ty.ok]; omega
   split
   · exact v
   · simp [Ty.ok]; omega
 | arr a b f g => exact ⟨f o.1 v lt,g o.2 v lt⟩
 | all b f => exact f (n:=n+1) (j:=j+1) o (Ty.up v 0) (by omega)

theorem putLift (b x : Ty) {j k} (h : j ≤ k) :
 Ty.put (k+1) (x.liftAt j) (b.liftAt j) = (Ty.put k x b).liftAt j := by
 induction b generalizing j k x with
 | var i =>
   by_cases a : i < j
   · simp [Ty.liftAt,Ty.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i < k
   · simp [Ty.liftAt,Ty.put,a,c]
   by_cases d : i = k
   · subst i; simp [Ty.liftAt,Ty.put,a]
   · simp [Ty.liftAt,Ty.put,a,c,d,show ¬i-1 < j by omega,show i-1+1=i by omega]
 | arr a b l r => simp only [Ty.liftAt,Ty.put,l _ h,r _ h]
 | all b ih =>
   simp only [Ty.liftAt,Ty.put,lift_lift x (Nat.zero_le j),ih _ (Nat.succ_le_succ h)]

theorem putPut (b x y : Ty) {j k} (h : j ≤ k) :
 Ty.put k y (Ty.put j x b) = Ty.put j (Ty.put k y x) (Ty.put (k+1) (y.liftAt j) b) := by
 induction b generalizing j k x y with
 | var i =>
   by_cases a : i < j
   · simp [Ty.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i = j
   · subst i; simp [Ty.put,show j < k+1 by omega]
   by_cases d : i < k+1
   · simp [Ty.put,d,c,a,show i-1 < k by omega]
   by_cases r : i = k+1
   · subst i; simp [Ty.put,show ¬k+1 < j by omega,show k+1 ≠ j by omega]
   · simp [Ty.put,d,c,a,r,show ¬i-1 < k by omega,show i-1 ≠ k by omega,
       show ¬i-1 < j by omega,show i-1 ≠ j by omega]
 | arr a b l r => simp only [Ty.put,l _ _ h,r _ _ h]
 | all b ih =>
   simp only [Ty.put,ih _ _ (Nat.succ_le_succ h),← lift_lift y (Nat.zero_le j),
       putLift x y (Nat.zero_le k)]

theorem typeStep {k Γ m a} (h : Has k Γ m a) {n j x}
 (eq : k = n+1) (ok : Ty.ok n x) (lt : j ≤ n) :
 Has n (Γ.map (Ty.put j x)) (m.putTy j x) (Ty.put j x a) := by
 induction h generalizing n x j with
 | var e => exact .var (by simp [e])
 | app _ _ f r => exact .app (f eq ok lt) (r eq ok lt)
 | lam o _ f => subst_vars; exact .lam (putOK _ o ok lt) (f rfl ok lt)
 | inst _ o f =>
   subst_vars
   rw [putPut _ _ _ (Nat.zero_le j)]
   exact .inst (f rfl ok lt) (putOK _ o ok lt)
 | @gen z Γ m a _ f =>
   subst_vars
   have e : (Γ.map (Ty.put j x)).map (Ty.liftAt 0) =
       (Γ.map (Ty.liftAt 0)).map (Ty.put (j+1) (x.liftAt 0)) := by
     rw [List.map_map,List.map_map]
     exact congrArg (fun g => Γ.map g) (funext fun u => (putLift u x (Nat.zero_le j)).symm)
   apply Has.gen
   rw [e]
   exact f (n:=n+1) rfl (Ty.up ok 0) (by omega)

theorem weaken {n Γ m t} (h : Has n Γ m t) {k : Nat} {Δ}
 (lift : ∀ i a, Γ[i]? = some a → Δ[if i < k then i else i+1]? = some a) :
 Has n Δ (m.liftAt k) t := by
 induction h generalizing k Δ with
 | var e => exact .var (lift _ _ e)
 | app _ _ f x => exact .app (f lift) (x lift)
 | inst _ w f => exact .inst (f lift) w
 | @lam n Γ a b m w _ f =>
   apply Has.lam w
   apply f
   intro i a e
   cases i with
   | zero => exact e
   | succ i =>
     have t : (if i+1 < k+1 then i+1 else i+1+1) = (if i < k then i else i+1)+1 := by
       split <;> split <;> omega
     rw [t]
     exact lift _ _ e
 | gen _ f =>
   apply Has.gen
   apply f
   intro i a e
   rw [List.getElem?_map] at e ⊢
   obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e
   simp [lift _ _ eb]

theorem termStep {n Γ m t} (h : Has n Γ m t) {k u Δ}
 (sub : ∀ i a, Γ[i]? = some a → Has n Δ (Tm.put k u (.var i)) a) :
 Has n Δ (Tm.put k u m) t := by
 induction h generalizing k u Δ with
 | var e => exact sub _ _ e
 | app _ _ f x => exact .app (f sub) (x sub)
 | inst _ w f => exact .inst (f sub) w
 | @lam n Γ a b m w _ f =>
   apply Has.lam w
   apply f
   intro i t e
   cases i with
   | zero => exact Has.var e
   | succ i =>
     have v : Has n (a::Δ) ((Tm.put k u (.var i)).liftAt 0) t :=
       weaken (sub i t e) (by intro j _ h; simpa using h)
     by_cases b : i < k
     · simpa [Tm.put,Tm.liftAt,b] using v
     by_cases d : i = k
     · subst i; simpa [Tm.put] using v
     · simpa [Tm.put,Tm.liftAt,b,d,show i-1+1=i by omega] using v
 | gen _ f =>
   apply Has.gen
   apply f
   intro i a e
   rw [List.getElem?_map] at e
   obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e
   have v := freshType (sub i b eb) 0
   by_cases f : i < k
   · simpa [Tm.put,f,Tm.liftTy] using v
   by_cases l : i = k <;> simpa [Tm.put,f,l,Tm.liftTy] using v

theorem vvt (m : Tm) (i j) :
 (m.liftAt j).liftTy i = (m.liftTy i).liftAt j := by
 induction m generalizing i j <;> simp_all [Tm.liftAt,Tm.liftTy]

theorem vvv (m : Tm) {j k} (lt : j ≤ k) :
 (m.liftAt k).liftAt j = (m.liftAt j).liftAt (k+1) := by
 induction m generalizing j k with
 | var i => simp only [Tm.liftAt]; split <;> split <;> split <;> simp <;> omega
 | app _ _ f x => simp only [Tm.liftAt,f lt,x lt]
 | inst _ _ f | gen _ f => simp only [Tm.liftAt,f lt]
 | lam _ _ f => simp only [Tm.liftAt,f (Nat.succ_le_succ lt)]

theorem vv (m x : Tm) {j k} (lt : j ≤ k) :
 Tm.put (k+1) (x.liftAt j) (m.liftAt j) = (Tm.put k x m).liftAt j := by
 induction m generalizing j k x with
 | var i =>
   by_cases a : i < j
   · simp [Tm.liftAt,Tm.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i < k
   · simp [Tm.liftAt,Tm.put,a,c]
   by_cases d : i = k
   · subst i; simp [Tm.liftAt,Tm.put,a]
   · simp [Tm.liftAt,Tm.put,a,c,d,show ¬i-1 < j by omega,show i-1+1=i by omega]
 | app _ _ f g => simp only [Tm.liftAt,Tm.put,f _ lt,g _ lt]
 | inst _ _ f => simp only [Tm.liftAt,Tm.put,f _ lt]
 | lam _ _ f =>
   simp only [Tm.liftAt,Tm.put,vvv x (Nat.zero_le j),f _ (Nat.succ_le_succ lt)]
 | gen _ f => simp only [Tm.liftAt,Tm.put,vvt,f _ lt]

theorem tv (m : Tm) (x : Ty) (k j) :
 (m.liftAt j).putTy k x = (m.putTy k x).liftAt j := by
 induction m generalizing k j x <;> simp_all [Tm.liftAt,Tm.putTy]

theorem undoV (m x : Tm) (k) : Tm.put k x (m.liftAt k) = m := by
 induction m generalizing k x with
 | var i =>
   by_cases h : i < k
   · simp [Tm.liftAt,Tm.put,h]
   · simp [Tm.liftAt,Tm.put,h,show ¬i+1 < k by omega,show i+1 ≠ k by omega]
 | _ => simp_all [Tm.liftAt,Tm.put]

theorem undoT (m : Tm) (x : Ty) (k) : (m.liftTy k).putTy k x = m := by
 induction m generalizing k x <;> simp_all [Tm.liftTy,Tm.putTy]

end TLCA17.Open
