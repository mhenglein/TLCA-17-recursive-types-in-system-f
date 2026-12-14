import FrontierResearch.ExactResources.Meaning

/-! Open System F conversion, with both β and both η rules. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]

omit [Cost R] in
theorem tagUp (t : Ty) (k x) (ξ : Env A R) : tag (t.liftAt k) (add k x ξ) = tag t ξ := by
  cases t with
  | var i =>
    simp only [Ty.liftAt,tag,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | _ => rfl

omit [Cost R] in
theorem tagPut (t u : Ty) (k) (ξ : Env A R) : tag (Ty.put k u t) ξ = tag t (add k (tag u ξ) ξ) := by
  cases t with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,tag,add,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,tag,add]
      · simp [Ty.put,tag,add,h,e]
  | _ => rfl


omit [Cost R] in
theorem shiftAdd (B k x) (ρ : Env A R) :
    shift B (add k x ρ) = add k (liftV B x) (shift B ρ) := onAdd _ _ _ _

theorem pushAdd (k x) (ρ : Env A R) :
    push (add k x ρ) = add (k+1) (liftV A x) (push ρ) := by
  rw [push,shiftAdd,push,next]

variable (w : Web) (ξ : Env w.L R) (ρ : Env w.D R)

theorem upTm (t : Tm) (k x) :
    val w (t.liftAt k) ξ (add k x ρ) = val w t ξ ρ := by
  induction t generalizing R x k with
  | var i =>
    change add k x ρ (if i < k then i else i+1) = ρ i
    unfold add
    split <;> first | rfl | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  | _ => simp only [Tm.liftAt,val,pushAdd,shiftAdd, *]

theorem upTy (t : Tm) (k x) :
    val w (t.liftTy k) (add k x ξ) ρ = val w t ξ ρ := by
  induction t generalizing R x k with
  | var i => rfl
  | _ => simp only [Tm.liftTy,val,pushAdd,shiftAdd,tagUp, *]

theorem subTm (t u : Tm) (k) :
    val w (Tm.put k u t) ξ ρ = val w t ξ (add k (val w u ξ ρ) ρ) := by
  induction t generalizing R u k with
  | var i => simp only [Tm.put,val,add]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [Tm.put,val,hf,hx]
  | inst f a hf => simp only [Tm.put,val,hf]
  | lam a b hb =>
    rw [Tm.put,val,val,hb,pushAdd]
    unfold push front
    rw [upTm,shifted]
  | gen b hb =>
    rw [Tm.put,val,val,hb,shiftAdd]
    unfold push front
    rw [upTy,shifted]

theorem subTy (t : Tm) (u : Ty) (k) :
    val w (t.putTy k u) ξ ρ = val w t (add k (tag u ξ) ξ) ρ := by
  induction t generalizing R u k with
  | gen b hb =>
    rw [Tm.putTy,val,val,hb,pushAdd]
    unfold push front
    rw [tagUp,shiftTag]
  | _ => simp only [Tm.putTy,val,tagPut,shiftAdd,shiftTag, *]

theorem evalShift (x : Value A R) (σ : Env B R) :
    onEnv (send (evaluate x)) (shift A σ) = σ := funext fun _ => evaluateLift _ _

theorem evalPush (x : Value A R) (σ : Env A R) :
    onEnv (send (evaluate x)) (push σ) = front x σ := by
  rw [push,front,onAdd,evalShift,evaluateFresh]

theorem lam (a m x) :
    ap w.tm (val w (.lam a m) ξ ρ) x = val w m ξ (front x ρ) := by
  rw [val,beta,natural,evalShift,evalPush]

theorem gen (m x) :
    ap w.ty (val w (.gen m) ξ ρ) x = val w m (front x ξ) ρ := by
  rw [val,beta,natural,evalShift,evalPush]

theorem sound {t u} (e : Conv t u) : val w t ξ ρ = val w u ξ ρ := by
  induction e generalizing R with
  | refl => rfl
  | symm _ ih => exact (ih _ _).symm
  | trans _ _ ih ij => exact (ih _ _).trans (ij _ _)
  | app _ _ ih ij => rw [val,val,ih,ij]
  | lam _ _ ih | gen _ ih | inst _ _ ih => rw [val,val,ih]
  | beta a b u => rw [val,lam,subTm]
  | betaTy b a => rw [val,gen,subTy]
  | eta a f =>
    rw [val,val,val]
    unfold push front
    rw [upTm,shifted]
    exact eta _ _
  | etaTy f =>
    rw [val,val]
    unfold push front
    rw [upTy,shifted]
    exact eta _ _

end F17.ExactResources
