import FrontierResearch.Layered.Meaning

namespace F17.Layered
open Pure.Model
open Tags (ap absD closedAp absEq)

theorem subTm (t u : Tm) (k ξ ζ ρ σ) :
    val (Tm.put k u t) ξ ζ ρ σ =
      val t ξ ζ (insert k (val u ξ ζ ρ σ) ρ) (insert k (Tags.val u ζ σ) σ) := by
  induction t generalizing u k ξ ζ ρ σ with
  | var i => simp only [Tm.put,val,Pure.Model.insert]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [Tm.put,val,hf,hx,Tags.subTm]
  | inst f t hf => simp only [Tm.put,val,hf]
  | lam a b hb =>
    simp only [Tm.put,val,hb,insert_next]
    exact congrArg absD (funext fun x => congrArg absD (funext fun y => by
      rw [← insert_zero x σ,← insert_zero y ρ,upTm,Tags.upTm]))
  | gen b hb =>
    simp only [Tm.put,val,hb]
    exact congrArg absD (funext fun x => congrArg absD (funext fun y => by
      rw [← insert_zero x ζ,← insert_zero y ξ,upTy,Tags.upTy]))

theorem subTy (t : Tm) (u : Ty) (k ξ ζ ρ σ) :
    val (t.putTy k u) ξ ζ ρ σ =
      val t (insert k (Diagonal.tag u ξ) ξ) (insert k (Tags.tag u ζ) ζ) ρ σ := by
  induction t generalizing u k ξ ζ ρ σ with
  | gen b hb =>
    simp only [Tm.putTy,val,hb,insert_next]
    exact congrArg absD (funext fun x => congrArg absD (funext fun y => by
      rw [← insert_zero x ζ,← insert_zero y ξ,Diagonal.tagUp,Tags.tagUp]))
  | _ => simp only [Tm.putTy,val,Diagonal.tagPut,Tags.tagPut,Tags.subTy, *]

theorem eta {f} (h : Closed f) : absD (fun x => absD (run f x)) = f :=
  (absEq (fun x _ => Tags.eta (closedAp h x))).trans (Tags.eta h)

/-- No typing restriction on conversions or intermediate expressions. -/
theorem sound {m m'} (e : Conv m m') {ξ ζ ρ σ} (a : Valid ξ) (b : Valid ζ)
    (c : Valid ρ) (d : Valid σ) : val m ξ ζ ρ σ = val m' ξ ζ ρ σ := by
  induction e generalizing ξ ζ ρ σ with
  | refl => rfl
  | symm _ p => exact (p a b c d).symm
  | trans _ _ p q => exact (p a b c d).trans (q a b c d)
  | app _ e p q => simp only [val,p a b c d,q a b c d,Tags.sound e b d]
  | inst t _ p => simp only [val,p a b c d]
  | lam _ _ p => exact absEq fun x hx => absEq fun y hy => p a b (c.pushD hy) (d.pushD hx)
  | gen _ p => exact absEq fun x hx => absEq fun y hy => p (a.pushD hy) (b.pushD hx) c d
  | beta t m u =>
    rw [val,lam _ _ _ _ _ _ (Tags.closedVal _ b d) (closed _ a b c d),subTm,insert_zero,insert_zero]
  | betaTy m u =>
    rw [val,gen _ _ _ _ _ (Tags.closedTag _ b) (Diagonal.closedTag _ a),subTy,insert_zero,insert_zero]
  | eta t f =>
    simp only [val,Tags.val, ← insert_zero, upTm]
    exact eta (closed f a b c d)
  | etaTy f =>
    simp only [val,Tags.tag,Diagonal.tag, ← insert_zero, upTy]
    exact eta (closed f a b c d)

end F17.Layered
