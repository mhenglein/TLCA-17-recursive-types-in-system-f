import FrontierResearch.SelectorReader.Sub

/-! Evaluate raw terms with structural tags. Application, lambda
and the two substitution proofs follow Tags.Conversion. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (ap absD Family change fixed finAp closedAp closedAbs constFin eval absEq eta)

theorem tagUp (t : Ty) (k x ξ) : tag (t.liftAt k) (insert k x ξ) = tag t ξ := by
  cases t with
  | var i =>
    simp only [Ty.liftAt,tag,Pure.Model.insert]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b =>
    funext v
    simp only [Ty.liftAt,tag,bundle]
    apply propext
    apply exists_congr
    intro s
    exact and_congr (upMatch (.arr a b) 0 k x ξ s) Iff.rfl
  | all b =>
    funext v
    simp only [Ty.liftAt,tag,bundle]
    apply propext
    apply exists_congr
    intro s
    exact and_congr (upMatch (.all b) 0 k x ξ s) Iff.rfl

theorem tagPut (t u : Ty) (k ξ) : tag (Ty.put k u t) ξ = tag t (insert k (tag u ξ) ξ) := by
  cases t with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,tag,Pure.Model.insert,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,tag,Pure.Model.insert]
      · simp [Ty.put,tag,Pure.Model.insert,h,e]
  | arr a b =>
    funext v
    simp only [Ty.put,tag,bundle]
    apply propext
    apply exists_congr
    intro s
    exact and_congr (subMatch (.arr a b) u 0 k ξ s) Iff.rfl
  | all b =>
    funext v
    simp only [Ty.put,tag,bundle]
    apply propext
    apply exists_congr
    intro s
    exact and_congr (subMatch (.all b) u 0 k ξ s) Iff.rfl

def val : Tm → Env → Env → D
  | .var i, _, ρ => ρ i
  | .app f x, ξ, ρ => ap (val f ξ ρ) (val x ξ ρ)
  | .inst f t, ξ, ρ => ap (val f ξ ρ) (tag t ξ)
  | .lam _ b, ξ, ρ => absD (fun X => val b ξ (push X ρ))
  | .gen b, ξ, ρ => absD (fun X => val b (push X ξ) ρ)

theorem finVal (m : Tm) {g r} (hg : Family g) (hr : Family r) :
    Tags.Fin (fun X => val m (g X) (r X)) := by
  induction m generalizing g r with
  | var i => exact hr i
  | app f x hf hx => exact finAp (hf hg hr) (hx hg hr)
  | inst f t hf =>
    exact finAp (hf hg hr) (finTag t hg)
  | lam _ b hb => exact fun X a => hb hg (hr.ext (hull (dom a))) X (cod a)
  | gen b hb => exact fun X a => hb (hg.ext (hull (dom a))) hr X (cod a)

theorem closedVal (m : Tm) {ξ ρ} (g : Valid ξ) (r : Valid ρ) : Closed (val m ξ ρ) := by
  induction m generalizing ξ ρ with
  | var i => exact r i
  | app f x hf _ | inst f x hf => exact closedAp (hf g r) _
  | lam _ b hb => exact closedAbs (finVal b (fixed ξ) (change ρ)) (fun _ h => hb g (r.pushD h))
  | gen b hb => exact closedAbs (finVal b (change ξ) (fixed ρ)) (fun _ h => hb (g.pushD h) r)

theorem upTm (t : Tm) (k x ξ ρ) : val (t.liftAt k) ξ (insert k x ρ) = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => exact tagUp (.var i) k x ρ
  | _ => simp only [Tm.liftAt, val, ← insert_next, *]

theorem upTy (t : Tm) (k x ξ ρ) : val (t.liftTy k) (insert k x ξ) ρ = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => rfl
  | _ => simp only [Tm.liftTy,val,← insert_next,tagUp, *]

theorem subTm (t u : Tm) (k ξ ρ) :
    val (Tm.put k u t) ξ ρ = val t ξ (insert k (val u ξ ρ) ρ) := by
  induction t generalizing u k ξ ρ with
  | var i => simp only [Tm.put,val,Pure.Model.insert]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [Tm.put,val,hf,hx]
  | inst f a hf => simp only [Tm.put,val,hf]
  | lam a b hb =>
    simp only [Tm.put,val,hb,insert_next]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ρ, upTm])
  | gen b hb =>
    simp only [Tm.put,val,hb]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ξ, upTy])

theorem subTy (t : Tm) (u : Ty) (k ξ ρ) :
    val (t.putTy k u) ξ ρ = val t (insert k (tag u ξ) ξ) ρ := by
  induction t generalizing u k ξ ρ with
  | gen b hb =>
    simp only [Tm.putTy,val,hb,insert_next]
    exact congrArg absD (funext fun x => by rw [← insert_zero x ξ, tagUp])
  | _ => simp only [Tm.putTy,val,tagPut, *]

/-- No typing premise on the environment of the open equation. -/
theorem sound {t u} (e : Conv t u) {ξ ρ} (g : Valid ξ) (r : Valid ρ) :
    val t ξ ρ = val u ξ ρ := by
  induction e generalizing ξ ρ with
  | refl => rfl
  | symm _ ih => exact (ih g r).symm
  | trans _ _ ih ij => exact (ih g r).trans (ij g r)
  | app _ _ ih ij => simp only [val, ih g r, ij g r]
  | lam _ _ ih => exact absEq (fun _ h => ih g (r.pushD h))
  | gen _ ih => exact absEq (fun _ h => ih (g.pushD h) r)
  | inst a _ ih => exact congrArg (fun f => ap f (tag a ξ)) (ih g r)
  | beta a b u =>
    rw [subTm,insert_zero]
    exact eval (finVal b (fixed ξ) (change ρ)) (closedVal u g r)
  | betaTy b a =>
    rw [subTy,insert_zero]
    exact eval (finVal b (change ξ) (fixed ρ)) (closedTag a g)
  | eta a f =>
    simp only [val, ← insert_zero, upTm]
    exact eta (closedVal f g r)
  | etaTy f =>
    simp only [val, ← insert_zero, upTy]
    exact eta (closedVal f g r)

end F17.SelectorReader
