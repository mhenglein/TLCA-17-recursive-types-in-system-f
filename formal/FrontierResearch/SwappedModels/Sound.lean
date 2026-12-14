import FrontierResearch.SwappedModels.Meaning

namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

theorem tagUp (t : Ty) (k x ξ) : tag (t.liftAt k) (add k x ξ) = tag t ξ := by
  cases t with
  | var i =>
    simp only [Ty.liftAt,tag,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | _ => rfl

theorem tagPut (t u : Ty) (k ξ) : tag (Ty.put k u t) ξ = tag t (add k (tag u ξ) ξ) := by
  cases t with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,tag,add,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,tag,add]
      · simp [Ty.put,tag,add,h,e]
  | _ => rfl

theorem upTm (t : Tm) (k x ξ ρ) : val (t.liftAt k) ξ (add k x ρ) = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => exact tagUp (.var i) k x ρ
  | _ => simp only [Tm.liftAt, val, ← next, *]

theorem upTy (t : Tm) (k x ξ ρ) : val (t.liftTy k) (add k x ξ) ρ = val t ξ ρ := by
  induction t generalizing k ξ ρ with
  | var i => rfl
  | _ => simp only [Tm.liftTy,val,← next,tagUp, *]

theorem subTm (t u : Tm) (k ξ ρ) :
    val (Tm.put k u t) ξ ρ = val t ξ (add k (val u ξ ρ) ρ) := by
  induction t generalizing u k ξ ρ with
  | var i => simp only [Tm.put,val,add]; split <;> first | rfl | (split <;> rfl)
  | app f x hf hx => simp only [Tm.put,val,hf,hx]
  | inst f a hf => simp only [Tm.put,val,hf]
  | lam a b hb =>
    simp only [Tm.put,val,hb,next]
    exact congrArg abstractR (funext fun x => by rw [upTm])
  | gen b hb =>
    simp only [Tm.put,val,hb]
    exact congrArg abstractR (funext fun x => by rw [upTy])

theorem subTy (t : Tm) (u : Ty) (k ξ ρ) :
    val (t.putTy k u) ξ ρ = val t (add k (tag u ξ) ξ) ρ := by
  induction t generalizing u k ξ ρ with
  | gen b hb =>
    simp only [Tm.putTy,val,hb,next]
    exact congrArg abstractR (funext fun x => by rw [tagUp])
  | _ => simp only [Tm.putTy,val,tagPut, *]


theorem validTag (t : Ty) {ξ} (h : good ξ) : valid (tag t ξ) := by
  cases t with
  | var i => exact h i
  | _ => exact vz

theorem sound {t u} (e : Conv t u) {ξ ρ} (g : good ξ) (r : good ρ) :
    val t ξ ρ = val u ξ ρ := by
  induction e generalizing ξ ρ with
  | refl => rfl
  | symm _ ih => exact (ih g r).symm
  | trans _ _ ih ij => exact (ih g r).trans (ij g r)
  | app _ _ ih ij => simp only [val, ih g r, ij g r]
  | lam _ _ ih => exact abstractEq (fun _ h => ih g (r.ext h))
  | gen _ ih => exact abstractEq (fun _ h => ih (g.ext h) r)
  | inst a _ ih => exact congrArg (fun f => act f (tag a ξ)) (ih g r)
  | beta a b u => exact (lam a b ξ ρ (validVal u g r)).trans (subTm _ _ _ _ _).symm
  | betaTy b a => exact (gen b ξ ρ (validTag a g)).trans (subTy _ _ _ _ _).symm
  | eta a f =>
    simp only [val,front,upTm]
    exact etaR (validVal f g r)
  | etaTy f =>
    simp only [val,front,upTy]
    exact etaR (validVal f g r)

end F17.SwappedModels
