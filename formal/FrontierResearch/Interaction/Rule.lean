import FrontierResearch.Interaction.Miss
import FrontierResearch.Algebra.Typing
import FrontierResearch.Tower.Control

/-! The fresh result type, step and input of the source law.
Substitute twice under one fresh input after fixing the result. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott

structure Rule (n : Ty) (c r : Tm) : Prop where
  good : n.ok 0
  code : Has 0 [] c (.arr (G n) n)
  recursor : Has 0 [] r (recTy n)
  law : Algebra.Law n c r

variable {n c r} (v : Rule n c r)
include v

theorem sides :
    let Γ := [G n,alg n (.var 0)]
    Has 1 Γ (app (Algebra.foldAt r) (app (Algebra.under c) (var 0))) (.var 0) ∧
    Has 1 Γ (app (app (app (inst (var 1) (n.liftAt 0)) (inst ident (n.liftAt 0)))
      (Algebra.foldAt r)) (var 0)) (.var 0) := by
  let Γ := [G n,alg n (.var 0)]
  have u := v.good
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have j : Has 1 Γ (inst ident n) (.arr n n) := .inst (b := .arr (.var 0) (.var 0))
    ((more Tower.Option.ii).append _) (larger u)
  have k : Has 1 Γ (var 1) (alg n (.var 0)) := .var rfl
  have p := Has.inst ((more v.recursor).append Γ) y
  rw [specialize] at p
  have a : Has 1 Γ (Algebra.foldAt r) (.arr n (.var 0)) := by
    simp only [Algebra.foldAt,Algebra.under,(typeFree v.recursor).1,still v.recursor]
    exact .app p k
  have h := Has.inst k (larger u)
  simp only [Ty.put,Ty.cancel,Tower.Option.replacement] at h
  simp only [Algebra.under,(typeFree v.code).1,still v.code,liftClosed u]
  exact ⟨.app a (.app ((more v.code).append Γ) (.var rfl)),
    .app (.app (.app h j) a) (.var rfl)⟩

theorem specializeAt {k y} (_a : Has 0 [] k (alg n y)) :
    let f := app (inst r y) k
    Conv (app f (app c (var 0)))
      (app (app (app (inst k n) (inst ident n)) f) (var 0)) := by
  have e := v.law
  unfold Algebra.Law at e
  have t := (Conv.betaTy _ y).symm.trans ((Conv.inst y (Conv.gen e)).trans (Conv.betaTy _ y))
  have u := Conv.replace (Conv.replace t (G n) (var 1)) (alg n y) k
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree v.code).1,(typeFree v.code).2,(typeFree v.recursor).1,(typeFree v.recursor).2,
    still v.code,still v.recursor,subst v.code,subst v.recursor,ident] at u
  exact u

theorem one : Scott.Rule n c r :=
  ⟨v.good,v.code,v.recursor,specializeAt v (stepTyped v.good)⟩

theorem split : Embeds 0 (G n) n c (decode n r) := embedding (one v)

theorem nonempty : Tags.ap (Raw.value c) Tags.bot ≠ Tags.bot :=
  live (f := Hidden.g) v.recursor v.law

end F17.Interaction
