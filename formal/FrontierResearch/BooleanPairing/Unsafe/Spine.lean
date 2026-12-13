import FrontierResearch.BooleanPairing.Unsafe.Constructor

namespace F17.BooleanPairing.Unsafe
open Tm Pure.Model Diagonal

/-- A sequence of arbitrary type and term applications headed by m. -/
inductive Spine (m : Tm) : Tm → Prop where
  | here : Spine m m
  | term {x} (h : Spine m x) (y : Tm) : Spine m (app x y)
  | typeArg {x} (h : Spine m x) (a : Ty) : Spine m (inst x a)

theorem Spine.bottom {m x ξ ρ} (p : Spine m x) (e : val m ξ ρ = Tags.bot) :
    val x ξ ρ = Tags.bot := by
  induction p with
  | here => exact e
  | term _ _ ih | typeArg _ _ ih => rw [val,ih,Tags.apBot]

theorem startLam (n a u) :
    start n (lam a u) = val u (coded (base n)) (push Tags.bot Stream.Raw.empty) := by
  unfold start raw
  rw [val,Tags.eval (finVal _ (Tags.fixed _) (Tags.change _)) Tags.cb]

end F17.BooleanPairing.Unsafe
