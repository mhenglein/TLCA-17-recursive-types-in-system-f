import FrontierResearch.Interaction.Read

/-! A typed predecessor after one step returns p[N] z u.
The two arguments p and u remain arbitrary in the raw comparison. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott F17.Tower F17.Tower.Option

def layer (n) := app (lift mapG n n (var 1)) (var 0)

variable {n c d} (q : Embeds 0 (G n) n c d)
include q

theorem project :
    Conv (app (pred n c d) (app c (layer n)))
      (app (app (inst (var 0) n) (zero n c)) (var 1)) := by
  apply Conv.trans (predAt q _)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (q.atTerm _)) .refl) .refl)
  unfold layer lift
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _
    (Conv.app (Conv.app (Conv.inst _ (Conv.betaTy _ _)) .refl) .refl)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _
    (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _
    (Conv.app (Conv.beta _ _ _) .refl)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  simp [put,putTy,Ty.put,Tm.liftAt,Tm.liftTy,liftClosed q.target,putClosed (larger q.target)]
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [put,putTy,Ty.put,Tm.liftAt,putClosed q.target]
  apply Conv.app .refl
  apply Conv.trans _ (Conv.eta n (var 1))
  exact .lam _ (Conv.beta _ _ _)

open Pure.Model Tags
open Axes (act)

def runStep (n c u p) := ap (ap (ap (Raw.value (algebra n c)) bot) u) p

omit q in
theorem tag0 (t) : tag t Raw.empty = bot := by cases t <;> rfl

theorem acts {u p} (w : Closed u) (v : Closed p) :
    runStep n c u p =
      act c (val (layer n) Raw.empty (push p (push u Raw.empty))) := by
  have e := sound (applyAlg (a := n) q.target q.code (var 1) (var 0))
    Raw.valid ((Raw.valid.pushD w).pushD v)
  simp only [val,Raw.ignore q.code,Raw.ignore (algHas q.target q.code),tag0] at e
  exact e

theorem recovers {u p} (w : Closed u) (v : Closed p) :
    act (pred n c d) (runStep n c u p) =
      ap (ap (ap p bot) (Raw.value (zero n c))) u := by
  rw [acts q w v]
  have e := sound (project q) Raw.valid ((Raw.valid.pushD w).pushD v)
  simp only [val,Raw.ignore q.code,Raw.ignore (predTyped q),Raw.ignore (zeroHas q),tag0] at e
  exact e

end F17.Interaction
