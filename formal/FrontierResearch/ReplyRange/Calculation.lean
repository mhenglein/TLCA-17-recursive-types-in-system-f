import FrontierResearch.ReplyRange.Terms

/-! These equations quantify over closed graph values, with no typing premise. -/
namespace F17.ReplyRange
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin finAp eval absEq eta
  closedVal finVal fixed change extendAt)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (low name add seed large)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tags (val)
theorem arg (T m ξ ρ) {x} (cx : Closed x) :
    ap (val (.lam T m) ξ ρ) x = val m ξ (push x ρ) :=
  eval (finVal _ (fixed _) (change _)) cx

theorem shift (m ξ ρ x) : val (wk m) ξ (push x ρ) = val m ξ ρ := by
  rw [wk,← insert_zero,Tags.upTm]

theorem constVal (m ξ ρ) : val (c m) ξ ρ = const (const (val m ξ ρ)) := by
  rw [c,val]
  apply absEq; intro i _
  rw [val]
  apply absEq; intro y _
  rw [shift,← insert_zero,Tags.upTy]

theorem pointwise {x y} (cx : Closed x) (cy : Closed y)
    (e : ∀ b, Closed b → ap x b = ap y b) : x = y :=
  Eq.trans (eta cx).symm ((absEq e).trans (eta cy))

theorem getAt {ξ ρ} (g : Valid ξ) (r : Valid ρ) (J u v j y x)
    (hu : val u ξ ρ = atZero) (hv : val v ξ ρ = lift) (hj : val j ξ ρ = op) :
    val (get J u v j y x) ξ ρ = ap (val y ξ ρ) (val x ξ ρ) := by
  rw [get,val,hu,az (closedVal _ g r),val,val,hj,
    compute (closedVal _ g r) (closedVal _ g r) cb,build,
    arg _ _ _ _ (ci (cc cb)),shift,constVal,kc cb,kc cb,val,hv,lc (closedVal _ g r),kc cb]

theorem iterAt {y i v w} (a : Closed i) (b : Closed v) (c : Closed w) :
    ap (ap (ap (iter y) i) v) w = y := by
  rw [iter,kc a,kc b,kc c]

theorem tabAt {ξ ρ} (g : Valid ξ) (r : Valid ρ) (J u v j o t)
    (hu : val u ξ ρ = atZero) (hv : val v ξ ρ = lift) (hj : val j ξ ρ = op) :
    val (tab J u v j o t) ξ ρ = val t ξ ρ := by
  apply pointwise (closedVal _ g r) (closedVal _ g r)
  intro x cx
  have cI := ci (cc cx)
  have s := r.pushD cI
  rw [tab,val,val,hj,compute (closedVal _ g r) (closedVal _ g r) cx,build,
    arg _ _ _ _ cI,val,shift,hv,lc (closedVal _ g s),
    kc (closedAp (closedAp (closedAp (closedVal _ g r) _) _) _),
    val,shift,val,shift,hu,az (closedVal _ g s)]
  have hd := Tags.closedTag J g
  rw [val,val,val,val]
  change ap (val t ξ ρ) (ap (ap (ap (ap (iter (const x)) (Tags.tag J ξ))
    (val (.lam J (.var 0)) ξ (push (iter (const x)) ρ)))
    (val (wk (c (.app v o))) ξ (push (iter (const x)) ρ))) bot) = _
  rw [iterAt hd (closedVal _ g s) (closedVal _ g s),kc cb]

theorem moveAt {ξ ρ} (g : Valid ξ) (r : Valid ρ) (I J A u v l u' v' l' o)
    (hu : val u ξ ρ = atZero) (hv : val v ξ ρ = lift) (hl : val l ξ ρ = op)
    (hu' : val u' ξ ρ = atZero) (hv' : val v' ξ ρ = lift) (hl' : val l' ξ ρ = op) :
    val (move I J A u v l u' v' l' o) ξ ρ = Joins.identity := by
  rw [move,val]
  apply absEq
  intro y cy
  have s := r.pushD cy
  rw [tabAt g s _ _ _ _ _ _ ((shift ..).trans hu') ((shift ..).trans hv') ((shift ..).trans hl')]
  apply pointwise (closedVal _ g s) cy
  intro x cx
  rw [arg _ _ _ _ cx,getAt g (s.pushD cx) _ _ _ _ _ _
    (by rw [shift,shift,hu]) (by rw [shift,shift,hv]) (by rw [shift,shift,hl])]
  rfl

end F17.ReplyRange
