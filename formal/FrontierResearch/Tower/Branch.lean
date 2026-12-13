import FrontierResearch.Tower.Option
import FrontierResearch.Scott.Control
import FrontierResearch.Lattice.Selection

/-! Test the specific node on a right injection of a free child. -/
namespace F17.Tower.Option
open Tm F17.Stream F17.Scott

def right := lam (.var 0) (gen (lam (.var 0) (lam (.arr (.var 1) (.var 0))
  (app (var 0) (var 2)))))
def runChild := app (app (inst (var 2) (.var 0)) (var 1)) (var 0)
def branch (r : Ty) :=
  gen (lam (.arr r (.var 0)) (lam (Tower.alg action (.var 0))
    (app (var 0) (app right runChild))))

theorem rightNode {r : Ty} (v : Ty.ok 0 r) :
    Conv (app (node action r) (app (inSucc (U action r)) (var 0))) (branch r) := by
  have w := okU action v
  have h := succTyped w
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.liftAt,Tm.liftTy,still h,(typeFree h).1,Action.map,lift,
    subst (show Has 0 [] action.term _ from poly),fold]
  apply Conv.gen
  apply Conv.lam
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.betaTy _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Ty.put,Ty.liftAt,Tm.liftAt,Tm.liftTy,
    liftClosed w,putClosed (larger w),still h,(typeFree h).1]
  apply Conv.trans _ (Conv.beta _ _ _).symm
  apply Conv.gen
  apply Conv.lam
  apply Conv.lam
  apply Conv.trans (onSucc _ _ _ _ _)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.liftAt,Tm.liftTy,runChild]
  exact .app .refl (Conv.beta _ _ _)

open Pure.Model
open Positions (big bigAp)
open Tags (bot cb cp ap point token val)

/-- The third argument must already be greatest to see this value. -/
def marker := point (token 2)
theorem markerClosed : Closed marker := cp _
theorem markerLive : marker ≠ bot :=
  fun e => show bot (token 2) from e ▸ (show marker (token 2) from Ent.refl)

theorem blind {i l a} (u : Closed i) (v : Closed l) (w : Closed a) (k : D → D) :
    ap a (k (ap (ap (ap marker i) l) a)) = ap a (k (ap (ap (ap bot i) l) a)) := by
  by_cases e : a .ground
  · have h : a = big := funext fun b => propext
      ⟨fun _ => trivial,fun _ => w (Square.greatest b) e⟩
    rw [h,bigAp,bigAp]
  · have m : ¬ Fits a [.ground] := fun t => e (t _ (by simp))
    simp only [marker,token,Tags.supply [] _ u (by simp [Fits]),Tags.supply [] _ v (by simp [Fits]),
      Tags.miss _ _ w m,Tags.apBot]

theorem sameOutput (r) :
    val (branch r) Raw.empty (push marker Raw.empty) =
      val (branch r) Raw.empty (push bot Raw.empty) := by
  simp only [branch,runChild,val]
  apply Tags.absEq
  intro i u
  apply Tags.absEq
  intro l v
  apply Tags.absEq
  intro a w
  exact blind u v w (ap (val right Raw.empty Raw.empty))

/-- This constructor cannot be repaired by changing the decoder. -/
theorem noDecoder {r d} (v : Ty.ok 0 r) :
    ¬ Embeds 0 (G (U action r)) (U action r) (node action r) d := by
  intro e
  let t := U action r
  let j := unitFn t
  let z := app (node action r) (inZero t)
  have zh : Has 0 [] z t := .app (nodeHas action v) (zeroTyped (okU action v))
  have q := Conv.app (Conv.app (Conv.inst t (Conv.app (Conv.refl (x := d))
    (rightNode v).symm)) (Conv.refl (x := z))) (Conv.refl (x := j))
  have h : Conv (app (app (inst (app d (branch r)) t) z) j) (var 0) :=
    q.trans ((Conv.app (Conv.app (Conv.inst t (e.atTerm (app (inSucc t) (var 0))))
      .refl) .refl).trans ((onSucc t t z j 0).trans (Conv.beta t (var 0) (var 0))))
  have test {x} (hx : Closed x) := Tags.sound h Raw.valid (Raw.valid.pushD hx)
  have a := test markerClosed
  have b := test cb
  simp only [val,Raw.ignore e.decode,Raw.ignore zh,push] at a b
  rw [sameOutput r] at a
  exact markerLive (a.symm.trans b)

end F17.Tower.Option
