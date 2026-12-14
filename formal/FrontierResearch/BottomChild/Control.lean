import FrontierResearch.BottomChild.Observation

namespace F17.Layered.BottomChild.Local
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt
  closedVal)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open ReplyRange (const cc kc finConst arg)
open Request (ctor)
open Tm

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Fibre (hi)
open Tags (val)
open ReplyRange (tags)
open Paired (Silent)

theorem inspectAt {h} (g : Valid (env h)) :
    inspect (Tags.val localId tags (env h)) = h := by
  have v := ReplyRange.good.g.pushD (show Closed hi from cp _)
  have r := g.pushD cb
  rw [inspect,localId,Tags.val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _))
    (show Closed hi from cp _),arg _ _ _ _ cb,Tags.val,Tags.val,Tags.val]
  change ap (ap child hi) _ = h
  rw [hit,useInner,eval uf (closedVal _ v r),handler,arg _ _ _ _ ic,
    FiniteSpecialisation.Joint.call,Tags.val,Tags.val,Tags.val,Tags.val,Tags.val]
  have w := r.pushD ic
  change ap (ap (ap (ap (probe id) bot) _) _) _ = h
  rw [pick ifin cb (closedVal _ v w) (closedVal _ v w) (closedVal _ v w),
    arg _ _ _ _ cb]
  rfl

theorem evaluate {h} (g : Valid (env h)) :
    ap (Tags.val reply tags (env h)) outer = h := by
  have v := ReplyRange.good.g
  have r := g.pushD oc
  rw [reply,arg _ _ _ _ oc,FiniteSpecialisation.Joint.call,
    Tags.val,Tags.val,Tags.val,Tags.val,Tags.val]
  change ap (ap (ap (ap (probe inspect) bot) _) _) _ = h
  rw [pick ofin cb (closedVal _ v r) (closedVal _ v r) (closedVal _ v r),
    snd,arg _ _ _ _ cb,← insert_zero,Tags.upTm,← insert_zero,Tags.upTm]
  exact inspectAt g

abbrev assignment := add (name a) (add (name a) (add (name a) (add (name a) seed)))
theorem original : Good assignment ΓD tags (env Layered.read) := good readClosed (readPass _ _)
theorem changed : Good assignment ΓD tags (env bot) := good cb (Tags.basic _ _ _ _)

theorem different : Tags.val reply tags (env Layered.read) ≠ Tags.val reply tags (env bot) := by
  intro eq
  have r := evaluate original.r
  rw [eq,evaluate changed.r] at r
  exact readLive r.symm

theorem outside :
    ¬ ∃ u, Conv reply u ∧ Has 4 ΓD u (H a) ∧ Paired.Guard.covered 9 4 10 0 u = true := by
  rintro ⟨u,e,_,guard⟩
  apply different
  rw [Tags.sound e original.g original.r,Tags.sound e changed.g changed.r]
  have legal : Paired.Guard.Tagged 0 tags := by
    intro i _
    obtain ⟨j,_,h⟩ := original.l i
    exact ⟨j,h⟩
  apply Paired.Guard.unchanged guard legal rfl silent _ (by decide) (by decide)
  intro i ne
  simp only [env,if_neg ne]

end F17.Layered.BottomChild.Local
