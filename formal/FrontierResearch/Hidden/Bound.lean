import FrontierResearch.Hidden.Hide

namespace F17.Hidden
open Tm Pure.Model Positions F17.Stream
open Tags (ap bot cb closedAp closedVal)

variable {f : Ty} {j : Tm} (hj : Has 0 [] j (sectionTy f))
include hj

theorem noPredecessor {p} (t : Has 0 [] p (.arr (M f) (M f))) :
    ¬ Conv (app p (app (wrap f) (app (inst j (M f)) (var 0)))) (var 0) := by
  intro h
  have recover {x} (a : Closed x) :
      ap (Raw.value p) (ap (Raw.value (wrap f)) (inject j x)) = x := by
    have e := Tags.sound h Raw.valid (Raw.valid.pushD a)
    simp only [Tags.val,Raw.ignore t,Raw.ignore hj] at e
    exact e
  have w : Closed (Raw.value (wrap f)) := closedVal _ Raw.valid Raw.valid
  have a := run t base _ _ (closedAp w _) (closedAp w _) (hidden hj)
  rw [recover tipClosed,recover cb] at a
  exact different f a

theorem noDecoder {r d}
    (u : Embeds 0 (M f) (arg f) (inst j (M f)) r) :
    ¬ Embeds 0 (arg f) (M f) (wrap f) d := by
  intro e
  apply noPredecessor hj (compTyped e.target u.decode e.decode)
  apply Conv.trans (compApply u.decode.bound e.decode.bound _)
  exact (Conv.app .refl (e.atTerm _)).trans u.left

end F17.Hidden
