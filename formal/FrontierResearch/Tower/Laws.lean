import FrontierResearch.Tower.State

namespace F17.Tower.Seed
open Tm F17.Stream

variable {F : Action} (s : Seed F)

theorem rebuildLeaf (y) :
    Conv (app s.rebuild (app (leaf F s.ty) y)) (app (leaf F s.ty) y) := by
  apply Conv.trans (compApply s.firstHas.bound s.viewHas.bound _)
  apply Conv.trans (Conv.app .refl (atLeaf s.initHas s.stepHas y))
  apply Conv.trans (Conv.app .refl (Conv.beta _ _ _))
  have h := leafHas F s.good
  simp [Tower.mk,Tm.put,subst (makeHas s.valid s.nextOk),subst h,
    subst (F.mapped s.good s.valid h),subst s.start]
  exact leftPair _ _ _ _

theorem viewNode (y) :
    Conv (app s.view (app (node F s.ty) y))
      (Tower.mk s.whole s.outer (app (node F s.ty) (app (F.map s.whole s.whole s.rebuild) y))
        (app (F.map s.whole s.whole s.rebuild) y)) := by
  apply Conv.trans (atNode s.good s.initHas s.stepHas y)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tower.mk,Tm.put,subst (makeHas s.valid s.nextOk),subst (nodeHas F s.good),
    subst s.projectHas]
  have h := F.compose s.valid s.bothOk s.valid s.viewHas s.firstHas y
  exact .app (.app .refl (.app .refl h)) h

theorem rebuildNode (y) :
    Conv (app s.rebuild (app (node F s.ty) y))
      (app (node F s.ty) (app (F.map s.whole s.whole s.rebuild) y)) :=
  (compApply s.firstHas.bound s.viewHas.bound _).trans
    ((Conv.app .refl (s.viewNode y)).trans (leftPair _ _ _ _))

theorem outNode (y) :
    Conv (app s.out (app (node F s.ty) y)) (app (F.map s.whole s.whole s.rebuild) y) :=
  (compApply s.secondHas.bound s.viewHas.bound _).trans
    ((Conv.app .refl (s.viewNode y)).trans (rightPair _ _ _ _))

end F17.Tower.Seed
