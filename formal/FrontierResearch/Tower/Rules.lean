import FrontierResearch.Tower.Fold

namespace F17.Tower
open Tm F17.Stream F17.Packing

variable {F : Action} {r x : Ty} {l a : Tm}

theorem runFold (p : Has 0 [] l (.arr r x)) (q : Has 0 [] a (alg F x)) (y) :
    Conv (app (fold F r x l a) y) (app (app (inst y x) l) a) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst p,subst q]
  exact .refl

theorem atLeaf (p : Has 0 [] l (.arr r x)) (q : Has 0 [] a (alg F x)) (y) :
    Conv (app (fold F r x l a) (app (leaf F r) y)) (app l y) := by
  apply Conv.trans (runFold p q _)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,still p,subst p]
  simp [← apart]
  exact .refl

theorem atNode (v : Ty.ok 0 r) (p : Has 0 [] l (.arr r x))
    (q : Has 0 [] a (alg F x)) (y) :
    Conv (app (fold F r x l a) (app (node F r) y))
      (app a (app (F.map (U F r) x (fold F r x l a)) y)) := by
  apply Conv.trans (runFold p q _)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  obtain ⟨_,m⟩ := F.closed
  simp [Tm.put,Tm.putTy,still p,still q,subst p,subst m,putClosed (okU F v),
    (typeFree m).2,Action.map,lift,fold,Ty.put]
  simp [← apart]
  exact .refl

end F17.Tower
