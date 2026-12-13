import FrontierResearch.Hidden.Example

/-! At this carrier, requiring ordinary instantiation and application
to serve as the iterator fixes the constructor up to beta eta. -/
namespace F17.Hidden
open Tm F17.Stream

/-- Work below a fresh type A in the context [k:step f, p:arg f].
The left side applies C p at A to k. The right side supplies k
the recursive function on the same argument and the original p. -/
def canonical (f : Ty) (c : Tm) :=
  Conv (app (inst (app c (var 1)) (.var 0)) (var 0))
    (app (app (inst (var 0) (M f)) (recFn f)) (var 1))

theorem determined {f c} (t : Has 0 [] c (.arr (arg f) (M f))) (law : canonical f c) :
    Conv c (wrap f) := by
  apply Conv.trans (Conv.eta (arg f) c).symm
  rw [still t]
  apply Conv.lam
  apply Conv.trans (Conv.etaTy (app c (var 0))).symm
  simp only [Tm.liftTy,(typeFree t).1]
  apply Conv.gen
  apply Conv.trans (Conv.eta (step f) (inst (app c (var 0)) (.var 0))).symm
  simp [Tm.liftAt,still t]
  exact .lam _ law

theorem permitted {f} (v : Ty.ok 1 f) : canonical f (wrap f) := by
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [recFn,Tm.put,Tm.liftAt,Tm.liftTy,Tm.putTy,Ty.put,putClosed (good v)]
  exact .refl

theorem conflict {f j r c d} (u : Has 0 [] j (sectionTy f))
    (w : Embeds 0 (M f) (arg f) (inst j (M f)) r)
    (v : Ty.ok 1 f) (h : canonical f c) :
    ¬ Embeds 0 (arg f) (M f) c d := by
  intro e
  apply noDecoder u w (d := d)
  exact ⟨e.source,e.target,wrapHas v,e.decode,
    (Conv.app .refl (.app (determined e.code h).symm .refl)).trans e.left⟩

theorem changed {c r} (h : Scott.Rule (M g) c r) : ¬ canonical g c :=
  fun law => conflict rightHas rightSplit gOk law (Scott.embedding h)

end F17.Hidden
