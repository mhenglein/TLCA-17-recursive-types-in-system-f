import FrontierResearch.PackageDepth.Body

/-! Specializing the open recursor law gives recovery on a free variable. Both levels of the mapped handler contract by η. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

namespace Body
open Tm
open F17.Stream (typeFree still subst)
open FiniteSpecialisation.Check (norm)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {n : Ty} {r c : Tm}

theorem specialize (hc : Has 0 [] c (.arr (D n) n))
    (hr : Has 0 [] r (Interaction.recursion n (D a))) (law : Algebra.Law n c r) :
    Conv (app (decode n r) (app c (var 0)))
      (app (app (app (inst (step n) n) (inst F17.ident n)) (decode n r)) (var 0)) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (D n)).symm.trans
    ((Conv.inst (D n) (Conv.gen law)).trans (Conv.betaTy _ (D n)))
  have u := Conv.replace (Conv.replace t (D n) (var 1)) (algebra n (D n)) (step n)
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,F17.ident] at u
  exact u

theorem inner (w h b : Ty) :
    Conv (gen (lam w (lam h (app (app (inst (var 2) a)
      (lam b (app (var 2) (var 0)))) (var 0))))) (var 0) := by
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta w (inst (var 0) a))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta h (app (inst (var 1) a) (var 0)))
  exact .lam _ (.app (.app .refl (.eta _ (var 1))) .refl)

theorem repack (u w h b : Ty) :
    Conv (gen (lam u (app (inst (var 1) a)
      (gen (lam w (lam h (app (app (inst (var 2) a)
        (lam b (app (var 2) (var 0)))) (var 0)))))))) (var 0) := by
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta u (inst (var 0) a))
  exact .lam _ (.app .refl (inner _ _ _))

theorem reduce (n : Ty) (k : Tm) :
    Conv (app (app (app (inst (step n) n) (inst F17.ident n)) k) (var 0)) (var 0) := by
  apply Conv.trans (norm 36 (app (app (app (inst (step n) n) (inst F17.ident n)) k) (var 0))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta ?_ (inst (var 0) a))
  exact .lam _ (.app .refl (.trans (.lam _ (.lam _ (.app .refl (repack _ _ _ _))))
    (NestedChoices.cancel _ _)))

theorem split (o : n.ok 0) (hc : Has 0 [] c (.arr (D n) n))
    (hr : Has 0 [] r (Interaction.recursion n (D a))) (law : Algebra.Law n c r) :
    Embeds 0 (F (box n)) n c (decode n r) := by
  rw [← closed o]
  exact ⟨okD o,o,hc,decoder o hr,(specialize hc hr law).trans (reduce _ _)⟩
end Body

end F17.PackageDepth
