import FrontierResearch.HiddenRefinement.Breach

namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Tags (absD eval constFin closedAbs finAp)
open Tags.Boundary (finId)
open Diagonal (grow)

def handler (t : Ty) :=
  Ty.all (.arr t (.arr (.arr a (.var 1)) (.arr (P a) (.var 1))))

def make (r : D) := absD fun _ => upTree (ap r bot)
def detect := absD fun _ => absD fun _ => absD make

theorem makeFin : Tags.Fin make := by
  intro x z
  exact Halving.packFin (constFin Fibre.hi)
    (fun y w => finAp (finAp finId (constFin _)) (constFin _) y (cod (cod w)))
    x (cod (cod z))

theorem dc : Closed detect := closedAbs (constFin _) fun _ _ =>
  closedAbs (constFin _) fun _ _ => closedAbs makeFin fun _ c =>
    closedAbs (constFin _) fun _ _ => upClosed (closedAp c _)

theorem applied (i) {t r p} (u : Closed t) (v : Closed r) (w : Closed p) :
    ap (ap (ap (ap detect (codes.get i)) t) r) p = upTree (ap r bot) := by
  rw [detect,eval (constFin _) (codes.valid i),eval (constFin _) u,eval makeFin v,make,
    eval (constFin _) w]

theorem dlive : detect ≠ bot := by
  intro h
  have k := applied 0 cb cb cb
  simp only [h,Tags.apBot] at k
  exact live _ k.symm

abbrev add (C : Can) := extendAt 0 C seed

theorem ordinary (d t) : low (handler t) (add (L d)) detect := by
  intro i _ X x cx _ r cr u p cp' _
  rw [applied i cx cr cp']
  exact upPass (u _ cb X.base)

theorem refined (d t) : refineAt (handler t) (add (L d)) (add (L d)) detect := by
  intro i X Y _ x cx _ _ r cr _ u p cp' _ _
  rw [applied i cx cr cp']
  exact upPass (u _ cb X.base Y.base)

theorem fails {d C} (p : breach d C) (t) :
    ¬ refineAt (handler t) (add (L d)) (add C) detect := by
  obtain ⟨y,c,l,u,v⟩ := p
  intro pass
  let r := absD (fun _ => y)
  have cr : Closed r := closedAbs (constFin _) (fun _ _ => c)
  have k := pass 0 Tags.tiny Tags.tiny (fun _ => rfl)
    bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _)
    r cr (fun _ cx _ => by unfold r; rw [eval (constFin _) cx]; exact l)
    (fun _ cx _ _ => by unfold r; rw [eval (constFin _) cx]; exact u)
    bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _)
  rw [applied _ cb cr cb,show ap r bot = y from eval (constFin _) cb] at k
  exact v k

end F17.HiddenRefinement
