import FrontierResearch.FamilyTraces.Reuse
import FrontierResearch.ChoiceUnions.Church

/-! The hand-built injection cannot be realized even by one typed encoder at the Church carrier. A single two-label token suffices. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open ExactResources (push shift unroll liftV fresh freshCost zeroSupply oneSupply addSupply
  listRep consB gather)
open ExactResources.Cost
open TraceRelabeling (ask skip require nextNode endAt flat flatOne flatAdd flatNil Jty)
open Tm
namespace Raw
variable {W : Web} {S : Type} [Cost S] {F H : Value W.D S} {D : W.D → Bag W.D}

open FiniteSpecialisation.Relative (T)
open TraceRelabeling (Y atOnly hidden)
open ExactResources (interp init)

def sample (W : Web) (k i : W.L) (z : W.D) :=
  nextNode W (single k) (single k) z z (TraceRelabeling.start W (single i) z)

theorem one (W : Web) (k i z) :
    store W (sample W k i z) = endAt W (initial W (sample W k i z)) (sample W k i z) := by
  simp only [store,requests,aux,body,left,right,sample,nextNode,TraceRelabeling.start,
    require,ask,skip,Slot.left,Slot.right,flatOne,flatNil,addZero]

theorem source {k i : W.L} (d : i ≠ k) (z) :
    interp (atOnly W k) (T Jty) (init W) (sample W k i z) := by
  intro L P h f
  simp only [sample,nextNode,require,Slot.left,fitsOne] at f
  rw [sample,nextNode,require,Slot.right,interp]
  simp only [ask,Slot.left,Slot.right,fitsOne]
  intro a
  have b := a L P h (by rw [require,Slot.left,fitsOne];exact f)
  simp only [require,Slot.right,skip,interp,Slot.left,Slot.right,fitsOne,fitsEmpty,
    true_implies] at b
  exact b (hidden d _ _ _)

theorem target (W : Web) (k i : W.L) (z) :
    ¬interp (atOnly W k) Jty (init W) (store W (sample W k i z)) := by
  rw [one]
  intro h
  have b := h _ _ ((atOnly W k).all (nothing W.D))
    (by rw [endAt,Slot.left];exact fitsEmpty _)
  rw [endAt,Slot.right,interp] at b
  simp only [initial,ask,Slot.left,Slot.right,fitsOne,interp] at b
  apply b
  intro v
  have g := v (fun a => a = k) (nothing W.D) (.inr ⟨rfl,rfl⟩)
    (by rw [sample,nextNode,require,Slot.left,fitsOne])
  simp only [sample,nextNode,require,ask,skip,Slot.left,Slot.right,interp,RAlg,fitsOne,
    fitsEmpty,true_implies] at g
  exact g (fun _ _ _ _ a => False.elim a)

theorem noEntry {k i : W.L} (d : i ≠ k) (z) {e} (h : Has 0 [] e (.arr (T Jty) Jty)) :
    ¬table W e (store W (sample W k i z)) (single (sample W k i z)) :=
  fun b => target W k i z (ExactResources.transfer W h _ b ((fitsOne _ _).mpr (source d z)))

end Raw

end F17.FamilyTraces
