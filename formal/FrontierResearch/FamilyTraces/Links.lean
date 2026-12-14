import FrontierResearch.FamilyTraces.Obstruction
import FrontierResearch.FamilyTraces.Untyped

/-! The very same storage map commutes with every relabeling, including maps that erase demands. At its image the raw table is exact. -/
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

open TraceRelabeling (Link image imageNil imageOne imageAdd)
variable {V : Web}

def agrees (m : Link W V) (d : W.D → Bag W.D) (f : V.D → Bag V.D) :=
  ∀ p, image m.term (d p) = f (m.term p)

theorem baseMap (m : Link W V) : agrees m (initial W) (initial V) := by
  intro p
  simp only [initial,ask,imageOne,m.arrow]

theorem leftMap {m : Link W V} {d f} (u : agrees m d f) :
    agrees m (left W d) (left V f) := by
  intro p
  rw [← W.tm.eta p,m.arrow,left,left,Slot.left,Slot.left]
  obtain ⟨l,h⟩ := listRep (W.tm.arg p)
  rw [← h]
  clear h
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [← consB,flatAdd,flatOne,imageAdd,imageAdd,imageOne,flatAdd,flatOne,u,ih]

theorem rightMap {m : Link W V} {d f} (u : agrees m d f) :
    agrees m (right W d) (right V f) := by
  intro p
  rw [← W.tm.eta p,m.arrow,right,right,Slot.right,Slot.right,u]

theorem bodyMap {m : Link W V} {d f} (u : agrees m d f) :
    agrees m (body W d) (body V f) := by
  intro p
  rw [← W.ty.eta p,m.poly,body,body,Slot.right,Slot.right,u]

theorem natural (m : Link W V) (p) : m.term (store W p) = store V (m.term p) := by
  have v : agrees m (aux W) (aux V) := bodyMap (leftMap (bodyMap (leftMap (rightMap
    (bodyMap (leftMap (leftMap (baseMap m))))))))
  rw [store,TraceRelabeling.mapEnd,store,requests,requests,imageAdd,baseMap m,v]

theorem law (W : Web) (x) : ExactResources.step W dec (ExactResources.step W enc x) = x := by
  let ξ := empty W.L (Bag W.D)
  let ρ := empty W.D (Bag W.D)
  have p := ExactResources.sound W ξ (front x ρ) (rawLeft (var 0))
  have v (t) (k : bound 0 t) : val W t ξ (front x ρ) = raw W t :=
    ExactResources.independent W k (by simp)
  rw [val,val,val,v _ termClosed.2,v _ termClosed.1] at p
  exact p

theorem only (W : Web) (p r) : table W enc (store W p) r ↔ r = single p := by
  constructor
  · intro v
    have a : ExactResources.step W dec (table W enc) p r :=
      ⟨_,0,r,decTable W p,(oneSupply _ _ _).mpr v,zeroAdd _⟩
    rw [← ExactResources.query,law] at a
    exact a
  rintro rfl
  exact encTable _ _

theorem exactAt (W : Web) (p x r) :
    ExactResources.step W enc x (store W p) r ↔ x p r := by
  constructor
  · rintro ⟨l,i,j,b,g,h⟩
    have z := ExactResources.zeroCost W b
    subst i
    have y := (only W p l).mp b
    subst l
    rw [zeroAdd] at h
    subst j
    exact (oneSupply _ _ _).mp g
  exact fun u => ⟨_,0,r,encTable W p,(oneSupply _ _ _).mpr u,zeroAdd _⟩

end Raw

end F17.FamilyTraces
