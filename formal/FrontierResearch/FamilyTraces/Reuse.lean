import FrontierResearch.FamilyTraces.Copy
import FrontierResearch.FamilyTraces.Uniform

/-! The same three syntax paths work at the Church carrier for every stack and every row of this raw injection. -/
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

theorem inj (W : Web) : Function.Injective (store W) := by
  intro p q h
  have g := congrArg (fun a => W.tm.result (W.ty.result a)) h
  simpa only [store,endAt,Slot.right] using g

def inBag (W : Web) (p q : W.D) := member (ask W p p) (W.tm.arg (W.ty.result q))

theorem here (W : Web) (p) : inBag W p (store W p) := by
  simp only [inBag,store,endAt,Slot.right,Slot.left,requests,initial]
  obtain ⟨l,k⟩ := listRep (aux W p)
  rw [← k,consB]
  exact ⟨_,rfl,List.mem_cons_self⟩

theorem inheritOne {p q : W.D} (h : inBag W p q) (k u x y) :
    inBag W p (store W (nextNode W k u x y q)) := by
  rw [inBag,store,endAt,Slot.right,Slot.left,requests]
  simp only [aux,body,left,right,nextNode,require,ask,skip,Slot.left,Slot.right,flatOne]
  obtain ⟨l,e,a⟩ := h
  obtain ⟨m,n,g⟩ := List.append_of_mem a
  rw [← e,g,← ExactResources.appendB,flatAdd,← consB,flatAdd,flatOne,left,ask,Slot.left,flatOne]
  obtain ⟨r,b⟩ := listRep (flat (left W (initial W)) (ExactResources.bag m))
  obtain ⟨s,c⟩ := listRep (flat (left W (initial W)) (ExactResources.bag n))
  rw [← b,← c,initial,initial,consB,ExactResources.appendB,consB]
  exact ⟨_,rfl, List.mem_cons_of_mem _ (List.mem_append.mpr (.inr List.mem_cons_self))⟩

theorem stored (p : Terms w) (l : List (Row w)) (s) (a : s ∈ l) :
    ∃ r : Terms w, ∀ i, inBag (w i) (layer s r i) (stack w (fun i => store (w i)) p l i) := by
  induction l with
  | nil => simp at a
  | cons v l ih =>
    rcases List.mem_cons.mp a with rfl|e
    · exact ⟨stack w (fun i => store (w i)) p l,fun i => here _ _⟩
    obtain ⟨r,h⟩ := ih e
    exact ⟨r,fun i => inheritOne (h i) _ _ _ _⟩

theorem samePath (p : Terms w) (l : List (Row w)) (s) (a : s ∈ l) :
    paired w s.k s.x s.y Jty (stack w (fun i => store (w i)) p l) := by
  obtain ⟨r,h⟩ := stored p l s a
  let z := layer s r
  apply Site.body
  apply Site.arg (q := fun i => ask (w i) (z i) (z i)) h
  apply Site.arg (q := z)
  · intro i
    simp only [ask,Slot.left,atOne]
  apply Site.found
  · intro i
    simp only [z,layer,nextNode,require,Slot.left,fitsOne,pin]
    exact ⟨ExactResources.singleNe _,trivial⟩
  constructor
  · let j : Terms w := fun i => require (w i) (single (s.u i))
      (ask (w i) (skip (w i) (r i)) (skip (w i) (skip (w i) (s.x i))))
    apply Visit.arg (q := j)
    · intro i
      simp only [j,z,types,layer,nextNode,require,ask,Slot.right,Slot.left,atOne]
    apply Visit.body
    apply Visit.ret
    apply Visit.ret
    apply Visit.ret
    rw [show terms w (terms w (terms w (types w j))) = s.x from funext fun i => by
      simp only [terms,types,j,ask,skip,require,Slot.right]]
    exact .hit
  apply Visit.ret
  rw [show terms w (types w z) = s.y from funext fun i => by
    simp only [z,terms,types,layer,nextNode,require,ask,Slot.right]]
  exact .hit

end Raw

end F17.FamilyTraces
