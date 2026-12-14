import FrontierResearch.AllPredicates.Sound

namespace F17.Layered.Refine
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

open Cofinal (total)
open FiniteSpecialisation

def meet (X Y : Can) : Can := ⟨fun x => X.holds x ∧ Y.holds x, X.base,Y.base⟩

variable {j : Nat} {π δ : Assignment} {r k l : D}

theorem reader (p : holds j (Joint.P a) π δ r) :
    low (Joint.P a) δ r := by
  intro i _ X x cx _
  exact p i total total (fun _ => rfl) x cx trivial trivial

theorem iter (p : low (Joint.K a) δ k) : holds j (Joint.K a) π δ k := by
  intro i X Y _ f cf _ pf v cv h q
  apply p i trivial (meet X Y) f cf _ v cv
  · intro z _ _ t ct _
    exact ⟨h z trivial total t ct trivial, q z total total (fun _ => rfl) t ct trivial trivial⟩
  intro z cz hz
  exact pf z cz hz.1 hz.2

theorem operation {S} (p : low (Joint.L a) (add S δ) l) :
    holds j (Joint.L a) (add total π) (add S δ) l := by
  intro v cv _ hv f cf _ hf
  apply p _ cv (reader hv) _ cf
  intro w cw hw
  exact hf _ cw (by intro i _ A b cb pb q cq pq; trivial) (iter hw)

end F17.Layered.Refine
