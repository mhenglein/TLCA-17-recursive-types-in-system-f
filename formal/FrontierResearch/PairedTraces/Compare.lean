import FrontierResearch.PairedTraces.Fields

/-! Both request positions are compared across the two runs.
The two off-diagonal implications hold independently. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)

open TraceRelabeling (tm ty tmSlot tySlot size bottom require)

variable (b : Reading w v)

theorem among {a c t : A} : member t (single a + single c) ↔ t = a ∨ t = c := by
  refine ⟨fun h => (fitsMembers (fun x => x = a ∨ x = c) _).mp ?_ _ h,?_⟩
  · rw [fits,addSupply]
    exact ⟨0,0,(fitsOne _ _).mpr (.inl rfl),(fitsOne _ _).mpr (.inr rfl),rfl⟩
  rintro (rfl|rfl) <;> exact ⟨[_,_],rfl,by simp⟩

theorem square (r : Rel A B) (a c x y) : cross r (single a + single c) (single x + single y) ↔
    r a x ∧ r a y ∧ r c x ∧ r c y := by
  simp only [cross,among]
  constructor
  · intro h
    exact ⟨h _ (.inl rfl) _ (.inl rfl),h _ (.inl rfl) _ (.inr rfl),
      h _ (.inr rfl) _ (.inl rfl),h _ (.inr rfl) _ (.inr rfl)⟩
  rintro ⟨f,g,h,i⟩ _ (rfl|rfl) _ (rfl|rfl) <;> assumption

theorem under (k u x y p l t i j q) :
    b.term (nextNode w k u x y p) (nextNode v l t i j q) ↔
      (cross b.label k l → (cross b.label u t → b.term p q → b.term x i) → b.term y j) := by
  rw [nextNode,nextNode,require,require,require,require,b.poly,askEq,b.poly,askEq,
    skipEq,skipEq,skipEq]

def fields (w : Web) (k u x y p) :=
  endAt w (single (ask w p (delayed w p)) +
    single (ask w (nextNode w k u x y (delayed w p)) (immediate w y))) (immediate w y)

theorem matchesFields (k u x y p l t i j q) :
    b.term (nextNode w k u x y p) (nextNode v l t i j q) ↔
    b.term (fields w k u x y p) (fields v l t i j q) := by
  rw [fields,fields,endAt,endAt,b.poly,b.arrow,square,askEq,askEq,askEq,askEq,
    earlierEq,laterEq,under,under,earlierEq]
  constructor
  · intro h _ a
    exact a.2.2.2 h
  intro h r s
  apply h (nilLeft _ _)
  exact ⟨id,fun _ => leftCross b _ _,fun _ => rightCross b _ _,fun f => f r s⟩

end F17.PairedTraces
