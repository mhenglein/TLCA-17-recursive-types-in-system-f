import FrontierResearch.IteratorSection.Single

namespace F17.IteratorSection
open Pure.Model Diagonal CarrierAmplification
open Tags (ap bot cb initial)
open FiniteSpecialisation.Joint (N testD lhs rhs)
open FiniteSpecialisation.Relative (T)

def misreads (W : Policy) (u η π b) (j : D) :=
  wide (encoder u η π) π b ∧ menu W (encoder u η π) π ∧ Closed j ∧
  holds W u initial (image u η π (request b j bot)) ∧ ¬ fits W u b j bot

theorem bothFailures {u η π} (s : Embeds 0 M u η π) :
    ∃ b, misreads (Alternatives.policy b) u η π b (Alternatives.maps η) ∧
      misreads (Single.policy b) u η π b (Single.childMap η b) := by
  obtain ⟨b,h⟩ := Alternatives.chooseTag u η π
  exact ⟨b,⟨h.legal,Alternatives.available h,Alternatives.closedMaps _,
    Alternatives.accepted s h,Alternatives.refused s h⟩,⟨h.legal,Single.available h,
    Single.closedMap _ _,Single.accepted s h,Single.refused s h⟩⟩

abbrev actual := encoder N inject project

theorem simulation {W b c} (hb : Ty.ok 0 b) (hc : Ty.ok 0 c) (a : menu W actual project) :
    holds W N initial (query actual b c) ↔ represented W b c :=
  IteratorSection.observes split hb hc a

theorem control :
    Embeds 0 M N inject project ∧ Has 0 [] actual (.arr (T N) N) ∧
    (∀ d, ¬ Embeds 0 (T N) N actual d) ∧ Conv testD (.var 0) ∧ Conv lhs rhs :=
  ⟨split,encoderHas split,fun _ => Alternatives.noDecoder split,
    FiniteSpecialisation.Joint.split,FiniteSpecialisation.Joint.iterateLaw⟩

end F17.IteratorSection
