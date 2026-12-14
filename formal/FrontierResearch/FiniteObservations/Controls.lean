import FrontierResearch.FiniteObservations.Colour
import FrontierResearch.ErasedArguments.Controls

/-! The games alone do not force a split. Exact occurrence and
transport both hold for the actual two recovery examples. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)
open FiniteSpecialisation.Relative (a b T)

variable {ι : Type}


theorem insufficient :
    I.ok 0 ∧ (∀ e d, ¬ Embeds 0 (T I) I e d) ∧
    ∀ (k : Nat) {ι : Type} (W : Plan ι), test (2*k) W I init (query (2*k)) ↔ game k W := by
  refine ⟨by simp [I,O,G,a,b,Ty.ok],?_,fun _ _ => allGames _⟩
  intro e d h
  apply CarrierAmplification.necessary h
  simp [I,G,O,a,b,CarrierAmplification.check,Diagonal.safe]

def certificate (s t : Ty) (e d : Tm) :=
  ∀ (n : Nat) (p : Tok), ∃ qs, cert e d n [p] qs ∧ (∃ q ∈ qs, copies e n p q) ∧
      ∀ {ι : Type} (W : Plan ι), admits n W s [p] ↔ admits n W t qs

open FiniteSpecialisation

theorem packages :
    certificate (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    certificate (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨exactly ErasedArguments.joint,exactly Binary.reader⟩

end F17.FiniteObservations
