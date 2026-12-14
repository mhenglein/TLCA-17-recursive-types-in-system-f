import FrontierResearch.IteratorH.Control
import FrontierResearch.FiniteSpecialisation.AtTarget

/-! An open retraction H(M) into M would give full recursion for the
reader at M. This is a different source body from H. -/
namespace F17.Layered.IteratorH
open FiniteSpecialisation.Relative (T)
open FiniteSpecialisation.AtTarget (ct rt law)

def Exclusion := ∀ {c r f t}, Has 0 [] c (.arr t M) →
  Has 0 [] r (Interaction.recursion M f) → ¬ Algebra.Law M c r

theorem Exclusion.noSplit (h : Exclusion) {e d} : ¬ Embeds 0 (T M) M e d := by
  intro k
  have g := rt k.target k.decode
  exact h (f := P a) (ct k.target k.code g) g (law k.target k.code k.decode k.left)

theorem Exclusion.mutualSplit (h : Exclusion) {n e d f g i l}
    (u : Embeds 0 M n e d) (v : Embeds 0 n M f g) :
    ¬ Embeds 0 (T n) n i l := by
  intro k
  obtain ⟨_,_,j⟩ := transport u v k
  exact h.noSplit j

theorem Exclusion.mutualRule (h : Exclusion) {n e d f g c r}
    (u : Embeds 0 M n e d) (v : Embeds 0 n M f g)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n H)) :
    ¬ Algebra.Law n c r :=
  fun z => h.mutualSplit u v (CarrierAmplification.Full.split u.target hc hr z)

end F17.Layered.IteratorH
