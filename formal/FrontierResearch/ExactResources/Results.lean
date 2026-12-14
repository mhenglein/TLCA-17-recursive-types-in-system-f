import FrontierResearch.ExactResources.Instance
import FrontierResearch.ErasedArguments.Controls
import FrontierResearch.CarrierAmplification.Full

/-! A single injection works for all policies and all compatible
integer weights on the selected web. -/
namespace F17.ExactResources


def carries (w : Web) (s t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ ∀ p,
    trace w e d p (f p) ∧
    (∀ r, table w e (f p) r ↔ r = single p) ∧
    (∀ x r, step w e x (f p) r ↔ x p r) ∧
    (∀ m : Policy w, interp m s (init w) p ↔ interp m t (init w) (f p)) ∧
    (∀ g : Grade w, g.term (f p) = g.term p)

theorem transports (w : Web) {s t e d} (l : Embeds 0 s t e d) : carries w s t e d := by
  obtain ⟨f,k,h⟩ := embedding w l
  refine ⟨f,k,fun p => ?_⟩
  obtain ⟨r,u,v,a⟩ := h p
  exact ⟨r,u,v,a,fun g => sameWeight g r⟩

open FiniteSpecialisation.Relative in
theorem required (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    carries w (T t) t e (CarrierAmplification.Full.decode t r) :=
  transports w (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨transports w ErasedArguments.joint,transports w Binary.reader⟩

end F17.ExactResources
