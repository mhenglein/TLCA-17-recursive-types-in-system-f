import FrontierResearch.BooleanPairing.Compare
import FrontierResearch.FiniteSpecialisation.Separation

namespace F17.BooleanPairing.Witness
open F17.Diagonal F17.ProperSubtree F17.Stream
open FiniteSpecialisation (a)
open Tm

theorem noRule {c r input f}
    (hc : Has 0 [] c (.arr input T))
    (hr : Has 0 [] r (Interaction.recursion T f)) : ¬ Algebra.Law T c r := by
  apply FiniteSelectors.noRule ok _ _ hc hr
  · simp [T,H,Q,F,B,a,Ty.liftAt,check,safe,Instances.sign]
  · simp [T,H,Q,F,B,a,Ty.liftAt,covers,Ty.ok,FiniteSelectors.selectors]
    exact ⟨2,rfl⟩

theorem noFull {c r} (hc : Has 0 [] c (.arr (F T) T))
    (hr : Has 0 [] r (.all (body T))) : ¬ law T c r := by
  intro e
  apply noRule (f := F (.var 0)) hc hr
  simpa only [Algebra.Law,Algebra.foldAt,Algebra.under,law,BooleanPairing.call,
    (typeFree hr).1,(typeFree hc).1,still hc,still hr] using e

theorem separation :
    Has 0 [] emptyMap (.arr T zero) ∧
    Pair 0 T (pack T C) (projMap 1) (projMap 0) ∧
    Embeds 0 (F T) T C D ∧
    Has 0 [] one (.all (body T)) ∧ equation T C one ∧
    (∀ c r, Has 0 [] c (.arr (F T) T) → Has 0 [] r (.all (body T)) → ¬ law T c r) :=
  ⟨empty,pairing,reader,oneTyped,selected,fun _ _ => noFull⟩

end F17.BooleanPairing.Witness
