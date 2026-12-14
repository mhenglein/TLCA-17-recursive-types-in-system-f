import FrontierResearch.TraceRelabeling.Test

/-! One selector before every map, with its relabelled trace
and its relabelled costs at all copies of the same programs. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)

open ChargedTests (Menu interp test weak)

def uniform (w : Web) (s t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ ∀ p,
    trace w e d p (f p) ∧
    (∀ v (m : Link w v), trace v e d (m.term p) (m.term (f p)) ∧
      ∀ (R : Type) [Cost R] (c : Menu v R) r, test c s (m.term p) r ↔ test c t (m.term (f p)) r) ∧
    ∀ v (m n : Link w v), m.term (f p) = n.term (f p) → m.term p = n.term p

theorem every (w : Web) {s t e d} (k : Embeds 0 s t e d) : uniform w s t e d := by
  obtain ⟨f,h,u⟩ := ExactResources.embedding w k
  exact ⟨f,h,fun p => ⟨(u p).1,fun _ m => ⟨maps m (u p).1,
    fun _ _ => ChargedTests.transport k (maps m (u p).1)⟩,
    fun _ => separates k (u p).1⟩⟩

open FiniteSpecialisation.Relative in
theorem full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    uniform w (T t) t e (CarrierAmplification.Full.decode t r) :=
  every w (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    uniform w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    uniform w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨every w ErasedArguments.joint,every w Binary.reader⟩

end F17.TraceRelabeling
