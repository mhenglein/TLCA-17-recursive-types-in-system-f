import FrontierResearch.MarkedObservations.Example

/-! The necessary sharing is on one injection of the actual
programs, for all choices of active heads and all heights. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}
open FiniteSpecialisation.Relative (T a b)


def transmits (H : Heads) (s t : Ty) (e d : Tm) :=
  ∃ f : H.w.D → H.w.D, Function.Injective f ∧ ∀ p,
    trace H.w e d p (f p) ∧
    ∀ m : Menu H, interp m s (origin H) p ↔ interp m t (origin H) (f p)

theorem every (H : Heads) {s t e d} (h : Embeds 0 s t e d) : transmits H s t e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding H.w h
  exact ⟨f,k,fun p => ⟨(v p).1,transport h (v p).1⟩⟩

def requirement (H : Heads) (t : Ty) (e d : Tm) :=
  ∃ f : H.w.D → H.w.D, Function.Injective f ∧ (∀ p, trace H.w e d p (f p)) ∧
    ∀ n, (∀ s, critical H t (iterate H t f n) s ↔ ∀ i, i ≤ 2*n → s i) ∧
      (SwappedModels.depth t < 2*n →
        ¬ apart H (fun i => i ≤ 2*n) t (iterate H t f n))

theorem needed (H : Heads) {t e d} (h : Embeds 0 (T t) t e d) : requirement H t e d := by
  obtain ⟨f,k,v⟩ := every H h
  have u p := (v p).1
  exact ⟨f,k,u,fun i => ⟨fun s => detects h u s i,shared h u⟩⟩

theorem full (H : Heads) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    requirement H t e (CarrierAmplification.Full.decode t r) :=
  needed H (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (H : Heads) :
    transmits H (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    transmits H (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨every H ErasedArguments.joint,every H Binary.reader⟩

end F17.MarkedObservations
