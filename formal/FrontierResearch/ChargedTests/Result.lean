import FrontierResearch.ChargedTests.Boolean

/-! The injection is chosen before the cost monoid and all the
menus. For the iterated tokens the same choice handles deletion
and all integer reindexings. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open MarkedObservations (Heads guard skip ask atom pair initialToken iterate)
open FiniteSpecialisation.Relative (T)

variable {H : Heads}


def carries (w : Web) (s t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ ∀ p, trace w e d p (f p) ∧
    (∀ (R : Type) [Cost R] (m : Menu w R) r, test m s p r ↔ test m t (f p) r) ∧
    (rigid w s p → ∀ g : Rates w, ∀ (π : Plan w s) (ρ : Plan w t),
      amount g s π p = amount g t ρ (f p))

theorem carriesOf (w : Web) {s t e d} (a : Embeds 0 s t e d) : carries w s t e d := by
  obtain ⟨f,h,z⟩ := ExactResources.embedding w a
  exact ⟨f,h,fun p => ⟨(z p).1,fun _ _ => transport a (z p).1,equalBill a (z p).1⟩⟩

def needs (H : Heads) (t : Ty) (e d : Tm) :=
  ∃ f : H.w.D → H.w.D, Function.Injective f ∧
    (∀ p, trace H.w e d p (f p) ∧
      ∀ (R : Type) [Cost R] (m : Menu H.w R) r, test m (T t) p r ↔ test m t (f p) r) ∧
    ∀ n, (∀ s, MarkedObservations.critical H t (iterate H t f n) s ↔ ∀ i, i ≤ 2*n → s i) ∧
      ∀ v (π : Plan H.w t), amount (rates H v) t π (iterate H t f n) = total H v n

theorem required (H : Heads) {t e d} (h : Embeds 0 (T t) t e d) : needs H t e d := by
  obtain ⟨f,a,z⟩ := carriesOf H.w h
  have u p := (z p).1
  exact ⟨f,a,fun p => ⟨u p,(z p).2.1⟩,
    fun n => ⟨fun s => MarkedObservations.detects h u s n,fun v => allPlans h u v n⟩⟩

open FiniteSpecialisation.Relative in
theorem full (H : Heads) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    needs H t e (CarrierAmplification.Full.decode t r) :=
  required H (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨carriesOf w ErasedArguments.joint,carriesOf w Binary.reader⟩

open MarkedObservations in
theorem continuation (H : Heads) {s : Ty} (o : s.ok 0) (p)
    {R : Type} [Cost R] (m : Menu H.w R) (r : R) :
    test m s p r ↔ test m (C s) (MarkedObservations.wrapped H p) r :=
  transport (ctrl o) (tracked H s p) _ _

end F17.ChargedTests
