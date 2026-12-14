import FrontierResearch.HiddenRefinement.Select

/-! Transfer the failure to any carrier. The same two graphs work for
all reductions, with a single graph per stamp and one more for selection. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Layered (probe probeClosed identUp)
open FiniteSpecialisation.Relative (T)

def images (e : Tm) : Family := fun d => lift e (probe d)
def parent (e : Tm) : D := lift e (query identUp)

theorem closedImages (e d) : Closed (images e d) := validLift _ (probeClosed d)
theorem closedParent (e) : Closed (parent e) := validLift _ (cq _)

theorem readProbe (t Z S d) : tests (menu Z S) (T t) (probe d) ↔ S d := by
  let J := Ty.arr a ((t.liftAt 0).liftAt 0)
  exact ⟨fun h => Classical.byContradiction fun k => outsider Z d J k h,inside Z d J⟩

theorem imageTest {t e r} (p : Embeds 0 (T t) t e r) (Z S d) :
    tests (menu Z S) t (images e d) ↔ S d := by
  rw [images,equivalence p (probeClosed d) (available Z S),readProbe]

theorem anyTest {t e r} (p : Embeds 0 (T t) t e r) (f : Ty → Ty) (S) :
    tests (menu (fun i => images e (f i)) S) t (parent e) ↔ ∃ i, S (f i) := by
  rw [parent,equivalence p (cq _) (available _ _),selection (fun _ => closedImages _ _)]
  exact exists_congr (fun _ => imageTest p _ _ _)

def localized (t : Ty) :=
  ∀ Z x, Closed x → (∀ d, tests (less Z d) t x) → tests (full Z) t x

theorem needed {t e r} (p : Embeds 0 (T t) t e r) : ¬ localized t := by
  intro h
  have v := h (images e) (parent e) (closedParent e)
    (fun d => (anyTest p id _).mpr ⟨d,rfl⟩)
  exact (anyTest p id _).mp v |>.elim (fun _ b => b)

theorem fullTest {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (u : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    ∀ (f : Ty → Ty) S, tests (menu (fun i => images e (f i)) S) t (parent e) ↔ ∃ i, S (f i) :=
  anyTest (CarrierAmplification.Full.split o c u law)

end F17.HiddenRefinement
