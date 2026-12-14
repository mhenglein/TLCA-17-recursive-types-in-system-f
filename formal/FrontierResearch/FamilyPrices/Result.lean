import FrontierResearch.FamilyPrices.Path
import FrontierResearch.FamilyPrices.Separation
import FrontierResearch.FamilyPrices.Collision
import FrontierResearch.FamilyPrices.Continuation

/-! The full open computation forces one selection for every price test. The finite tree example separates the resulting depth test from an open inverse. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (forest Jty)
open FiniteSpecialisation.Relative (T)

def simultaneous (s t : Ty) (e d : Tm) :=
  ∃ f : ∀ W : Web, W.D → W.D, (∀ W, Function.Injective (f W)) ∧
    (∀ W p, trace W e d p (f W p)) ∧
    ∀ {ι : Type} (V : Web) (w : ι → Web) (R : Type) [Cost R] (m : Menu V w R) σ p q r,
      test m s σ p q r ↔ test m t σ (f V p) (fun i => f (w i) (q i)) r

theorem invariant {s t e d} (h : Embeds 0 s t e d) : simultaneous s t e d := by
  let f W := (ExactResources.embedding W h).choose
  have b W := (ExactResources.embedding W h).choose_spec
  exact ⟨f,fun W => (b W).1,fun W p => ((b W).2 p).1,
    fun V w _ _ m σ p q r => compare h.code h.decode ((b V).2 p).1
      (w := w) (p := q) (fun i => ((b (w i)).2 (q i)).1) m σ r⟩

open FiniteSpecialisation in
theorem controls :
    simultaneous (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    simultaneous (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨invariant ErasedArguments.joint,invariant Binary.reader⟩

theorem required {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (hr : Has 0 [] r (Interaction.recursion t (T FiniteSpecialisation.Relative.a)))
    (law : Algebra.Law t e r) :
    let d := CarrierAmplification.Full.decode t r
    simultaneous (T t) t e d ∧ Covered t e d ∧
    (∀ k, ∃ n, ∀ m, n ≤ m → ∀ W b, Level W e d false m b → Large W k t b) ∧
    ∀ (W : Web) (f : W.D → W.D), (∀ p, trace W e d p (f p)) →
      ∀ z, ∃ i ∈ sites t, ∀ k, ∃ n, k ≤ n ∧ atPath W k t (same W f 0 z n) i := by
  have a := CarrierAmplification.Full.split o c hr law
  have b := coverage a
  refine ⟨invariant a,b,eventually b,?_⟩
  intro W f g z
  exact position b (w := fun _ => W) (p := same W f 0 z) (levels g (by simp) z)

open Fold in
theorem sharp :
    Covered Jty enc dec ∧ ¬LeftInv dec enc ∧
    (∀ W, Function.Injective (keep W)) ∧
    (∀ W p, allAt W (Tree W) p → Tree W (keep W p) ∧ trace W enc dec p (keep W p)) ∧
    (∀ k, ∃ n, ∀ m, n ≤ m → ∀ (W : Web) z, Large W k Jty (same W (keep W) 0 z m)) ∧
    (∀ (W : Web) z, ∃ p q v, W.tm.result (W.ty.result p) = z ∧
      p ≠ v ∧ allAt W (Tree W) p ∧ ¬allAt W (Tree W) v ∧ Tree W q ∧
      trace W enc dec p q ∧ table W enc q (single v)) ∧
    (∀ e d, Has 0 [] e (.arr (T Jty) Jty) → Has 0 [] d (.arr Jty (T Jty)) →
      ∀ q, ¬trace forest e d (ChoiceUnions.source ChoiceUnions.child) q) :=
  ⟨Fold.covered,hasType.2.2,Fold.inject,fun _ _ => Fold.use,Fold.big,
    Fold.collision,fun _ _ => noTrace⟩

end F17.FamilyPrices
