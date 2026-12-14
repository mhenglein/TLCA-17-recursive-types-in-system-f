import FrontierResearch.FamilyTraces.Links
import FrontierResearch.FamilyTraces.Hierarchy

/-! Application to the open law, two genuine positive controls and two independent limitations. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open TraceRelabeling (forest leaf Jty Link)
open FiniteSpecialisation.Relative (T)

def simultaneous (s t : Ty) (e d : Tm) :=
  ∃ f : ∀ W : Web, W.D → W.D, (∀ W, Function.Injective (f W)) ∧
    (∀ W p, trace W e d p (f W p)) ∧
    ∀ {ι : Type} (w : ι → Web) (m : Menu w) σ p,
      test m s σ p ↔ test m t σ (fun i => f (w i) (p i))

theorem invariant {s t e d} (h : Embeds 0 s t e d) : simultaneous s t e d := by
  let f W := (ExactResources.embedding W h).choose
  have b W := (ExactResources.embedding W h).choose_spec
  exact ⟨f,fun W => (b W).1,fun W p => ((b W).2 p).1,
    fun w m σ p => compare h.code h.decode (w := w) (p := p)
      (fun i => ((b (w i)).2 (p i)).1) m σ⟩

open FiniteSpecialisation in
theorem controls :
    simultaneous (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    simultaneous (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨invariant ErasedArguments.joint,invariant Binary.reader⟩

theorem required {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (hr : Has 0 [] r (Interaction.recursion t (T FiniteSpecialisation.Relative.a)))
    (law : Algebra.Law t e r) :
    let d := CarrierAmplification.Full.decode t r
    simultaneous (T t) t e d ∧ retains t e d :=
  ⟨invariant (CarrierAmplification.Full.split o c hr law),full o c hr law⟩

open Raw in
theorem sharp :
    (∀ x, Conv (.app dec (.app enc x)) x) ∧
    retains Jty enc dec ∧
    (∀ (W V) (m : Link W V) p, m.term (store W p) = store V (m.term p)) ∧
    (∀ W p x r, ExactResources.step W enc x (store W p) r ↔ x p r) ∧
    (∀ W p (g : ExactResources.Grade W), g.term (store W p) = g.term p) ∧
    (∀ W p (S : Type) [Cost S] (a : AddressPrices.Reading W S), a.obs p = a.obs (store W p)) ∧
    (∀ {ι : Type} [Nonempty ι] (w : ι → Web) (b : Reading w) (p : Terms w),
      b.term p ↔ b.term (fun i => store (w i) (p i))) ∧
    (∃ p, ∀ e, Has 0 [] e (.arr (T Jty) Jty) →
      ¬table forest e (store forest p) (single p)) ∧
    (∀ e d, ¬Embeds 0 (T Jty) Jty e d) := by
  refine ⟨rawLeft,⟨store,inj,witnesses,fun _ => samePath⟩,
    fun _ _ => natural,exactAt,fun W p g => ExactResources.sameWeight g (witnesses W p),
    fun W p _ _ a => AddressPrices.bothWays a (witnesses W p),
    ?_,⟨sample forest 0 1 (leaf 0),?_⟩,ChoiceUnions.church⟩
  · intro ι _ w b p
    exact rawCompare b (p := p) fun i => witnesses (w i) (p i)
  exact fun _ h => noEntry (W := forest) (k := 0) (i := 1) (by decide) (leaf 0) h

end F17.FamilyTraces
