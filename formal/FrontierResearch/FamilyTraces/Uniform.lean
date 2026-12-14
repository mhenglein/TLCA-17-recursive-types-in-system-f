import FrontierResearch.FamilyTraces.Pad

/-! One common quantifier path and two common paths below it for each layer, across arbitrary parallel stacks. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest leaf)
variable {t : Ty} {e d : Tm}

theorem aligned (h : Embeds 0 (T t) t e d)
    {f : ∀ i, (w i).D → (w i).D} (v : ∀ i p, trace (w i) e d p (f i p))
    (p : Terms w) (l : List (Row w)) (s : Row w) (j : s ∈ l) :
    paired w s.k s.x s.y t (stack w f p l) := by
  obtain ⟨g,_,b⟩ := ExactResources.embedding forest h
  have all : ∀ i z, trace (widen w i) e d z (extend w f g i z) := by
    rintro (_|i) z
    · exact (b z).1
    exact v i z
  let z := BinderPrices.initial forest 0 (leaf 0) t
  let σ : Nat → Test (widen w) := fun _ _ => False
  have ok : ∀ r ∈ l.map (pad s), legal none (0 : Nat) (pad s s) r := by
    intro r k
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
    exact padded s a
  have init := terminal (w := widen w) (o := none) (stop := (0 : Nat)) (p := more p z)
    (z := leaf 0) (pad s s) h.target rfl σ
  have e' := changeLevel none (0 : Nat) h all _ σ _ ok init
    (show leaf 0 ≠ leaf 1 by decide)
  have c := capture (w := widen w) none (0 : Nat) (pad s s).k (pad s s).x (pad s s).y (padded s s).1 t σ _
    e'.1 (e'.2 (List.mem_map.mpr ⟨s,j,rfl⟩))
  have d' := restrictSite (s := s) c
  rw [shrink] at d'
  exact d'

def retains (t : Ty) (e d : Tm) :=
  ∃ f : ∀ W : Web, W.D → W.D, (∀ W, Function.Injective (f W)) ∧
    (∀ W p, trace W e d p (f W p)) ∧
    ∀ {ι : Type} (w : ι → Web) (p : Terms w) (l : List (Row w)), ∀ s ∈ l,
      paired w s.k s.x s.y t (stack w (fun i => f (w i)) p l)

theorem necessary (h : Embeds 0 (T t) t e d) : retains t e d := by
  let f W := (ExactResources.embedding W h).choose
  have b W := (ExactResources.embedding W h).choose_spec
  exact ⟨f,fun W => (b W).1,fun W p => ((b W).2 p).1,
    fun w => aligned h (w := w) (f := fun i => f (w i)) fun i p => ((b (w i)).2 p).1⟩

theorem full {r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (hr : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    retains t e (CarrierAmplification.Full.decode t r) :=
  necessary (CarrierAmplification.Full.split o c hr law)

end F17.FamilyTraces
