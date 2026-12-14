import FrontierResearch.FamilyTraces.Pin
import FrontierResearch.BinderPrices.Retain

/-! The hidden quantifier has no influence when its label has any permitted relation. All omitted slots are empty. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require)
open BinderPrices (initial)

structure Row (w : ι → Web) where
  k : Names w
  u : Names w
  x : Terms w
  y : Terms w

def layer (r : Row w) (p : Terms w) : Terms w := fun i =>
  nextNode (w i) (single (r.k i)) (single (r.u i)) (r.x i) (r.y i) (p i)

theorem vacant [Nonempty ι] (P : Test w) : grid P (fun _ => 0) :=
  atEmpty (Classical.choice (inferInstance : Nonempty ι)) rfl

theorem unfoldLayer [Nonempty ι] (m : Menu w) (r : Row w) (t : Ty) (p : Terms w) (σ) :
    test m (T t) σ (layer r p) ↔ ∀ K P, m.permits K P → keeps K r.k →
      (∀ J Q, m.permits J Q → keeps J r.u → test m t σ p → P r.x) → P r.y := by
  simp only [T,RAlg,a,Ty.liftAt,layer,nextNode,require,ask,skip,test,Slot.left,Slot.right,
    fitsOne,atSingles,vacant,true_implies]
  simp only [front,weak]
  rfl

theorem passes [Nonempty ι] (m : Menu w) (r : Row w) (t : Ty) (p : Terms w) (σ)
    (child : test m t σ p) (ok : ∃ J Q, m.permits J Q ∧ keeps J r.u)
    (link : ∀ K P, m.permits K P → keeps K r.k → P r.x → P r.y) :
    test m (T t) σ (layer r p) := by
  obtain ⟨J,Q,a,b⟩ := ok
  exact (unfoldLayer m r t p σ).mpr fun K P e f g => link K P e f (g J Q a b child)

theorem fails [Nonempty ι] (m : Menu w) (r : Row w) (t : Ty) (p : Terms w) (σ)
    (o : ∃ K P, m.permits K P ∧ keeps K r.k ∧ ¬P r.y)
    (no : ¬test m t σ p) :
    ¬test m (T t) σ (layer r p) := by
  obtain ⟨K,P,a,b,g⟩ := o
  exact fun v => g ((unfoldLayer m r t p σ).mp v K P a b fun _ _ _ _ h => False.elim (no h))

end F17.FamilyTraces
