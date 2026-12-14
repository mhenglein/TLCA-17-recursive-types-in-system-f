import FrontierResearch.PackageDepth.Restrict

/-! For a quantified request, move the choice and every premise to the world of its final return. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {m : Nat} {i j : A.W} {U B X Y : V A}

open BranchOffers (first second ret)
noncomputable def third (z) := forest.tm.arg (ret z)
noncomputable def back (z) := forest.tm.result (ret z)

def okField (A : Frame) (m) (U X : V A) (i) (z) :=
  fits (arr A X U i) (first z) ∧ fits (layer A m X i) (second z)
def okHandle (A : Frame) (m) (U B X : V A) (i) (z) :=
  fits (arr A X U i) (first z) ∧ fits (arr A X B i) (second z) ∧
  fits (payload A m X i) (third z)

theorem includeBag {P Q : Set} {l} (e : ∀ z, P z → Q z) (h : fits P l) : fits Q l :=
  (fitsMembers _ _).mpr (fun z k => e z ((fitsMembers _ _).mp h z k))
theorem atLater {l} {U : V A} (k : live A.le U) (r : A.le i j) :
    fits (U i) l → fits (U j) l := includeBag (k r)

theorem fieldAt (A : Frame) (m) (U B : V A) (i z) :
    field A m U B i z ↔
      ∀ j, A.le i j → ∀ L X, A.permits m j L X → fits L (forest.ty.arg z) →
        okField A m U X j z → B j (ret z) := by
  constructor
  · exact fun h j e _ _ k f g => h j e _ _ k f _ (A.refl _) g.1 _ (A.refl _) g.2
  intro h j e L X k f s u g t v b
  have a := A.trans u v
  exact h t (A.trans e a) _ _ (A.later k a) f ⟨atLater moveArr v g,b⟩

theorem handleAt (A : Frame) (m) (U B : V A) (i z) :
    handle A m U B i z ↔
      ∀ j, A.le i j → ∀ L X, A.permits m j L X → fits L (forest.ty.arg z) →
        okHandle A m U B X j z → B j (back z) := by
  constructor
  · exact fun h j e _ _ k f g =>
      h j e _ _ k f _ (A.refl _) g.1 _ (A.refl _) g.2.1 _ (A.refl _) g.2.2
  intro h j e L X k f s u g t v b w r c
  have a := A.trans v r
  have d := A.trans u a
  exact h w (A.trans e d) _ _ (A.later k d) f ⟨atLater moveArr a g,atLater moveArr r b,c⟩

theorem packAt (A : Frame) (m) (U : V A) (i z) :
    pack A m U i z ↔
      ∀ j, A.le i j → ∀ L Y, A.permits m j L Y → fits L (forest.ty.arg z) →
        fits (field A m U Y j) (EmptyPath.requests forest z) → Y j (EmptyPath.lastNode forest z) := by
  constructor
  · exact fun h j e _ _ k f g => h j e _ _ k f _ (A.refl _) g
  exact fun h _ e _ _ k f _ u g => h _ (A.trans e u) _ _ (A.later k u) f g

def Inc (A : Frame) (U B : V A) := ∀ i z, U i z → B i z
theorem same (A : Frame) (U : V A) : Inc A U U := fun _ _ => id

theorem variance (e : Inc A X Y) (g : Inc A U B) : Inc A (arr A Y U) (arr A X B) :=
  fun _ _ h j r v => g _ _ (h j r (includeBag (e j) v))

end F17.PackageDepth
