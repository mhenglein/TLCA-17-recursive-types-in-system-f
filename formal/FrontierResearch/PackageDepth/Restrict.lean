import FrontierResearch.PackageDepth.Step

/-! An assignment in one copy extends to the whole frame with an empty initial predicate. This gives equality for every term type, even a mixed universal. -/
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

theorem below (b : Side) (i) (f : Pt A → Prop) :
    (∀ j, reach A (some (b,i)) j → f j) ↔ ∀ j, A.le i j → f (some (b,j)) := by
  constructor
  · exact fun g _ h => g _ ⟨rfl,h⟩
  rintro g (_|⟨c,j⟩) h
  · cases h
  obtain ⟨rfl,e⟩ := h
  exact g j e

theorem partArr (A : Frame) (b) (U Y : Tab A) :
    part A b (arr (step A) U Y) = arr A (part A b U) (part A b Y) := by
  funext i z
  exact propext (below b i (fun j => fits (U j) (forest.tm.arg z) → Y j (forest.tm.result z)))

theorem partAll (A : Frame) (m b) (f : Tab A → Tab A) (g : V A → V A)
    (e : ∀ X, part A b (f X) = g (part A b X)) :
    part A b (allT (step A) m f) = allT A (mode b) g := by
  funext i z
  apply propext
  change (∀ j, reach A (some (b,i)) j → ∀ L X, offers A m j L X →
    fits L (forest.ty.arg z) → f X j (forest.ty.result z)) ↔ _
  rw [below]
  constructor
  · intro h j k L X v t
    have r := h j k L (spread A X) ⟨reachSpread (A.valid v),v⟩ t
    change part A b (f (spread A X)) j _ at r
    rw [e] at r
    exact r
  intro h j k L X v t
  change part A b (f X) j _
  rw [e]
  exact h j k _ _ v.2 t

def restrict (A : Frame) (b : Side) (σ : Ctx (step A)) : Ctx A := fun i => part A b (σ i)

theorem partFront (A : Frame) (b X σ) :
    restrict A b (front X σ) = front (part A b X) (restrict A b σ) := by
  funext i
  cases i <;> rfl

theorem partOf (A : Frame) (m b t σ) :
    part A b (interp (step A) m t σ) = interp A (mode b) t (restrict A b σ) := by
  induction t generalizing σ with
  | var _ => rfl
  | arr _ _ f g => rw [interp,interp,partArr,f,g]
  | all _ h =>
    rw [interp,interp]
    apply partAll
    intro X
    rw [h,partFront]

theorem partValue (A : Frame) (m b t) :
    part A b (value (step A) m t) = value A (mode b) t :=
  partOf A m b t _

theorem laterValue (A : Frame) (m n t b i) :
    value (step A) m t (some (b,i)) = value (step A) n t (some (b,i)) := by
  change part A b (value (step A) m t) i = part A b (value (step A) n t) i
  rw [partValue,partValue]

end F17.PackageDepth
