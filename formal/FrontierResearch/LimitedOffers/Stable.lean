import FrontierResearch.LimitedOffers.Shape

/-! A syntax test for the inner type. Positive binders, arbitrary H layers and arrow domains with the opposite sign can be combined. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open ChoiceUnions (Assignment init)

inductive Safe : Bool → Ty → Prop where
  | var {d i} : Safe d (.var i)
  | arr {d u v} : Safe (!d) u → Safe d v → Safe d (.arr u v)
  | all {u} : Safe true u → Safe true (.all u)
  | lift {d u} : Safe d u → Safe d (Ty.liftAt 0 u)
  | addH {u} : Safe true u → Safe true (T u)

def direction (d : Bool) (A B : Mark) :=
  if d then fromHere none A B else fromHere none B A

theorem sound {d} (h : Safe d s) (σ : Assignment forest) (i : Nat) :
    direction d (interp (menu i) s σ) (interp (menu 0) s σ) := by
  induction h generalizing σ with
  | @var d _ => cases d <;> exact same _ _
  | @arr d _ _ _ _ f g => cases d <;> exact variance (w := forest) (f σ) (g σ)
  | all _ f =>
    intro j e p v L X r u
    exact f (front X σ) j e _ (v L X (overlap i _ _ r) u)
  | @lift d u _ f =>
    let τ := fun i => σ (i+1)
    have h : σ = front (σ 0) τ := by funext j;cases j <;> rfl
    rw [h,front,ChoiceUnions.weak,ChoiceUnions.weak]
    exact f _
  | addH _ f =>
    rw [ChoiceUnions.unfoldT,ChoiceUnions.unfoldT]
    intro j h z x
    exact thin i _ none j h z (ChoiceUnions.monotone (menu i) (f σ) j h z x)

theorem stable (h : Safe true s) : Stable s := fun i => sound h (init _) i

open NestedChoices (W F ProdTy church repeatH)

theorem continuation (h : Safe true s) : Safe true (W s) :=
  .all (.arr (.arr (.lift h) .var) .var)

theorem product {t} (p : Safe true s) (q : Safe true t) : Safe true (ProdTy s t) :=
  .all (.arr (.arr (.lift p) (.arr (.lift q) .var)) .var)

theorem addF (h : Safe true s) : Safe true (F s) :=
  .all (.arr (.arr (.addH .var) (.arr (.lift h) .var)) .var)

theorem safeFold (h : Safe true s) : Safe true (church s) :=
  .all (.arr (.arr h .var) .var)

theorem powers (n) : Safe true (repeatH n a) := by
  induction n with
  | zero => exact .var
  | succ _ h => exact .addH h

theorem stableJ : Stable Jty := stable (safeFold (.addH .var))
theorem stableFold (n) : Stable (church (repeatH n a)) := stable (safeFold (powers n))

end F17.LimitedOffers
