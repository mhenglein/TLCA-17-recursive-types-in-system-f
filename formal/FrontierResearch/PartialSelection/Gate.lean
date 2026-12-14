import FrontierResearch.PackageDepth.Result

/-! A single negative quantifier can test whether an offered predicate selects a nonempty proper set. -/
namespace F17.PartialSelection
open PackageDepth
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
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

open FiniteSpecialisation.Relative (b)
open ChargedTests (guarded)
def E := Ty.all a
def W := Ty.all (.arr (.arr (.arr a E) b) (.arr (.arr (.arr b a) b) b))
def carrier := Ty.all (.arr W (.arr (.all (.arr a b)) a))

noncomputable def reject (t k : Nat) := need (t+k)
  (use (use (use y (need (t+4) y)) y) (use (use (use y y) y) y))
noncomputable def tailTest (t : Nat) := need (t+2) (use y y)
noncomputable def observe (t : Nat) := need (t+3)
  (forest.tm.code (single (reject t 0) + single (reject t 1)) (use (tailTest t) y))

theorem ok : carrier.ok 0 := FiniteSpecialisation.Check.ok rfl

theorem safe (t) : guarded forest carrier (observe t) := by
  simp only [guarded,carrier,W,E,a,b,observe,tailTest,reject,need,require,use,ask,
    forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,PairedTraces.atOne,
    forall_eq,forall_const,implies_true,true_and,and_true]
  refine ⟨ExactResources.singleNe _,?_,ExactResources.singleNe _⟩
  intro q h
  have b : q = reject t 0 ∨ q = reject t 1 :=
    (fitsMembers (fun z => z = reject t 0 ∨ z = reject t 1)
      (single (reject t 0) + single (reject t 1))).mp
      ((EmptyPath.fitsTwo _ _ _).mpr ⟨.inl rfl,.inr rfl⟩) q h
  rcases b with rfl|rfl
  all_goals simp only [reject,need,use,ask,require,forest,TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,
    TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,PairedTraces.atOne,forall_eq]
  all_goals exact ⟨ExactResources.singleNe _,ExactResources.singleNe _⟩

def zero (A : Frame) (m) := allT A m id
def args (A : Frame) (m) (Y X : V A) :=
  arr A (arr A (arr A X (zero A m)) Y) (arr A (arr A (arr A Y X) Y) Y)
def gate (A : Frame) (m) (Y : V A) := allT A m (args A m Y)
def last (A : Frame) (m) (Y : V A) := allT A m (fun Z => arr A Z Y)

theorem read (A : Frame) (m) :
    value A m carrier = allT A m (fun Y => arr A (gate A m Y) (arr A (last A m Y) Y)) :=
  rfl

end F17.PartialSelection
