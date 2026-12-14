import FrontierResearch.PackageDepth.Frame

/-! Arrow, universal and package shapes on all future worlds. -/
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

theorem weak (A : Frame) (m t k P σ) :
    interp A m (Ty.liftAt k t) (add k P σ) = interp A m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr _ _ l r => simp only [Ty.liftAt,interp,l,r]
  | all _ h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (A : Frame) (m t k u σ) :
    interp A m (Ty.put k u t) σ = interp A m t (add k (interp A m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr _ _ l r => simp only [Ty.put,interp,l,r]
  | all _ h => simp only [Ty.put,interp,h,front,weak,← next]

def payload (A : Frame) (m) (X : V A) := allT A m (fun Z => arr A Z X)
def handle (A : Frame) (m) (U B : V A) :=
  allT A m (fun X => arr A (arr A X U) (arr A (arr A X B) (arr A (payload A m X) B)))
def layer (A : Frame) (m) (U : V A) := allT A m (fun B => arr A (handle A m U B) B)
def field (A : Frame) (m) (U Y : V A) :=
  allT A m (fun X => arr A (arr A X U) (arr A (layer A m X) Y))
def pack (A : Frame) (m) (U : V A) := allT A m (fun Y => arr A (field A m U Y) Y)
def mend (A : Frame) (m) := allT A m (fun Y => arr A (field A m Y Y) Y)
def fBody (A : Frame) (m) (U : V A) := allT A m (fun Y => arr A (arr A (layer A m Y) (arr A U Y)) Y)

theorem atH (A : Frame) (m t σ) : interp A m (T t) σ = layer A m (interp A m t σ) := by
  unfold T RAlg P a
  simp only [interp,front,weak]
  rfl

theorem atF (A : Frame) (m t σ) : interp A m (F t) σ = fBody A m (interp A m t σ) := by
  simp only [F,interp,atH,a,front,weak]
  rfl

theorem atIter (A : Frame) (m σ) : interp A m M σ = mend A m := by
  change interp A m (.all (.arr (.all (.arr (.arr a (.var 1)) (.arr (T a) (.var 1)))) a)) σ = _
  simp only [interp,atH,a,head,tail]
  rfl

theorem atBox (A : Frame) (m) {t : Ty} (o : t.ok 0) : value A m (box t) = pack A m (value A m t) := by
  have e (X σ) : interp A m t (front X σ) = interp A m t σ := by
    simpa only [Stream.liftClosed o] using weak A m t 0 X σ
  unfold value box EarlierChoice.block FiniteSpecialisation.Relative.b
  simp only [interp,atH,a,head,tail,e]
  rfl

end F17.PackageDepth
