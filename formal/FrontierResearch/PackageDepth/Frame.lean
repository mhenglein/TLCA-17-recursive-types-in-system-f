import FrontierResearch.BranchOffers.Result

/-! Frames use a common order in all tests. All persistent predicates are available with empty permissions. -/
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

abbrev Set := Pred Node
abbrev Table (A : Type) := A → Set
abbrev Labels := Pred Nat
def live {A : Type} (r : A → A → Prop) (V : Table A) :=
  ∀ ⦃i j⦄, r i j → ∀ z, V i z → V j z
def constT (A) (b : Prop) : Table A := fun _ _ => b

structure Frame where
  W : Type
  root : W
  le : W → W → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  first : ∀ i, le root i
  permits : Nat → W → Labels → Table W → Prop
  any : ∀ {m i V}, live le V → permits m i (nothing _) V
  valid : ∀ {m i L V}, permits m i L V → live le V
  later : ∀ {m i j L V}, permits m i L V → le i j → permits m j L V
  common : ∃ V, ∀ m, permits m root (label 3) V
  fresh : Nat
  large : 3 < fresh
  extra : ∀ m k, fresh ≤ k → ∀ b, permits m root (label k) (constT W b)
  cover : ∀ {m i L V}, permits m i L V →
    ∃ j U, le i j ∧ permits m j L U ∧ ∀ z, U j z
  matchAt : ∀ {m i L V}, permits m i L V → ∀ n, ∃ U, permits n i L U

abbrev V (A : Frame) := Table A.W
abbrev Ctx (A : Frame) := Nat → V A

variable (A : Frame)

def arr (U B : V A) : V A := fun i z =>
  ∀ j, A.le i j → fits (U j) (forest.tm.arg z) → B j (forest.tm.result z)

def allT (m : Nat) (f : V A → V A) : V A := fun i z =>
  ∀ j, A.le i j → ∀ L X, A.permits m j L X → fits L (forest.ty.arg z) →
    f X j (forest.ty.result z)

def interp (m : Nat) : Ty → Ctx A → V A
  | .var i, σ => σ i
  | .arr t u, σ => arr A (interp m t σ) (interp m u σ)
  | .all t, σ => allT A m (fun X => interp m t (front X σ))

def base : Ctx A := fun _ => constT _ False
def value (m t) := interp A m t (base A)
def sees (m t) := value A m t A.root

variable {A} {m : Nat} {i j : A.W} {U B : V A} {f : V A → V A}

theorem moveArr : live A.le (arr A U B) := fun _ _ e _ h _ b => h _ (A.trans e b)
theorem moveAll : live A.le (allT A m f) :=
  fun _ _ e _ h _ b => h _ (A.trans e b)

theorem valid {σ : Ctx A} (h : ∀ i, live A.le (σ i)) (m t) :
    live A.le (interp A m t σ) := by
  cases t with
  | var j => exact h _
  | arr _ _ => exact moveArr
  | all _ => exact moveAll

theorem baseOK (A : Frame) : ∀ i, live A.le (base A i) := fun _ _ _ _ _ => id
theorem up (A : Frame) (m t) : live A.le (value A m t) := valid (baseOK A) m t

theorem atOne (U B : V A) (i z q) :
    arr A U B i (use z q) ↔ ∀ j, A.le i j → U j z → B j q := by
  simp only [arr,use,ask,Slot.left,Slot.right,fitsOne]

theorem omitAt (U B : V A) (i z) :
    arr A U B i (omitArg z) ↔ ∀ j, A.le i j → B j z := by
  simp only [arr,omitArg,skip,Slot.left,Slot.right,fitsEmpty,true_implies]

theorem chooseAt {k z} (u : allT A m f i (need k z)) {X}
    (v : A.permits m i (label k) X) : f X i z := by
  rw [need,require] at u
  have h := u i (A.refl i) _ _ v
  rw [Slot.left,Slot.right] at h
  exact h (atLabel k)

end F17.PackageDepth
