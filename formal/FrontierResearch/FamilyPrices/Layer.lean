import FrontierResearch.FamilyPrices.Pair

/-! A private price may depend arbitrarily on both endpoints. Different depths can start at different initial tokens. -/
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

open MarkedObservations (Heads guard ask skip atom initialToken pair iterate)
open FiniteSpecialisation.Relative (T)
variable {H K : Heads} (c : Tariff H.w K.w)

theorem bind (t σ a b r) :
    read c (.all t) σ (guard K b) (guard H a) r ↔
      read c t (front (rate c) σ) b a r := by
  rw [readAll]
  simp only [MarkedObservations.guard,Slot.left,Slot.right,ExactResources.singleNe,false_implies,and_true]

theorem skipAt (s t σ a b r) :
    read c (.arr s t) σ (skip K b) (skip H a) r ↔ read c t σ b a r := by
  rw [readArr]
  simp [skip,Slot.left,Slot.right]

theorem askAt (s t σ a b x y r) :
    read c (.arr s t) σ (ask K y b) (ask H x a) r ↔
      ∀ i, read c s σ y x i → read c t σ b a (r+i) := by
  rw [readArr]
  simp [ask,Slot.left,Slot.right,allIn,atOne]

theorem start {t : Ty} {k} (o : t.ok k) (σ : Nat → Fee H.w K.w)
    (a : ∀ i, i < k → σ i = rate c) (r) :
    read c t σ (initialToken K t) (initialToken H t) r ↔ r = c (atom H 0) (atom K 0) := by
  induction t generalizing k σ with
  | var i =>
    rw [initialToken,initialToken,read,test,a i o]
    rfl
  | arr _ _ _ h =>
    rw [initialToken,initialToken,skipAt,h o.2 _ a]
  | all _ h =>
    rw [initialToken,initialToken,bind]
    apply h o
    rintro (_|i) e
    · rfl
    exact a i (by omega)

def step (H : Heads) (x y p : H.w.D) :=
  guard H (ask H (guard H (ask H (skip H p) (skip H (skip H x)))) y)

theorem nextAt (t : Ty) (p q z σ) (h : ∀ r, read c t σ q p r ↔ r = z) (x y u v r) :
    read c (T t) σ (step K u v q) (step H x y p) r ↔
    r = c y v - (c x u - z) := by
  simp only [T,step,bind,askAt,RAlg,skipAt]
  have key : ∀ j, read c ((t.liftAt 0).liftAt 0)
      (front (rate c) (front (rate c) σ)) q p j ↔ j = z := by
    simp only [read,front,weak]
    exact h
  simp only [key,forall_eq]
  change (∀ i : Int, i + z = c x u → r + i = c y v) ↔ _
  constructor
  · intro a
    have g := a (c x u - z) (by omega)
    omega
  intro a i g
  omega

end F17.FamilyPrices
