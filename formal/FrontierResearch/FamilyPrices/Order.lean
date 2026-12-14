import FrontierResearch.FamilyPrices.Pair

/-! One guarded coordinate suffices. With all private prices zero, stopping earlier in the paid coordinate succeeds and stopping later fails. -/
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

open TraceRelabeling (require ask skip nextNode)
open FiniteSpecialisation.Relative (T)
variable {t : Ty} {e d : Tm}

def zero (V W : Web) : Tariff V W := fun _ _ => 0

theorem forced (c : Tariff V W) {l} (k : l ≠ 0) (b σ a z v r) :
    read c (.all b) σ (require W z v) (require V l a) r ↔
    read c b (front (rate c) σ) v a r := by
  rw [readAll]
  simp [require,Slot.left,Slot.right,k]

theorem endLeft (c : Tariff V W) (s t σ b a r) :
    read c (.arr s t) σ b (skip V a) r ↔ read c t σ (W.tm.result b) a r := by
  rw [readArr]
  simp [skip,Slot.left,Slot.right]

theorem one (c : Tariff V W) (s t σ a b x y r) :
    read c (.arr s t) σ (ask W y b) (ask V x a) r ↔
      ∀ i, read c s σ y x i → read c t σ b a (r+i) := by
  rw [readArr]
  simp [ask,Slot.left,Slot.right,allIn,atOne]

theorem stop (c : Tariff V W) {l} (k : l ≠ 0) (t σ z b p a r) :
    read c (T t) σ (require W z (W.tm.code b p)) (TraceRelabeling.start V l a) r ↔
      r = c a p := by
  rw [T,TraceRelabeling.start,forced _ k,endLeft,Slot.right]
  rfl

theorem missed (c : Tariff V W) {l} (k : l ≠ 0) (t σ z p u x y a r) :
    ¬read c (T t) σ (TraceRelabeling.start W z p) (nextNode V l u x y a) r := by
  rw [T,nextNode,TraceRelabeling.start,forced _ k,readArr]
  simp only [skip,ask,Slot.left,Slot.right,oneSupply,allIn]
  intro g
  have no (v : W.D) (h : member v 0) : False :=
    (fitsMembers _ _).mp (fitsEmpty (nothing _)) _ h
  have f (i : Int) : r + i = c y p := g i (fun _ h => False.elim (no _ h))
  have j := f 0
  have b := f 1
  omega

theorem togetherSteps {l u} (k : l ≠ 0) (m : u ≠ 0) (σ p q x y z v j i)
    (P : Prop) (h : ∀ r, read (zero V W) t σ q p r ↔ P ∧ r = 0) (r) :
    read (zero V W) (T t) σ (nextNode W j i z v q) (nextNode V l u x y p) r ↔
      P ∧ r = 0 := by
  simp only [T,nextNode,forced _ k,one,RAlg,forced _ m,endLeft,show ∀ q, W.tm.result (skip W q) = q from
    fun q => W.tm.right _ q]
  have key : ∀ j, read (zero V W) ((t.liftAt 0).liftAt 0)
      (front (rate (zero V W)) (front (rate (zero V W)) σ)) q p j ↔ P ∧ j = 0 := by
    simp only [read,front,weak]
    exact h
  simp only [key]
  change (∀ i : Int, (∀ j, P ∧ j = (0 : Int) → i+j = 0) → r+i = 0) ↔ _
  by_cases a : P
  · simp [a]
  simp only [a,false_and,false_implies,implies_true,true_implies,iff_false]
  intro all
  have j := all 0
  have b := all 1
  omega

end F17.FamilyPrices
