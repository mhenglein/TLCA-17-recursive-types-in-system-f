import FrontierResearch.LimitedOffers.Shape

/-! The only occurrence charged to the outer answer is the return of each request. Changing the tariff counts those requests with multiplicity. -/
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

open ChargedTests (standard freeRates zeros Prices bill amount rigid labelZero price)
open scoped ChargedTests
open ExactResources (weight weightOne)
open EmptyPath (requests lastNode)
open EarlierChoice (block)
open FiniteSpecialisation.Relative (b)

theorem zerosAt {k t} (o : Ty.ok k t) (f : Prices forest)
    (h : ∀ j, j < k → ∀ x, f j x = 0) :
    bill (freeRates forest) t (standard forest t) f = fun _ => 0 := by
  induction t generalizing k f with
  | var i => exact funext (h i o)
  | arr u v l r =>
    funext z
    simp only [bill,standard,r o.2 f h,l o.1 f h,labelZero,Int.sub_zero]
  | all u g =>
    have e : ∀ j, j < k+1 → ∀ x, front (fun _ => 0) f j x = 0 := by
      rintro (_|j) a x
      · rfl
      exact h j (by omega) _
    funext z
    simp only [bill,standard,show (freeRates forest).term = (fun _ => 0) from rfl,
      show (freeRates forest).label = (fun _ => 0) from rfl,g o _ e,labelZero,Int.sub_zero,ite_self]

noncomputable def ret (x : Node) :=
  forest.tm.result (forest.tm.result (forest.ty.result x))

theorem blockBill (o : s.ok 0) (f : Node → Int) (x : Node) :
    bill (freeRates forest) (block s) (standard forest (block s))
      (front f (zeros forest)) x = f (ret x) := by
  let σ := front (fun _ => 0) (front f (zeros forest))
  have k : ∀ j, j < 1 → ∀ x, σ j x = 0 := by
    rintro (_|j) h x
    · rfl
    omega
  have l := zerosAt (show Ty.ok 1 (.arr a s) from ⟨by simp [Ty.ok,a],Stream.larger o⟩) σ k
  have r := zerosAt (show Ty.ok 1 (T a) from by simp [Ty.ok,T,a,RAlg,P,Ty.liftAt]) σ k
  have h : bill (freeRates forest) (.arr (.arr a s) (.arr (T a) b))
      (standard forest _) σ (forest.ty.result x) = f (ret x) := by
    rw [bill]
    change bill _ (.arr (T a) b) (standard forest _) σ _ -
      weight (fun z => bill _ (.arr a s) (standard forest _) σ z) _ = _
    rw [bill]
    change f (ret x) - weight (fun z => bill _ (T a) (standard forest _) σ z) _ -
      weight (fun z => bill _ (.arr a s) (standard forest _) σ z) _ = _
    rw [l,r,labelZero,labelZero,Int.sub_zero,Int.sub_zero]
  rw [block,bill]
  split
  · exact h
  rw [show (freeRates forest).label = fun _ => 0 from rfl,labelZero,Int.sub_zero]
  exact h

variable {q : Node}

theorem equation (o : s.ok 0) (e : forest.ty.arg q = 0)
    (h : rigid forest (box s) q) (f : Node → Int) :
    f (lastNode forest q) = weight (fun x => f (ret x)) (requests forest q) := by
  let π : ChargedTests.Plan forest (box s) := (f,standard forest (.arr (block s) a))
  have b := (price h (freeRates forest) π 0).mp ((h 0).mpr rfl)
  have w := bill.eq_3 (freeRates forest) (zeros forest) q (.arr (block s) a) π
  rw [if_pos e] at w
  have b := (b.trans w).trans (bill.eq_2 _ _ _ (block s) a _)
  change 0 = f (lastNode forest q) - weight (fun x =>
    bill (freeRates forest) (block s) (standard forest _) (front f (zeros forest)) x)
      (requests forest q) at b
  simp only [blockBill o] at b
  exact Int.sub_eq_zero.mp b.symm

theorem unique (o : s.ok 0) (e : forest.ty.arg q = 0) (h : rigid forest (box s) q) :
    ∃ x, requests forest q = single x ∧ ret x = lastNode forest q := by
  classical
  obtain ⟨x,g⟩ := EmptyPath.one _ (equation o e h (fun _ => 1)).symm
  have k := equation o e h (fun y => if y = lastNode forest q then 1 else 0)
  rw [g,weightOne,if_pos rfl] at k
  refine ⟨_,g,?_⟩
  apply Classical.byContradiction
  intro n
  rw [if_neg n] at k
  omega

end F17.LimitedOffers
