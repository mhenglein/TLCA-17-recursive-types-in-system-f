import FrontierResearch.ChildChoices.Identity

/-! The selected outputs have one free price for each plan.
Repricing the spine will pin their whole terminal tokens. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}
variable {B C : Matrix} {r : Node → Node}

variable {v : SetD} {b : Node → Node} {R : Test} {S Y : SetD}
open TraceSubsets (passed sameName inside monotone)
open scoped ChargedTests
open ChargedTests (guarded rigid fixed basic market freeRates forces price Prices bill amount Plan standard)
open ExactResources (weight weightZero weightOne weightSum singleNe)
open EmptyPath (emptyPath)


theorem copyLine (t i z) : copy t (line t i z) = line t (2*i) z := by
  unfold copy
  induction t with
  | var => rfl
  | arr a t _ ih =>
    rw [line,rename,forest.tm.left,forest.tm.right,TraceRelabeling.imageNil,ih,line]
  | all t ih =>
    rw [line,rename,forest.ty.left,forest.ty.right,TraceRelabeling.imageOne,ih,line]

theorem lineGuard (t i z) : guarded forest t (line t i z) := by
  induction t with
  | var => trivial
  | arr a t _ ih =>
    rw [guarded,line,forest.tm.right,forest.tm.left]
    exact ⟨fun q v => False.elim ((fitsMembers _ _).mp (fitsEmpty (nothing _)) _ v),ih⟩
  | all t ih =>
    rw [guarded,line,forest.ty.left,forest.ty.right]
    exact ⟨singleNe _,ih⟩

open TraceRelabeling (priceAt priceAsk priceSkip imp choice)
open ChargedTests (weak labelZero)
open EmptyPath (emptyChoice)

theorem inputPrice (h : rigid forest t (copy t y)) (x) :
    rigid forest (T t) (source t x y) := by
  let m := market (freeRates forest)
  have fmt : source t x y = require forest 0 (ask forest
      (require forest (single (markAt x)) (ask forest (ask forest x (copy t y))
        (skip forest (skip forest (column x))))) (column x)) := rfl
  intro r
  rw [fmt]
  unfold ChargedTests.test T RAlg
  have w (X P : Value Node Int) :
      ChargedTests.interp (market (freeRates forest)) ((t.liftAt 0).liftAt 0)
        (front X (front P (ExactResources.empty Node Int))) =
        ChargedTests.test (market (freeRates forest)) t :=
    (ChargedTests.weak _ _ _ _ _).trans (ChargedTests.weak _ _ _ _ _)
  simp only [priceAt,priceAsk,priceSkip,w]
  rw [emptyChoice]
  change (∀ P : Value Node Int, ∀ j, choice m (single (markAt x))
    (fun X => imp (imp (X x) (ChargedTests.test m t (copy t y))) (P (column x))) j →
    P (column x) (r+j)) ↔ _
  have fixedAt (P : Value Node Int) (j) :
      choice m (single (markAt x))
        (fun X => imp (imp (X x) (ChargedTests.test m t (copy t y))) (P (column x))) j ↔
        P (column x) j := by
    have cost : ∀ k, ChargedTests.test m t (copy t y) k ↔ k = 0 := h
    constructor
    · intro v
      have f := v _ _ (.inr ⟨rfl,rfl⟩) 0 ((ExactResources.oneSupply _ _ _).mpr rfl)
      simp only [Int.add_zero] at f
      simpa using f 0 (fun i (e : i = 0) => (cost _).mpr (by omega))
    rintro a L X (rfl|⟨rfl,rfl⟩) k u
    · exact False.elim ((ExactResources.oneSupply _ _ _).mp u)
    rw [ExactResources.oneSupply] at u
    have r : k = 0 := u
    intro l e
    have p := (cost _).mp (e 0 rfl)
    rwa [r,show l = 0 by omega,Int.add_zero,Int.add_zero]
  simp only [fixedAt]
  constructor
  · intro v;simpa using v (fun _ i => i = 0) 0 rfl
  rintro rfl P j p;simpa

theorem rigidLine (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Select e d f) (x i z) :
    rigid forest t (q t f x (line t i z)) := by
  apply forces a (g _)
  apply inputPrice
  rw [copyLine]
  exact basic (lineGuard _ _ _) o

end F17.ChildChoices
