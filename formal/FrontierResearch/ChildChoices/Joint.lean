import FrontierResearch.ChildChoices.Maps

/-! A proper domain demand must itself vary in both coordinates,
even if the child coordinate changes only a type label. -/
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

open EmptyPath (absent step emptySlot)
variable {a₀ a₁ a₂ a₃ : Node} {l : Policy} {σ : Assign}

open TraceRelabeling (imageAdd imageOne imageNil)
open ExactResources (trace consB)

def belowSpine (P : SetD) : Ty → Node → Prop
  | .var _, _ => False
  | .arr _ t, x =>
      (∃ y, member y (forest.tm.arg x) ∧ P y) ∨ belowSpine P t (forest.tm.result x)
  | .all t, x => belowSpine P t (forest.ty.result x)

def mixed (a b c d : Link forest forest) : SetD := fun z =>
  (a.term z ≠ b.term z ∨ c.term z ≠ d.term z) ∧
  (a.term z ≠ c.term z ∨ b.term z ≠ d.term z)

variable {a' b' c' d' : Link forest forest}

theorem separateBag (k : Bag Node) (h : ∀ z, member z k → ¬ mixed a' b' c' d' z) :
    image a'.term k + image d'.term k = image b'.term k + image c'.term k := by
  obtain ⟨l,rfl⟩ := listRep k
  induction l with
  | nil => rfl
  | cons z l ih =>
    have k := h z ⟨_,rfl,List.mem_cons_self⟩
    have s : single (a'.term z) + single (d'.term z) =
        single (b'.term z) + single (c'.term z) := by
      by_cases e : a'.term z = b'.term z ∧ c'.term z = d'.term z
      · rw [e.1,e.2]
      have l : a'.term z ≠ b'.term z ∨ c'.term z ≠ d'.term z :=
        Classical.or_iff_not_imp_left.mpr (fun u p => e ⟨Classical.byContradiction u,p⟩)
      have f : a'.term z = c'.term z := Classical.byContradiction fun p => k ⟨l,.inl p⟩
      have g : b'.term z = d'.term z := Classical.byContradiction fun p => k ⟨l,.inr p⟩
      rw [f,g,ExactResources.Cost.comm]
    have v := ih (fun u a => h u (by
      obtain ⟨r,k,w⟩ := a
      exact ⟨z::r,by rw [← consB,k,consB],List.mem_cons_of_mem _ w⟩))
    have e (a b c d : Bag Node) : a+b+(c+d) = a+c+(b+d) := by
      rw [← ExactResources.Cost.assoc,ExactResources.Cost.assoc a b c,
        ExactResources.Cost.comm b c,← ExactResources.Cost.assoc,ExactResources.Cost.assoc]
    rw [← consB,imageAdd,imageAdd,imageAdd,imageAdd,imageOne,imageOne,imageOne,imageOne,e,s,v,e]

theorem separate (h : ¬ belowSpine (mixed a' b' c' d') t z) :
    square t (a'.term z) (b'.term z) (c'.term z) (d'.term z) := by
  induction t generalizing z with
  | var => trivial
  | arr a t _ ih =>
    rw [← forest.tm.eta z,a'.arrow,b'.arrow,c'.arrow,d'.arrow,square,
      forest.tm.left,forest.tm.left,forest.tm.left,forest.tm.left,
      forest.tm.right,forest.tm.right,forest.tm.right,forest.tm.right]
    exact ⟨separateBag _ (fun u v p => h (.inl ⟨u,v,p⟩)),ih (fun p => h (.inr p))⟩
  | all t ih =>
    rw [← forest.ty.eta z,a'.poly,b'.poly,c'.poly,d'.poly,square,
      forest.ty.right,forest.ty.right,forest.ty.right,forest.ty.right]
    exact ih h

theorem joint (o : t.ok 0) (a : Embeds 0 (T t) t e d)
    (k : trace forest e d (sample t) z) {i j : Key} (w : i ≠ j) :
    belowSpine (mixed (exchange t i i) (exchange t i j) (exchange t j i) (exchange t j j)) t z := by
  obtain ⟨f,g,r⟩ := allMaps o a k
  have h := notSquare o a g i.1 j.1 (leaf i.2) (leaf j.2)
    (fun e => w (Prod.ext e.1 (congrArg Prod.fst e.2)))
  change ¬ square t (q t f (entryAt t i) (entryAt t i)) (q t f (entryAt t i) (entryAt t j))
      (q t f (entryAt t j) (entryAt t i)) (q t f (entryAt t j) (entryAt t j)) at h
  rw [r,r,r,r] at h
  exact Classical.byContradiction fun l => h (separate l)

end F17.ChildChoices
