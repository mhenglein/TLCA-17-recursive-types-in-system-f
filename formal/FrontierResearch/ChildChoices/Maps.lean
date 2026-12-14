import FrontierResearch.ChildChoices.Square

/-! Vary both coordinates independently on a single trace. -/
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
open TraceRelabeling (flatOne flatNil imageAdd imageOne imageNil)
open ExactResources (trace)
abbrev Key := Nat × Nat
noncomputable def entryAt (t : Ty) (i : Key) := line t i.1 (leaf i.2)


noncomputable def sample (t : Ty) :=
  require forest 0 (ask forest
    (require forest (single 1)
      (ask forest (ask forest (line t 0 (leaf 0)) (line t 2 (leaf 2)))
        (skip forest (skip forest (leaf 1)))))
    (leaf 1))

noncomputable def exchange (t : Ty) (i j : Key) : Link forest forest :=
  TraceRelabeling.map
    (fun n => if n = 0 then i.2 else if n = 1 then stamp (entryAt t i) else if n = 2 then j.2 else 0)
    (fun n => single (if n = 0 then i.1 else if n = 1 then markAt (entryAt t i) else if n = 2 then 2*j.1 else 0))

theorem lineMap (a : Link forest forest) {i j : Nat} (h : a.label i = single j) (t x) :
    a.term (line t i x) = line t j (a.term x) := by
  induction t with
  | var => rfl
  | arr _ b _ ih => rw [line,a.arrow,imageNil,ih,line]
  | all _ ih => rw [line,a.poly,flatOne,h,ih,line]

theorem sampleMap (t i j) :
    (exchange t i j).term (sample t) = source t (entryAt t i) (entryAt t j) := by
  let a := exchange t i j
  have r : a.label 0 = single i.1 := rfl
  have s : a.label 2 = single (2*j.1) := rfl
  have c : a.term (leaf 0) = leaf i.2 := TraceRelabeling.replaceLeaf _ _ _
  have d : a.term (leaf 1) = column (entryAt t i) := TraceRelabeling.replaceLeaf _ _ _
  have e : a.term (leaf 2) = leaf j.2 := TraceRelabeling.replaceLeaf _ _ _
  change a.term _ = _
  unfold sample source gate point column entryAt
  simp only [require,ask,skip,a.poly,a.arrow,imageOne,imageNil,flatOne,flatNil,
    lineMap a r,lineMap a s,c,d,e,copyLine]
  rfl

theorem sourceEq {u} (h : source t x y = source t z u) : x = z ∧ y = u := by
  have k := codeEq forest.tm (codeEq forest.ty h).2
  have e : gate t x y = gate t z u := ExactResources.singleEq k.1
  have b : point t x y = point t z u :=
    ExactResources.singleEq (codeEq forest.tm (codeEq forest.ty e).2).1
  exact ⟨columnEq k.2,copied t (codeEq forest.tm b).2⟩

theorem entryEq {i j} (o : t.ok 0) (a : Embeds 0 (T t) t e d)
    (h : entryAt t i = entryAt t j) : i = j := by
  obtain ⟨f,_,u⟩ := ExactResources.embedding forest a
  have l := distinct o a (f:=f) (fun p => (u p).1) h
  exact Prod.ext l.1 (congrArg Prod.fst l.2)

theorem allMaps (o : t.ok 0) (a : Embeds 0 (T t) t e d)
    (k : trace forest e d (sample t) z) :
    ∃ f, Select e d f ∧ ∀ i j,
      q t f (entryAt t i) (entryAt t j) = (exchange t i j).term z := by
  classical
  let D (w : Node) (i j) := w = source t (entryAt t i) (entryAt t j)
  obtain ⟨s,_,u⟩ := ExactResources.embedding forest a
  have choose (w : Node) : ∃ b, trace forest e d w b ∧
      ∀ i j, D w i j → b = (exchange t i j).term z := by
    by_cases l : ∃ i j, D w i j
    · obtain ⟨i,j,r⟩ := l
      have c := TraceRelabeling.maps (exchange t i j) k
      rw [sampleMap,← r] at c
      refine ⟨_,c,?_⟩
      intro i' j' m
      have l := sourceEq (r.symm.trans m)
      rw [entryEq o a l.1, entryEq o a l.2]
    exact ⟨_,(u w).1,fun i j h => False.elim (l ⟨i,j,h⟩)⟩
  exact ⟨fun w => (choose w).choose,fun w => (choose w).choose_spec.1,
    fun i j => (choose _).choose_spec.2 i j rfl⟩

end F17.ChildChoices
