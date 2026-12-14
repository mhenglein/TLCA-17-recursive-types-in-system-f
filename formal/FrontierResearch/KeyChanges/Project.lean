import FrontierResearch.KeyChanges.Rows

/-! Any rejected subset of a pack contains the selected
marker token, and yields a rejected subset in each row. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open SuccessorStep (SetD SetL Test Assign Policy J base arr allT sub call atType needs interp)
open MarkerChanges (Diff plus contra result choiceAt)
variable {m : Policy} {U R : Test} {σ : Assign} {X Y : SetD}

open MarkerChanges (root answer dummy gate leafDistinct)
open FiniteSpecialisation.Relative (T)
open ChildChoices (copy up low plain plainLow typeCopy applyCopy pull point below)
open ProperArguments (room Rows several offers keyEq)
open TraceSubsets (Select thin)
variable {f : Node → Node} {i : Nat} {B : Rows}

open SuccessorStep (layerJ handler payload codeEq)
open ProperArguments (matrix)
open ChildChoices (first imageAt)
open ExactResources (nothing)



theorem itemEq {i j x y} (h : item t i x = item t j y) : i = j ∧ x = y := by
  have p := (codeEq forest.tm (codeEq forest.ty h).2).2
  exact keyEq (ChildChoices.inject (Nat.succ.inj (congrArg Prod.fst p)))

theorem distinct : item t i x ≠ dummy 5 := by
  intro h
  exact leafDistinct _ (codeEq forest.tm (codeEq forest.ty h).2).2

noncomputable def readRow (t : Ty) (f : Node → Node) (X : SetD) : Rows :=
  fun i z => X (f (item t i z))

theorem subset (a : Embeds 0 (T t) t e d) (g : Select e d f) (p : Pivot t e d v)
    (s : sub X (pack t e f v B)) (i) : sub (readRow t f X i) (B i) := by
  intro z k
  rcases s _ k with (h|⟨q,⟨j,y,b,rfl⟩,c⟩)|h
  · exact False.elim (ExactResources.singleNe _ ((ExactResources.costOnly a (g _) 0).mp h).symm)
  · obtain ⟨rfl,rfl⟩ := itemEq (ExactResources.inject a g c)
    exact b
  have l := (g (item t i z)).1
  rw [h] at l
  exact False.elim (distinct (ExactResources.singleEq ((ExactResources.costOnly a p.traceAt _).mp l)))

theorem rebuildRows (h : sub X (pack t e f v B)) :
    sub X (pack t e f v (readRow t f X)) := by
  intro z k
  rcases h _ k with (c|⟨_,⟨i,y,_,rfl⟩,rfl⟩)|g
  · exact .inl (.inl c)
  · exact .inl (.inr ⟨_,⟨i,y,k,rfl⟩,rfl⟩)
  exact .inr g

theorem minus (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) (B : Rows) :
    (J (mid m) t).holds (thin e f (rows t B)) :=
  (TraceSubsets.preserved a g _ _).mpr (skips _ _ _)

def projects (m : Policy) (t : Ty) (f : Node → Node) (X : SetD) (B : Rows) :=
  ∀ i, sub (readRow t f X i) (B i) ∧ ¬ (J m t).holds (readRow t f X i) ∧
    (ProperArguments.minimal (J m t) (B i) → readRow t f X i = B i)

theorem projection (a : Embeds 0 (T t) t e d) (g : Select e d f) (p : Pivot t e d v)
    (h : sub X (pack t e f v B)) (n : ¬ (J (mid m) t).holds X) :
    X v ∧ projects m t f X B := by
  constructor
  · apply Classical.byContradiction;intro c
    apply n
    apply (J _ _).smaller _ (minus a g m B)
    rintro z w
    exact (h _ w).resolve_right (fun eq => c (eq ▸ w))
  intro i
  have s := subset a g p h i
  have r : ¬ (J m t).holds (readRow t f X i) :=
    fun u => n ((J _ _).smaller (rebuildRows h) ((packed a g p _ _).mpr ⟨i,u⟩))
  exact ⟨s,r,fun j => j.2 _ s r⟩

end F17.KeyChanges
