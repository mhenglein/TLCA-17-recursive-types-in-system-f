import FrontierResearch.MarkerChanges.Results

/-! Exclude the new label only at the visible type slots.
Changes underneath a variable preserve that exclusion. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}


def clear (l : Bag Nat) := fits (fun i => i ≠ 3) l

noncomputable def clean : Ty → Node → Prop
  | .var _, _ => True
  | .arr a b, q => fits (clean a) (forest.tm.arg q) ∧ clean b (forest.tm.result q)
  | .all b, q => clear (forest.ty.arg q) ∧ clean b (forest.ty.result q)

theorem hiddenStep (c : clean t x) (h : Change 1 3 p x y) (a : ¬ Visible 1 3 p t x y) :
    clean t y := by
  induction t generalizing x y p with
  | var => trivial
  | arr u v i j =>
    rw [clean] at c ⊢
    rcases MarkerChanges.termView h with ⟨k,g⟩|⟨⟨l,m,r,d,h₁,h₂⟩,q⟩
    · rw [k] at c
      refine ⟨c.1,j c.2 g (fun b => a ?_)⟩
      rw [← forest.tm.eta x,← forest.tm.eta y,k]
      exact .right _ b
    rw [h₁,q,MarkerChanges.consFits] at c
    rw [h₂,MarkerChanges.consFits]
    refine ⟨⟨i c.1.1 d (fun b => a ?_),c.1.2⟩,c.2⟩
    rw [← forest.tm.eta x,← forest.tm.eta y,h₁,h₂,q]
    exact .left _ _ b
  | all u i =>
    rw [clean] at c ⊢
    rcases MarkerChanges.typeView h with ⟨k,g⟩|⟨⟨l,m,r,⟨e,rfl,rfl⟩,h₁,h₂⟩,q⟩
    · rw [k] at c
      refine ⟨c.1,i c.2 g (fun b => a ?_)⟩
      rw [← forest.ty.eta x,← forest.ty.eta y,k]
      exact .poly _ b
    exfalso
    apply a
    rw [← forest.ty.eta x,← forest.ty.eta y,h₁,h₂,q]
    cases p
    · exact .here _ _ _
    contradiction

theorem prior (g : clean t v) (h : Hidden 1 3 t v x) : clean t x := by
  induction h with
  | refl => exact g
  | next _ f a ih => exact hiddenStep ih f a

open TraceRelabeling (flat flatOne flatAdd imageAdd imageOne)
def recolor (i : Nat) := single (if i = 3 then 1 else i)
noncomputable def wash := TraceRelabeling.map id recolor

theorem washed (t x) : clean t (wash.term x) := by
  induction t generalizing x with
  | var => trivial
  | arr a b i j =>
    rw [← forest.tm.eta x,wash.arrow,clean,forest.tm.left,forest.tm.right]
    refine ⟨?_,j _⟩
    rw [ChildChoices.copies]
    exact (fitsMembers _ _).mpr (fun _ _ => i _)
  | all a i =>
    rw [← forest.ty.eta x,wash.poly,clean,forest.ty.left,forest.ty.right]
    refine ⟨?_,i _⟩
    change fits (fun i => i ≠ 3) (TraceRelabeling.image (fun i => if i = 3 then 1 else i) _)
    rw [ChildChoices.copies]
    refine (fitsMembers _ _).mpr (fun i _ => ?_)
    split <;> omega

end F17.LocalCharges
