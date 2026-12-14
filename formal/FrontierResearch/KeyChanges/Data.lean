import FrontierResearch.KeyChanges.Policy

/-! The guarded request is separated from the entire data
set. Its omission enables the least predicate at empty labels. -/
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



noncomputable def index := ProperArguments.key
noncomputable def data (t : Ty) (i : Nat) (v : Node) :=
  cell t (index i v) v (answer (index i v)) 0
noncomputable def item (t : Ty) (i : Nat) (v : Node) :=
  root (data t i v) (answer (index i v))
noncomputable def rows (t : Ty) (B : Rows) : SetD :=
  fun z => ∃ i v, B i v ∧ z = item t i v
noncomputable def gates (t : Ty) (B : Rows) : SetD :=
  plus (fun z => ∃ i v, B i v ∧ z = data t i v) (gate 5)
noncomputable def inputs (t B) := plus (rows t B) (dummy 5)

theorem returned {L g} :
    call (atType (rows t B) L) g z ↔
      ∃ i v, B i v ∧ z = answer (index i v) ∧ g (data t i v) := by
  constructor
  · rintro ⟨k,⟨l,⟨i,v,w,h⟩,_⟩,q⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact ⟨i,v,w,u,(fitsOne _ _).mp q⟩
  rintro ⟨i,v,w,rfl,g⟩
  exact ⟨_,⟨0,⟨i,v,w,rfl⟩,fitsEmpty _⟩,(fitsOne _ _).mpr g⟩

theorem returnedAll {L g} : call (atType (inputs t B) L) g z ↔
    call (atType (rows t B) L) g z ∨ z = leaf 0 ∧ g (gate 5) := by
  constructor
  · rintro ⟨k,⟨l,(h|h),d⟩,q⟩
    · exact .inl ⟨_,⟨_,h,d⟩,q⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inr ⟨u,(fitsOne _ _).mp q⟩
  rintro (⟨k,⟨l,h,d⟩,q⟩|⟨rfl,w⟩)
  · exact ⟨_,⟨_,.inl h,d⟩,q⟩
  exact ⟨_,⟨0,.inr rfl,fitsEmpty _⟩,(fitsOne _ _).mpr w⟩

theorem delivered {L g r p} :
    SuccessorStep.out (gates t B) L g r p z →
      (∃ i v, z = answer (index i v) ∧ g (point t (index i v) v)) ∨ z = leaf 0 ∧ L 5 := by
  rintro ⟨b,⟨c,⟨d,⟨k,(⟨i,v,_,h⟩|h),e⟩,a⟩,_⟩,_⟩
  · obtain ⟨rfl,h₁⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inl ⟨i,v,(codeEq forest.tm (codeEq forest.tm h₁).2).2,(fitsOne _ _).mp a⟩
  obtain ⟨rfl,h₁⟩ := codeEq forest.ty h
  exact .inr ⟨(codeEq forest.tm (codeEq forest.tm (codeEq forest.tm h₁).2).2).2,
    (fitsOne _ _).mp e⟩

theorem skips (t B m) : (J m (T t)).holds (rows t B) := by
  rw [layerJ]
  intro L Y _ g h
  have f : (arr SuccessorStep.least (J m t)).holds (first t (matrix B)) := by
    intro S n
    rw [imageAt]
    apply (J _ _).smaller _ (J _ _).empty
    rintro _ ⟨_,⟨i,w,_⟩,_⟩
    exact False.elim (n _ w)
  apply Y.smaller _ (h _ _ (m.all _) _ f _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  obtain ⟨i,v,k,rfl,w⟩ := returned.mp u
  exact ⟨0,⟨0,⟨_,⟨0,w,fitsEmpty _⟩,
    (fitsOne _ _).mpr ⟨_,v,⟨i,k,rfl⟩,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

end F17.KeyChanges
