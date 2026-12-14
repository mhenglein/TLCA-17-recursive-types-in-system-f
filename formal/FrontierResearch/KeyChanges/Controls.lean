import FrontierResearch.KeyChanges.Streams

/-! The actual Joint and Binary recovery maps also satisfy the
generic theorem on the same pair of raw keys. -/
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


open LocalCharges (tag)
variable {P : SetD} {G : SetD → Prop}

variable {K : SetD}

open SuccessorStep (program)
open TraceSubsets (monotone called)
open MarkerChanges (consFits)
variable {u' v' z' : Node}

open ProperArguments (allBad minimal)
variable {g : Node → Node}

open MarkerChanges (countGen countApp leafCount massOne massZero plainCount genGuard)
open ExactResources.Cost (addZero)
open ChargedTests (guarded basic)
open ChildChoices (line lineGuard)

def has (p : Bool) : Ty → Bool
  | .var _ => !p
  | .arr a b => has (!p) a || has p b
  | .all b => has p b

theorem singleAt {n} (o : t.ok n) (h : ∀ i < n, α i ≠ 0) (c : has p t) :
    ∃ x y w r, End (key 1) (key 3) w p α t x y r ∧ count 3 x = 0 ∧ count 1 y = 0 ∧
      guarded forest t x ∧ guarded forest t y := by
  induction t generalizing p α n with
  | var i =>
    cases p
    · refine ⟨_,_,_,_,.here (i:=i) rfl (h i o),?_⟩
      rw [key,key,countGen,countGen,massOne,massOne,leafCount,leafCount]
      exact ⟨rfl,rfl,trivial,trivial⟩
    contradiction
  | all b g =>
    have e : ∀ i < n+1, front (single 0) α i ≠ 0 := by
      rintro (_|i) a
      · exact ExactResources.singleNe _
      exact h i (by omega)
    obtain ⟨x,y,w,r,d,l,k,i,j⟩ := g o e c
    refine ⟨_,_,_,_,.poly (single 0) d,?_⟩
    rw [countGen,countGen,massOne,massOne,l,k]
    exact ⟨rfl,rfl,genGuard i _,genGuard j _⟩
  | arr a b f b₁ =>
    rw [Ty.ok] at o
    rw [has,Bool.or_eq_true] at c
    rcases c with g|g
    · obtain ⟨x,y,w,r₁,d,l,r,i,j⟩ := f o.1 h g
      have q (u) (e : guarded forest a u) : guarded forest (.arr a b)
          (forest.tm.code (single u) (line b 0 (leaf 0))) := by
        rw [guarded,forest.tm.left,forest.tm.right]
        exact ⟨(fitsMembers _ _).mp ((fitsOne (guarded forest a) _).mpr e),lineGuard _ _ _⟩
      refine ⟨_,_,_,_,.left 0 (line b 0 (leaf 0)) d,?_⟩
      rw [addZero,addZero,countApp,countApp,massOne,massOne,l,r,
        plainCount _ (by decide),plainCount _ (by decide)]
      exact ⟨rfl,rfl,q _ i,q _ j⟩
    obtain ⟨x,y,w,r₁,d,l,r,i,j⟩ := b₁ o.2 h g
    refine ⟨_,_,_,_,.right 0 d,?_⟩
    rw [countApp,countApp,massZero,massZero,l,r,guarded,guarded,forest.tm.left,forest.tm.left,
      forest.tm.right,forest.tm.right]
    exact ⟨rfl,rfl,⟨(fitsMembers _ _).mp (fitsEmpty _),i⟩,
      ⟨(fitsMembers _ _).mp (fitsEmpty _),j⟩⟩



def exercise (s t : Ty) (e d : Tm) :=
  ∃ u u' w₁ r₁ v, Request s u u' (key 1) (key 3) ∧
    End (key 1) (key 3) w₁ true blank s u u' r₁ ∧ trace forest e d u v ∧
    ∃ z z' k w r, Delivery s t e d u u' (key 1) (key 3) v z z' k w r

theorem exercises (a : Embeds 0 s t e d) (o : s.ok 0) (h : has true s) : exercise s t e d := by
  obtain ⟨x,y,w,r,g,l,j,i,b⟩ := singleAt (α:=blank) o (by intros;omega) h
  have c := request keyChange g (basic i o) (basic b o) j l
  obtain ⟨v,k⟩ := ExactResources.existsTrace forest a x
  exact ⟨x,y,w,r,v,c,g,k,deliver a c k⟩

open FiniteSpecialisation in
theorem controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨exercises ErasedArguments.joint (by simp [Joint.P,R,Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a]) rfl,
   exercises Binary.reader (by simp [Binary.F,R,Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a,bit,sel]) rfl,TraceSubsets.controls⟩

end F17.KeyChanges
