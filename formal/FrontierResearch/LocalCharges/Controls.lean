import FrontierResearch.LocalCharges.RowKey

/-! Exhibit a singleton demand in the two positive controls
and test its isolated charge on the actual encoder entry. -/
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

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}

variable {a : Ty} {u' v' q : Node} {l : List Bool}
open FiniteSpecialisation.Relative (T)
open MarkerChanges (dummy Station)

open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType layerJ handler payload sub codeEq)
open MarkerChanges (env plus root answer leafDistinct miss)
open ChildChoices (copy low up outside)
variable {m : Policy} {U : Test} {i j : Nat} {X Y : SetD} {f : Node → Node}

open MarkerChanges (countGen countApp leafCount massOne massZero massSum hit)
open ExactResources.Cost (addZero)
open TraceRelabeling (priceAt priceAsk priceSkip choice imp)

open MarkerChanges (has plainCount genGuard)
open ChargedTests (guarded basic)
open ChildChoices (line lineGuard)

theorem singleAt (c : has p t) :
    ∃ x y b z r, Place b 0 z p t x y r ∧ count 3 x = 0 ∧ count 1 y = 0 ∧
      guarded forest t x ∧ guarded forest t y := by
  induction t generalizing p with
  | var => contradiction
  | all b h =>
    rw [has,Bool.or_eq_true] at c
    rcases c with g|g
    · cases p
      · refine ⟨_,_,b,line b 0 (leaf 0),_,.here,?_⟩
        rw [addZero,addZero,countGen,countGen,massOne,massOne,plainCount _ (by decide),
          plainCount _ (by decide)]
        exact ⟨rfl,rfl,genGuard (lineGuard _ _ _) _,genGuard (lineGuard _ _ _) _⟩
      contradiction
    obtain ⟨x,y,b₁,z,r₁,d,l,r,i,j⟩ := h g
    refine ⟨_,_,_,_,_,.poly (single 0) d,?_⟩
    rw [countGen,countGen,massOne,massOne,l,r]
    exact ⟨rfl,rfl,genGuard i _,genGuard j _⟩
  | arr a b f h =>
    rw [has,Bool.or_eq_true] at c
    rcases c with g|g
    · obtain ⟨x,y,b₁,z,r₁,d,l,r,i,j⟩ := f g
      have q (u) (e : guarded forest a u) : guarded forest (.arr a b)
          (forest.tm.code (single u) (line b 0 (leaf 0))) := by
        rw [guarded,forest.tm.left,forest.tm.right]
        exact ⟨(fitsMembers _ _).mp ((fitsOne (guarded forest a) _).mpr e),lineGuard _ _ _⟩
      refine ⟨_,_,_,_,_,.left 0 (line b 0 (leaf 0)) d,?_⟩
      rw [addZero,addZero,countApp,countApp,massOne,massOne,l,r,
        plainCount _ (by decide),plainCount _ (by decide)]
      exact ⟨rfl,rfl,q _ i,q _ j⟩
    obtain ⟨x,y,b₁,z,r₁,d,l,r,i,j⟩ := h g
    refine ⟨_,_,_,_,_,.right 0 d,?_⟩
    rw [countApp,countApp,massZero,massZero,l,r,guarded,guarded,forest.tm.left,forest.tm.left,
      forest.tm.right,forest.tm.right]
    exact ⟨rfl,rfl,⟨(fitsMembers _ _).mp (fitsEmpty _),i⟩,
      ⟨(fitsMembers _ _).mp (fitsEmpty _),j⟩⟩


def exercise (s t : Ty) (e d : Tm) :=
  ∃ u u' a q l v, Input 1 3 s u u' ∧ count 3 u = 0 ∧ Place a 0 q true s u u' l ∧
    trace forest e d u v ∧ ∃ x y k b z r, Bridge 1 3 s t e d u u' v x y k ∧
      clean t x ∧ Place b 0 z true t x y r ∧ ∀ h, localBill b z h = localBill a q h

theorem exercises (a : Embeds 0 s t e d) (o : s.ok 0) (h : has true s) : exercise s t e d := by
  obtain ⟨x,y,b,q,p,g,l,r,i,j⟩ := singleAt h
  have b' : Input 1 3 s x y := ⟨by decide,r,visible g,basic i o,basic j o⟩
  obtain ⟨v,c⟩ := ExactResources.existsTrace forest a x
  exact ⟨x,y,b,q,p,_,b',l,g,actual a b' l g c⟩

open FiniteSpecialisation in
theorem controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨exercises ErasedArguments.joint (by simp [Joint.P,R,Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a]) rfl,
   exercises Binary.reader (by simp [Binary.F,R,Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a,bit,sel]) rfl,TraceSubsets.controls⟩

end F17.LocalCharges
