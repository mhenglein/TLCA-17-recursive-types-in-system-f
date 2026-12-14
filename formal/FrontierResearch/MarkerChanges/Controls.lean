import FrontierResearch.MarkerChanges.Streams

/-! Both recovery and iteration examples have genuine
instances of the single-edit theorem at their own sources. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

variable {start : Bag Node}

open ExactResources (fits fitsOne fitsEmpty fitsAt sumZero sumOne)
open ChargedTests (transfers other equalBill)
open ChildChoices (sumFits)

open SuccessorStep (Policy Test SetD SetL Assign sub J call atType base codeEq trial
  allT arr layer layerJ handler payload needs trim trimmed)
open FiniteSpecialisation.Relative (T a)
open ChildChoices (copy up low plain plainLow noMark typeCopy applyCopy pull outside
  stamp point pushSet rename)
variable {m : Policy} {U X : Test} {σ : Assign} {x y : SetD}

open TraceRelabeling (priceAt priceAsk priceSkip imp choice)
open EmptyPath (emptyChoice)
open SuccessorStep (interp closed program)

open TraceSubsets (thin Select monotone called)
variable {f : Node → Node}

open SuccessorStep (run fewer)
open MarkedObservations (fitsMembers member)
variable {L : SetL} {w : Bag Nat} {V : Test}

variable {b : Ty} {τ : Assign} {r : List Bool}

open ProperArguments (several AtArgument Single Rows)


open ChildChoices (line lineGuard)
open ChargedTests (guarded basic)

def has (p : Bool) : Ty → Bool
  | .var _ => false
  | .arr a b => has (!p) a || has p b
  | .all b => (!p) || has p b

theorem plainCount (t) (g : i ≠ 0) : count i (line t 0 (leaf 0)) = 0 := by
  induction t with
  | var => exact leafCount _ _
  | arr _ _ _ ih => rw [line,countApp,massZero,ih]
  | all _ ih => rw [line,countGen,massOne,hit,if_neg g,ih]

theorem genGuard (g : guarded forest t z) (i) :
    guarded forest (.all t) (forest.ty.code (single i) z) := by
  rw [guarded,forest.ty.left,forest.ty.right]
  exact ⟨ExactResources.singleNe _,g⟩

theorem actual (c : has p t) :
    ∃ x y, Visible 1 3 p t x y ∧ count 3 x = 0 ∧ count 1 y = 0 ∧
      guarded forest t x ∧ guarded forest t y := by
  induction t generalizing p with
  | var => contradiction
  | all b h =>
    rw [has,Bool.or_eq_true] at c
    rcases c with g|g
    · cases p
      · refine ⟨_,_,.here _ 0 (line b 0 (leaf 0)),?_⟩
        rw [addZero,addZero,countGen,countGen,massOne,massOne,plainCount _ (by decide),
          plainCount _ (by decide)]
        exact ⟨rfl,rfl,genGuard (lineGuard _ _ _) _,genGuard (lineGuard _ _ _) _⟩
      contradiction
    obtain ⟨x,y,d,l,r,i,j⟩ := h g
    refine ⟨_,_,.poly (single 0) d,?_⟩
    rw [countGen,countGen,massOne,massOne,l,r]
    exact ⟨rfl,rfl,genGuard i _,genGuard j _⟩
  | arr a b f h =>
    rw [has,Bool.or_eq_true] at c
    rcases c with g|g
    · obtain ⟨x,y,d,l,r,i,j⟩ := f g
      have q (u) (e : guarded forest a u) : guarded forest (.arr a b)
          (forest.tm.code (single u) (line b 0 (leaf 0))) := by
        rw [guarded,forest.tm.left,forest.tm.right]
        exact ⟨(fitsMembers _ _).mp ((fitsOne (guarded forest a) _).mpr e),lineGuard _ _ _⟩
      refine ⟨_,_,.left 0 (line b 0 (leaf 0)) d,?_⟩
      rw [addZero,addZero,countApp,countApp,massOne,massOne,l,r,
        plainCount _ (by decide),plainCount _ (by decide)]
      exact ⟨rfl,rfl,q _ i,q _ j⟩
    obtain ⟨x,y,d,l,r,i,j⟩ := h g
    refine ⟨_,_,.right 0 d,?_⟩
    rw [countApp,countApp,massZero,massZero,l,r,guarded,guarded,forest.tm.left,forest.tm.left,
      forest.tm.right,forest.tm.right]
    exact ⟨rfl,rfl,⟨(fitsMembers _ _).mp (fitsEmpty _),i⟩,
      ⟨(fitsMembers _ _).mp (fitsEmpty _),j⟩⟩

def exercise (s t : Ty) (e d : Tm) :=
  ∃ x y v, Input 1 3 s x y ∧ count 3 x = 0 ∧ trace forest e d x v ∧
    ∀ v, trace forest e d x v → ∃ u u' k, Bridge 1 3 s t e d x y v u u' k

theorem exercises (a : Embeds 0 s t e d) (o : s.ok 0) (h : has true s) : exercise s t e d := by
  obtain ⟨x,y,g,l,r,i,j⟩ := actual h
  have b : Input 1 3 s x y := ⟨by decide,r,g,basic i o,basic j o⟩
  obtain ⟨v,c⟩ := ExactResources.existsTrace forest a x
  exact ⟨x,y,v,b,l,c,fun _ => connect a b l⟩

open FiniteSpecialisation in
theorem controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ⟨exercises ErasedArguments.joint (by simp [Joint.P,R,Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a]) rfl,
   exercises Binary.reader (by simp [Binary.F,R,Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Ty.ok,Ty.liftAt,FiniteSpecialisation.a,bit,sel]) rfl,TraceSubsets.controls⟩

end F17.MarkerChanges
