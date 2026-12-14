import FrontierResearch.MarkerChanges.Background

/-! The unchanged part can be thinned to *any* section
plus the encoder constants. -/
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


def Diff (p : Bool) (X : Test) (x : SetD) (u v : Node) :=
  if p then ¬ X.holds (plus x u) ∧ X.holds (plus x v)
  else X.holds (plus x u) ∧ ¬ X.holds (plus x v)

theorem signal (a : Embeds 0 s t e d) (g : Select e d f)
    (b : Bridge i j s t e d u u' v z v' k)
    (q : Diff true (J m s) x u u') :
    Diff true (J m t) (thin e f x) z v' := by
  simp only [Diff,if_true] at *
  constructor
  · intro h
    apply q.1
    apply (J m s).smaller _ (program a.decode m _ h)
    rintro w (c|rfl)
    · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.recover g x _ c)
    exact (called _ _ _).mpr ⟨_,b.decode,consFits.mpr ⟨.inr rfl,
      ExactResources.suppliesZero (fun _ v => .inl (.inl v)) b.auxiliary⟩⟩
  apply (J m t).smaller _ (program a.code m _ q.2)
  rintro w (c|rfl)
  · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.inside g x _ c)
  exact (called _ _ _).mpr ⟨_,b.encode,(fitsOne _ _).mpr (.inr rfl)⟩

theorem switch (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (b : Bridge 1 3 (T t) t e d (dummy 1) (dummy 3) v z v' k) (m) :
    Diff true (J (env m (J m t)) t) (thin e f (background t)) z v' :=
  signal a g b (by simp only [Diff,if_true];exact ⟨rejects _ _,accepts _ _⟩)

end F17.MarkerChanges
