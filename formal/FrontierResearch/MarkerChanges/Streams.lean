import FrontierResearch.MarkerChanges.Route

/-! The negative universal is fixed even before choosing
the background traces. Only its use can depend on them. -/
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


noncomputable def active (m : Policy) (t : Ty) := env (several m) (J (several m) t)

def tests (m : Policy) (t : Ty) (e d : Tm) (b : Ty) (σ : Assign) (x : SetD) :=
  ∀ g, Select e d g → ∃ a j τ y φ r,
    AtArgument (active m t) (J (several m) t) a j τ y b 0 σ x ∧
    Single m t e g a j τ y φ r (active m t)

theorem streams (a : Embeds 0 (T t) t e d)
    (h : Boundary (several m) (J (several m) t) b w z y τ L) :
    tests m t e d b τ (plus (atType y L) z) := by
  intro g u
  have walk := ProperArguments.descendAt (ambient:=active m t) a u
    (b:=b) (k:=0) (σ:=τ) (x:=plus (atType y L) z)
    (D:=id) (ρ:=id) (m:=m) (fun _ _ => rfl) h.bad
  have f : ∀ Y, ProperArguments.allBad (J m t) Y →
      outside (J (several m) t) (ProperArguments.widen m t e g Y) := by
    intro Y c
    exact ⟨ProperArguments.pack t e g Y,fun v => by
      obtain ⟨i,p⟩ := (ProperArguments.disjunction a u m _).mp v
      exact c _ p,.inr (fun _ q => q)⟩
  obtain ⟨_,_,_,_,_,k,l⟩ := walk (fun Y q => h.other _ (f Y q))
  obtain ⟨_,j,_,r,p⟩ := ProperArguments.commonAt l
  exact ⟨_,_,_,_,_,_,k,ProperArguments.singleRuleAt a u r j p⟩

structure Station (t : Ty) (e d : Tm) (v u u' : Node) (k : Bag Node)
    (b : Ty) (w : Bag Nat) (z : Node) (r : List Bool) : Prop where
  bridge : Bridge 1 3 (T t) t e d (dummy 1) (dummy 3) v u u' k
  place : Place b w z true t u u' r
  useAll : ∀ f, Select e d f → ∀ m,
    let X := thin e f (background t)
    Diff true (J (active m t) t) X u u' ∧
    ∃ y τ L, Use (active m t) b w z y τ true t u u' r X base ∧
      Boundary (several m) (J (several m) t) b w z y τ L ∧
      tests m t e d b τ (plus (atType y L) z)

theorem station (a : Embeds 0 (T t) t e d) (q : trace forest e d (dummy 1) v) :
    ∃ u u' k b w z r, Station t e d v u u' k b w z r := by
  obtain ⟨u,u',k,h⟩ := connect a (dummyInput t) (dummyCount (by decide)) q
  obtain ⟨b,w,z,r,g⟩ := choose h.visible
  refine ⟨_,_,_,_,_,_,_,h,g,?_⟩
  intro f c m
  have p := switch a c h (several m)
  obtain ⟨y,τ,L,l,j⟩ := route g (σ:=base) p
  exact ⟨p,_,_,_,l,j,streams a j⟩

end F17.MarkerChanges
