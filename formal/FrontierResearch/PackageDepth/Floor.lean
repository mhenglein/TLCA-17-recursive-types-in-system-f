import FrontierResearch.BranchOffers.Result

namespace F17.PackageDepth.Floor

open F17.BranchOffers
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)

variable {p q : Pair} {R : Type} [Cost R]
variable {m i : Nat} {L : Pred Nat} {V : View}

def full : View := ⟨fun _ => True,fun _ => constant True⟩

def offer (m : Nat) (L : Pred Nat) (V : View) :=
  permit m L V ∨ ∃ i : Nat, 8 ≤ i ∧ L = label i ∧
    (V = select emptyR ∨ V = full)

def allE (m : Nat) (f : View → View) : View :=
  let h := fun p => allT (star p) (fun X => (f (start X)).high p)
  ⟨fun z => (∀ p, h p none z) ∧
    ∀ L V, offer m L V → fits L (forest.ty.arg z) →
      (f V).now (forest.ty.result z),h⟩

def payloadE (m) (X : View) := allE m (fun Z => implies Z X)
def handleE (m) (U A : View) :=
  allE m (fun X => implies (implies X U)
    (implies (implies X A) (implies (payloadE m X) A)))
def layerE (m) (U : View) := allE m (fun A => implies (handleE m U A) A)
def fieldE (m) (U Y : View) :=
  allE m (fun X => implies (implies X U) (implies (layerE m X) Y))
def foldE (m) (U : View) := fieldE m U U
def mendE (m) := allE m (fun Y => implies (foldE m Y) Y)

theorem remainsE (p) (v : offer m L V) :
    (star p).permits L (V.high p) := by
  rcases v with v|⟨i,hi,rfl,rfl|rfl⟩
  · exact remains p v
  · exact .inr ⟨i,by omega,rfl,False,rfl⟩
  · exact .inr ⟨i,by omega,rfl,True,rfl⟩

theorem liveE (v : offer m L V) : Live V := by
  rcases v with v|⟨i,hi,rfl,rfl|rfl⟩
  · exact permitLive v
  · exact liveSelect _
  · exact ⟨fun _ => fun _ _ h => h,fun _ _ _ => trivial⟩

end F17.PackageDepth.Floor
