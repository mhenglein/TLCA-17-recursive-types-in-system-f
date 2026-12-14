import FrontierResearch.BranchOffers.Thin

/-! An initially admissible answer can be reduced while keeping the same initial tokens. Every conclusion common to the disjoint branches then holds together at a single overlapping branch. -/
namespace F17.BranchOffers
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

variable {L : Pred Nat} {Y : View}

def shares (Y : View) := ∃ b, ¬separate b ∧
  ∀ z, (∀ p, separate p → Y.high p none z) → Y.high b none z

theorem guarded {i} (o : old i Y) : shares Y := by
  rcases o with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,p,rfl⟩|⟨_,rfl|⟨b,h,rfl⟩⟩
  · exact ⟨bad,hits,fun _ v => v cleanPair misses⟩
  · exact ⟨bad,hits,fun _ _ => trivial⟩
  · refine ⟨bad,hits,fun z h => False.elim ?_⟩
    have k : cleanPair = p := h _ misses
    have f : ChoiceUnions.cut (fun _ => False) = p := h _ (ChoiceUnions.clean _)
    have w : True = False := congrFun (congrArg Prod.fst (k.trans f.symm)) (fun _ => True)
    exact w.mp trivial
  · exact ⟨bad,hits,fun _ v => v cleanPair misses⟩
  exact ⟨b,h,fun _ _ => Or.inr rfl⟩

def small (l : Bag Node) (Y : View) : View := ⟨Y.now,core l Y.now⟩

theorem minimalView (l Y) : Live (small l Y) :=
  ⟨fun p => sound _ _ p,fun p => starts _ _ p⟩

theorem adjust {l : Bag Node} (v : permit 0 L Y) (h : fits (fold 0 Y).now l) :
    ∃ Z, permit 0 L Z ∧ Z.now = Y.now ∧ shares Z ∧ fits (fold 0 Z).now l := by
  rcases v with ⟨rfl,r⟩|⟨i,rfl,o|⟨e,a,_⟩⟩
  · let Z := small l Y
    refine ⟨Z,.inl ⟨rfl,minimalView _ _⟩,rfl,extension _ _,(fitsMembers _ _).mpr ?_⟩
    intro z g
    have b := (fitsMembers _ _).mp h z g
    apply check
    · exact fun p => (fitsMembers _ _).mp (closed l Y.now p).2.2 z g
    intro K X a f t
    have sub : Incl Z Y := by
      refine ⟨fun _ w => w,fun p => minimal l Y.now p (Y.high p)
        ⟨r.1 p,r.2 p,?_⟩⟩
      exact included (fun _ u => u.1 p) h
    exact fire (U := Y) (A := Y) (m := 0) b a f ⟨included (mapUp (sameV X) sub) t.1,t.2⟩
  · exact ⟨Y,oldChoice _ o,rfl,guarded o,h⟩
  omega

end F17.BranchOffers
