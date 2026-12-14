import FrontierResearch.PackageDepth.Foundation
import FrontierResearch.PackageDepth.Pattern

/-! The initial family of disjoint pairs has the same four-label pattern as each later test. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
namespace Bottom
open ChoiceUnions (World Pair reaches here below chain key keyOK)
open BranchOffers (star View Live constant)
variable {m n : Nat} {L : Labels} {V : Table Space} {i j k : Space}

open ChoiceUnions (separate)
open BranchOffers (select allR one cleanPair misses hits seen)

theorem oneLabel (a : Nat) (k : a < 8) (h : gate m none L V) (u : fits L (single a)) :
    BranchOffers.options m a (read V) := by
  rcases h with h|⟨j,g,rfl,_⟩
  · exact BranchOffers.seen a h u
  have : a = j := (fitsOne _ _).mp u
  omega

def initial : Pattern floor where
  I := Pair
  tag := 4
  good := separate
  hit := ⟨cleanPair,misses⟩
  region C := write (BranchOffers.select C)
  atPoint p := some (p,none)
  localAt _ _ _ := Iff.rfl
  higher := by
    rintro C (_|⟨p,i⟩) z a
    · exact False.elim a
    exact ⟨p,a,rfl,ChoiceUnions.below _⟩
  closed := by rintro (_|⟨p,i⟩) g; rfl; cases g
  allLater := by rintro (_|⟨p,i⟩) g z; exact False.elim (g rfl);trivial
  persists C := liveAt.mpr (BranchOffers.liveSelect C)
  initial _ _ := id
  outer m := .inl (BranchOffers.allAt m)
  forced := by
    intro m L X v f
    rcases oneLabel (m := m) 7 (by decide) v f with
      (⟨h,_⟩|⟨_,e⟩|⟨h,_⟩|⟨h,_⟩)|⟨_,h,_⟩
    · omega
    · rw [← writeRead X,e];rfl
    all_goals omega
  test m b := .inl (BranchOffers.singleAt m b)
  singleOnly := by
    intro m L X v f
    rcases oneLabel (m := m) 6 (by decide) v f with
      (⟨h,_⟩|⟨h,_⟩|⟨_,b,e⟩|⟨h,_⟩)|⟨_,h,_⟩
    · omega
    · omega
    · exact ⟨b,by rw [← writeRead X,e];rfl⟩
    all_goals omega
  extra := by
    rintro k _ m (_|⟨p,i⟩) h
    · exact False.elim (h rfl)
    exact ⟨BranchOffers.liveSelect _,.inr ⟨4+k,by omega,rfl,False,rfl⟩⟩
  supply k h := .inl (BranchOffers.chosen (.inr ⟨rfl,by omega,rfl⟩))
  base := by
    intro k h m L X v f
    rcases oneLabel (m := m) (4+k) (by omega) v f with
      (⟨g,_⟩|⟨g,_⟩|⟨g,_⟩|⟨_,e|⟨p,w,e⟩⟩)|⟨g,_,e⟩
    · omega
    · omega
    · omega
    · exact ⟨_,(writeRead X).symm.trans (congrArg write e),fun _ ⟨_,u⟩ => False.elim u⟩
    · exact ⟨_,(writeRead X).symm.trans (congrArg write e),fun a _ =>
        False.elim (w (a p (.inr rfl)))⟩
    exact ⟨_,(writeRead X).symm.trans (congrArg write e),fun _ _ => g.symm⟩

end Bottom

end F17.PackageDepth
