import FrontierResearch.PackageDepth.Frame
import FrontierResearch.PackageDepth.Floor

/-! The first frame is the BranchOffers family together with both constant options above label 7. -/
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
abbrev Space := Option (Pair × World)

def order : Space → Space → Prop
  | none,_ => True
  | some _,none => False
  | some (p,i),some (q,j) => p = q ∧ reaches i j

def read (X : Table Space) : View := ⟨X none,fun p i => X (some (p,i))⟩
def write (X : View) : Table Space
  | none => X.now
  | some (p,i) => X.high p i

theorem readWrite (X) : read (write X) = X := rfl
theorem writeRead (X) : write (read X) = X := by
  funext i
  rcases i with _|⟨_,_⟩ <;> rfl

def gate (m : Nat) : Space → Labels → Table Space → Prop
  | none,L,X => Floor.offer m L (read X)
  | some (p,_),L,X => Live (read X) ∧ (star p).permits L ((read X).high p)

variable {m n : Nat} {L : Labels} {V : Table Space} {i j k : Space}

theorem travel (h : order i j) (u : order j k) : order i k := by
  rcases i with _|⟨_,_⟩
  · trivial
  rcases j with _|⟨_,_⟩
  · cases h
  rcases k with _|⟨_,_⟩
  · cases u
  exact ⟨h.1.trans u.1,chain h.2 u.2⟩

theorem liveAt : live order V ↔ Live (read V) := by
  constructor
  · exact fun h => ⟨fun p => fun {i j} e => h (i := some (p,i)) (j := some (p,j)) ⟨rfl,e⟩,
      fun p => h (i := none) (j := some (p,none)) trivial⟩
  rintro h (_|⟨p,i⟩) (_|⟨q,j⟩) a z f
  · exact f
  · exact h.1 q (below j) z (h.2 q z f)
  · cases a
  obtain ⟨rfl,b⟩ := a
  exact h.1 p b z f

theorem pass (h : gate m i L V) (r : order i j) : gate m j L V := by
  rcases i with _|⟨p,i⟩
  · rcases j with _|⟨q,j⟩
    · exact h
    exact ⟨Floor.liveE h,Floor.remainsE q h⟩
  rcases j with _|⟨q,j⟩
  · cases r
  obtain ⟨rfl,_⟩ := r
  exact h

theorem swap (h : gate m i L V) (n) : ∃ U, gate n i L U := by
  rcases i with _|⟨q,j⟩
  · rcases h with (a|⟨k,rfl,b|⟨_,s,_⟩⟩)|a
    · exact ⟨_,.inl (.inl a)⟩
    · exact ⟨V,.inl (BranchOffers.oldChoice _ b)⟩
    · exact ⟨write (BranchOffers.select BranchOffers.emptyR),.inl
        (BranchOffers.keep n (BranchOffers.fewer s))⟩
    exact ⟨V,.inr a⟩
  exact ⟨V,h⟩

end Bottom

end F17.PackageDepth
