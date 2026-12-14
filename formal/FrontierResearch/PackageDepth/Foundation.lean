import FrontierResearch.PackageDepth.Ground

/-! Every label admitted on a star offers one predicate covering all tokens at some reachable point. -/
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

theorem labelAt (p : Pair) (k : Nat) (b : ChoiceUnions.Tip) :
    ∃ X, (star p).permits (label k) X ∧ ∀ z, X (some b) z := by
  have t : ChoiceUnions.persistent (constant True) := fun _ _ f => f
  match k with
  | 0 => exact ⟨_,.inl (ChoiceUnions.choose (i := 0) (ChoiceUnions.markedOK _) rfl),
      fun _ _ => trivial⟩
  | 1 => exact ⟨_,.inl (ChoiceUnions.choose (i := 1) t (.inl trivial)),fun _ => trivial⟩
  | 2 => exact ⟨_,.inl (ChoiceUnions.choose (i := 2) t (.inl trivial)),fun _ => trivial⟩
  | 3 => exact ⟨_,.inl (ChoiceUnions.choose (i := 3) (keyOK b) ⟨_,rfl⟩),fun _ => rfl⟩
  | k+4 => exact ⟨_,.inr ⟨k+4,by omega,rfl,True,rfl⟩,fun _ => trivial⟩

theorem coverAt (h : gate m i L V) : ∃ j U, order i j ∧ gate m j L U ∧ ∀ z, U j z := by
  have r (p : Pair) (b : ChoiceUnions.Tip) (a : order i (some (p,some b))) :
      ∃ j U, order i j ∧ gate m j L U ∧ ∀ z, U j z := by
    have f : L = nothing _ ∨ ∃ k, L = label k := by
      rcases (pass h a).2 with ⟨_,e|⟨k,e,_⟩⟩|⟨k,_,e,_⟩
      · exact .inl e
      · exact .inr ⟨_,e⟩
      exact .inr ⟨_,e⟩
    have g : ∃ X, (star p).permits L X ∧ ∀ z, X (some b) z := by
      rcases f with rfl|⟨k,rfl⟩
      · exact ⟨_,(star p).all (constant True) (fun _ _ e => e),fun _ => trivial⟩
      exact labelAt p k b
    obtain ⟨X,v,w⟩ := g
    exact ⟨_,write (BranchOffers.start X),a,
      ⟨⟨fun _ => (star p).legal v,fun _ _ e => False.elim e⟩,v⟩,w⟩
  rcases i with _|⟨p,_|b⟩
  · exact r BranchOffers.bad (0,false) trivial
  · exact r p (0,false) ⟨rfl,below _⟩
  exact r p b ⟨rfl,here _⟩

abbrev floor : Frame where
  W := Space
  root := none
  le := order
  refl := by
    rintro (_|⟨_,j⟩)
    · trivial
    exact ⟨rfl,here j⟩
  trans := travel
  first _ := trivial
  permits := gate
  any := by
    rintro m (_|⟨p,j⟩) X h
    · exact .inl (.inl ⟨rfl,liveAt.mp h⟩)
    exact ⟨liveAt.mp h,(star p).all _ ((liveAt.mp h).1 p)⟩
  valid := by
    rintro m (_|⟨p,j⟩) L X h
    · exact liveAt.mpr (Floor.liveE h)
    exact liveAt.mpr h.1
  later := pass
  common := ⟨write BranchOffers.basic,fun m => .inl (BranchOffers.basicAt m)⟩
  fresh := 8
  large := by decide
  extra := by
    intro m k h b
    by_cases e : b
    · rw [show b = True from propext (iff_true_intro e)]
      exact .inr ⟨_,h,rfl,.inr rfl⟩
    rw [show b = False from propext (iff_false_intro e)]
    exact .inr ⟨_,h,rfl,.inl rfl⟩
  cover := coverAt
  matchAt := swap

end Bottom

end F17.PackageDepth
