import FrontierResearch.PackageDepth.Tree

/-! A choice made at the new root is still available in each child, including the label 3 used for copying. -/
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
variable {A : Frame} {m : Nat} {i j : A.W} {U B X Y : V A}

variable {v : Tab A} {L : Labels} {k : Nat}

theorem optionOK (h : options A m k v) : live (reach A) v := by
  rcases h with (⟨_,rfl⟩|⟨_,rfl|rfl⟩|⟨_,b,rfl⟩|⟨_,rfl⟩|⟨_,b,rfl⟩)|⟨_,rfl⟩
  · exact reachSpread (A.valid (keyOK _ 0))
  all_goals first | exact selectOK _ _ | exact fun _ _ _ _ => id

theorem allowedOK (h : allows A m L v) : live (reach A) v := by
  rcases h with ⟨_,a⟩|⟨_,_,a⟩
  · exact a
  exact optionOK a

theorem follow (h : allows A m L v) (b : Side) (i) :
    A.permits (mode b) i L (part A b v) := by
  apply A.later _ (A.first i)
  rcases h with ⟨rfl,u⟩|⟨k,rfl,o⟩
  · exact A.any (fun _ _ e => u (i := some (b,_)) (j := some (b,_)) ⟨rfl,e⟩)
  have l := A.large
  rcases o with (⟨rfl,rfl⟩|⟨s,rfl|rfl⟩|⟨s,d,rfl⟩|⟨s,rfl⟩|⟨s,d,rfl⟩)|⟨s,rfl⟩
  · exact keyOK _ _
  all_goals
    try simp only [slot,changeAt] at s
    exact A.extra _ _ (by omega) _

theorem followAt {i j : Pt A} (h : offers A m i L v) (u : reach A i j) :
    offers A m j L v := by
  rcases i with _|⟨b,i⟩
  · rcases j with _|⟨c,j⟩
    · exact h
    exact ⟨allowedOK h,follow h c j⟩
  rcases j with _|⟨c,j⟩
  · cases u
  obtain ⟨rfl,e⟩ := u
  exact ⟨h.1,A.later h.2 e⟩

theorem coverAt {i : Pt A} (h : offers A m i L v) :
    ∃ j U, reach A i j ∧ offers A m j L U ∧ ∀ z, U j z := by
  have k (b : Side) (j : A.W) (a : reach A i (some (b,j))) :
      ∃ w U, reach A i w ∧ offers A m w L U ∧ ∀ z, U w z := by
    obtain ⟨y,U,d,g,r⟩ := A.cover (followAt h a).2
    exact ⟨some (b,y),spread A U,reachTrans a ⟨rfl,d⟩,
      ⟨reachSpread (A.valid g),g⟩,r⟩
  rcases i with _|⟨b,j⟩
  · exact k none A.root trivial
  exact k b j (reachSelf _ _)

theorem replace {i : Pt A} (h : offers A m i L v) (n) :
    ∃ U, offers A n i L U := by
  rcases i with _|⟨b,j⟩
  · rcases h with g|⟨k,rfl,u|⟨s,_⟩⟩
    · exact ⟨_,.inl g⟩
    · exact ⟨_,.inr ⟨_,rfl,.inl u⟩⟩
    exact ⟨_,.inr ⟨k,rfl,.inl (.inr (.inl ⟨s.imp And.right And.right,.inl rfl⟩))⟩⟩
  exact ⟨v,h⟩

abbrev step (A : Frame) : Frame where
  W := Pt A
  root := none
  le := reach A
  refl := reachSelf A
  trans := reachTrans
  first _ := trivial
  permits := offers A
  any := by
    rintro m (_|⟨b,i⟩) V h
    · exact .inl ⟨rfl,h⟩
    exact ⟨h,A.any (fun j k e => h (i := some (b,j)) (j := some (b,k)) ⟨rfl,e⟩)⟩
  valid := by
    rintro m (_|⟨b,i⟩) L V h
    · exact allowedOK h
    exact h.1
  later := followAt
  common := ⟨_,fun _ => .inr ⟨3,rfl,.inl (.inl ⟨rfl,rfl⟩)⟩⟩
  fresh := A.fresh + 4
  large := by omega
  extra _ k h b := .inr ⟨k,rfl,.inl (.inr (.inr (.inr (.inr ⟨h,b,rfl⟩))))⟩
  cover := coverAt
  matchAt := replace

end F17.PackageDepth
