import FrontierResearch.PackageDepth.Adjust

/-! Stability of the Mendler iterator is preserved through any number of extensions. -/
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
variable {A : Frame} {m k : Nat} {i j : Pt A} {U B X Y : Tab A} {L : Labels} {z : Node}

theorem mendAt (A : Frame) (m i z) :
    mend A m i z ↔ ∀ j, A.le i j → ∀ L Y, A.permits m j L Y →
      fits L (forest.ty.arg z) → fits (field A m Y Y j) (EmptyPath.requests forest z) →
      Y j (EmptyPath.lastNode forest z) := by
  constructor
  · exact fun h j e _ _ k f g => h j e _ _ k f _ (A.refl _) g
  exact fun h _ e _ _ k f _ u g => h _ (A.trans e u) _ _ (A.later k u) f g

theorem stableStep (a : Adjust A) : Stable (step A) M := by
  intro m z u
  unfold sees value at *
  rw [atIter,mendAt] at u ⊢
  rintro (_|⟨b,i⟩) e L X v f g
  · obtain ⟨Z,w,h,k⟩ := restricted (A := A) m v ⟨allowedOK v,g⟩ a
    rw [← k]
    exact u _ e _ _ w f h.2
  apply u _ e L X v f
  change fits (part A b (field (step A) 0 X X) i) _ at g
  change fits (part A b (field (step A) m X X) i) _
  rwa [partField] at g ⊢

def tower (A : Frame) : Nat → Frame
  | 0 => A
  | n+1 => step (tower A n)

def boxes (s : Ty) : Nat → Ty
  | 0 => s
  | n+1 => box (boxes s n)

theorem fitsBox {s : Ty} (o : s.ok 0) (n) : (boxes s n).ok 0 := by
  induction n with
  | zero => exact o
  | succ n h => exact LimitedOffers.okBox h

theorem mAbove (a : Adjust A) (h : Stable A M) (n) :
    Adjust (tower A n) ∧ Stable (tower A n) M := by
  induction n with
  | zero => exact ⟨a,h⟩
  | succ n p => exact ⟨adjustStep p.1,stableStep p.1⟩

theorem above {s : Ty} {e r} (v : Embeds 0 s M e r) (a : Adjust A) (h : Stable A M)
    {n k : Nat} (b : k ≤ n) : Stable (tower A n) (boxes s k) := by
  induction k generalizing n with
  | zero => exact lowerStable v (mAbove a h n).2
  | succ k p =>
    cases n with
    | zero => omega
    | succ n =>
      exact inheritStable (fitsBox v.source k) (p (n := n) (by omega))
        (p (n := n+1) (by omega))

end F17.PackageDepth
