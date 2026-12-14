import FrontierResearch.PackageDepth.Held

/-! After reducing the answer on a selected copy, every added request can use both copies with the original answer. -/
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

variable {l : Bag Node}

theorem oldShares (u : old A k Y) : shares A Y := by
  rcases u with ⟨_,rfl⟩|⟨_,rfl|rfl⟩|⟨_,b,rfl⟩|⟨_,rfl⟩|⟨_,b,rfl⟩
  · exact fun _ v => v (some true) (by simp [chosen])
  · exact fun _ v => v (some true) (by simp [chosen])
  · exact fun _ _ => trivial
  · intro z h
    have i : some true = b := h _ (by simp [chosen])
    have j : some false = b := h _ (by simp [chosen])
    exact False.elim (Bool.false_ne_true (Option.some.inj (j.trans i.symm)))
  · exact fun _ _ => trivial
  exact fun _ h => h (some true) (by simp [chosen])

theorem onBoth (u : shares A Y) (h : live (reach A) Y) (z)
    (g : arr (step A) (select A chosen) Y none z) :
    arr (step A) (select A both) Y none z := by
  rintro (_|⟨_|b,i⟩) e f
  · exact g _ e f
  · apply h (i := some (none,A.root)) (j := some (none,i)) ⟨rfl,A.first _⟩
    exact u _ (fun b a => g (some (b,A.root)) trivial
      ((fitsMembers _ _).mpr (fun _ _ => a)))
  exact g (some (some b,i)) e ((fitsMembers _ _).mpr (fun _ _ => by
    show chosen (some b);simp [chosen]))

theorem restore (m) {Z : Tab A} (h : Holds (step A) 0 l Y)
    (p : live (reach A) Z) (eq : Z none = Y none) (k : Inc (step A) Z Y)
    (u : shares A Z) (r : ∀ b, Holds A (mode b) l (part A b Z)) :
    Holds (step A) m l Z := by
  refine ⟨p,(fitsMembers _ _).mpr ?_⟩
  intro z b
  rw [fieldAt]
  rintro (_|⟨c,j⟩) e L X v f g
  · have a := (fitsMembers _ _).mp h.2 z b
    rw [fieldAt] at a
    rw [eq]
    rcases classify (A := A) (i := none) (m := m) v with t|⟨_,i,rfl,w,rfl⟩
    · exact a _ e _ _ t f ⟨includeBag (variance (same _ _) k _) g.1,
        includeBag (thin _ (same _ _) _) g.2⟩
    have y : Inc (step A) (select A chosen) (select A both) := by
      rintro (_|⟨_,_⟩) _ v
      · exact v
      trivial
    exact a _ e _ _ (more (w.imp And.right And.right)) f
      ⟨includeBag (variance (same _ _) k _) (includeBag (onBoth u p) g.1),
        includeBag (thin _ y _) g.2⟩
  have a := (fitsMembers _ _).mp (r c).2 z b
  rw [← partField A m] at a
  change field (step A) m Z Z (some (c,A.root)) z at a
  rw [fieldAt] at a
  exact a (some (c,j)) ⟨rfl,A.first j⟩ L X v f g

theorem adjustAbove (a : Adjust A) (m) (h : Holds (step A) 0 l Y) :
    ∃ Z, Holds (step A) m l Z ∧ Z none = Y none ∧ Inc (step A) Z Y := by
  obtain ⟨Z,p,e,k,u,r⟩ := goodTrim h a
  exact ⟨Z,restore m h p e k u r,e,k⟩

theorem adjustStep (a : Adjust A) : Adjust (step A) := fun _ _ h => adjustAbove a 4 h

theorem restricted (m) (v : offers A 0 none L Y) (h : Holds (step A) 0 l Y) (a : Adjust A) :
    ∃ Z, offers A m none L Z ∧ Holds (step A) m l Z ∧ Z none = Y none := by
  rcases v with ⟨rfl,_⟩|⟨i,rfl,o|⟨e,_⟩⟩
  · obtain ⟨Z,p,e,_⟩ := adjustAbove a m h
    exact ⟨_,.inl ⟨rfl,p.1⟩,p,e⟩
  · exact ⟨_,oldAt _ o,restore m h h.1 rfl (same _ _) (oldShares o) (eachHeld h),rfl⟩
  simp [changeAt] at e

end F17.PackageDepth
