import FrontierResearch.PackageDepth.Typing

/-! Use two copies with test 4 and one with test 0. A single selected copy can never cover both copies with test 4. -/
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

abbrev Side := Option Bool
def mode : Side → Nat | none => 0 | some _ => 4
def chosen (b : Side) := b ≠ none

abbrev Pt (A : Frame) := Option (Side × A.W)
abbrev Tab (A : Frame) := Table (Pt A)

def reach (A : Frame) : Pt A → Pt A → Prop
  | none,_ => True
  | some _,none => False
  | some (b,i),some (c,j) => b = c ∧ A.le i j

def part (A : Frame) (b : Side) (T : Tab A) : V A := fun j => T (some (b,j))

def spread (A : Frame) (V : V A) : Tab A
  | none => nothing _
  | some (_,j) => V j

theorem reachSelf (A : Frame) (i) : reach A i i := by
  rcases i with _|⟨_,j⟩
  · trivial
  exact ⟨rfl,A.refl j⟩

theorem reachTrans {i j k : Pt A} (h : reach A i j) (g : reach A j k) : reach A i k := by
  rcases i with _|⟨_,i⟩
  · trivial
  rcases j with _|⟨_,j⟩
  · cases h
  rcases k with _|⟨_,k⟩
  · cases g
  exact ⟨h.1.trans g.1,A.trans h.2 g.2⟩

theorem reachSpread (h : live A.le U) : live (reach A) (spread A U) := by
  rintro (_|⟨b,i⟩) j g z f
  · exact False.elim f
  rcases j with _|⟨_,j⟩
  · cases g
  exact h g.2 z f

def select (A : Frame) (C : Side → Prop) : Tab A
  | none => nothing _
  | some (b,_) => fun _ => C b

theorem selectOK (A : Frame) (C) : live (reach A) (select A C) := by
  rintro (_|⟨b,i⟩) j g z f
  · exact False.elim f
  rcases j with _|⟨c,j⟩
  · cases g
  exact g.1 ▸ (show C b from f)

def nilR (_ : Side) := False
def both (_ : Side) := True
def only (b c : Side) := c = b

noncomputable def key (A : Frame) : V A := Classical.choose A.common
theorem keyOK (A : Frame) (m) : A.permits m A.root (label 3) (key A) :=
  Classical.choose_spec A.common m

def slot (A : Frame) (k : Nat) := k = A.fresh ∨ k = A.fresh+1
def old (A : Frame) (k : Nat) (v : Tab A) :=
  (k = 3 ∧ v = spread A (key A)) ∨
  (slot A k ∧ (v = select A nilR ∨ v = select A both)) ∨
  (k = A.fresh + 2 ∧ ∃ b, v = select A (only b)) ∨
  (k = A.fresh + 3 ∧ v = select A both) ∨
  (A.fresh + 4 ≤ k ∧ ∃ b, v = constT _ b)

def changeAt (A : Frame) (m k : Nat) :=
  (m = 4 ∧ k = A.fresh) ∨ (m = 5 ∧ k = A.fresh + 1)
def options (A : Frame) (m k : Nat) (v : Tab A) :=
  old A k v ∨ changeAt A m k ∧ v = select A chosen

def allows (A : Frame) (m : Nat) (L : Labels) (v : Tab A) :=
  (L = nothing _ ∧ live (reach A) v) ∨ ∃ k, L = label k ∧ options A m k v

def offers (A : Frame) (m : Nat) : Pt A → Labels → Tab A → Prop
  | none,L,v => allows A m L v
  | some (b,i),L,v => live (reach A) v ∧ A.permits (mode b) i L (part A b v)

end F17.PackageDepth
