import FrontierResearch.PackageDepth.Upper

/-! The stronger induction hypothesis for M keeps all initial conclusions while reducing an arbitrary closed answer. -/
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

def Holds (A : Frame) (m : Nat) (l : Bag Node) (Y : V A) :=
  live A.le Y ∧ fits (field A m Y Y A.root) l

def Adjust (A : Frame) :=
  ∀ (l : Bag Node) (Y : V A), Holds A 0 l Y →
    ∃ Z, Holds A 4 l Z ∧ Z A.root = Y A.root ∧ Inc A Z Y

def meet (A : Frame) (P Q : V A) : V A := fun i x => P i x ∧ Q i x

variable {l : Bag Node}
theorem meetHeld {P Q : V A} (p : Holds A m l P) (q : Holds A m l Q) :
    Holds A m l (meet A P Q) := by
  refine ⟨fun _ _ e _ u => ⟨p.1 e _ u.1,q.1 e _ u.2⟩,(fitsMembers _ _).mpr ?_⟩
  intro z b
  rw [fieldAt]
  intro j e L X v f g
  have h (Y : V A) (a : Holds A m l Y) (r : Inc A (meet A P Q) Y) :
      Y j (BranchOffers.ret z) :=
    (fieldAt _ _ _ _ _ _).mp ((fitsMembers _ _).mp a.2 _ b) j e _ _ v f
      ⟨includeBag (variance (same _ _) r j) g.1,g.2⟩
  exact ⟨h _ p (fun _ _ t => t.1),h _ q (fun _ _ t => t.2)⟩

theorem partLayer (A : Frame) (m b) (X : Tab A) :
    part A b (layer (step A) m X) = layer A (mode b) (part A b X) := by
  have h := partOf A m b (T a) (front X (base (step A)))
  rw [atH,atH,partFront] at h
  exact h

theorem partField (A : Frame) (m b) (X Y : Tab A) :
    part A b (field (step A) m X Y) = field A (mode b) (part A b X) (part A b Y) := by
  apply partAll
  intro P
  simp only [partArr,partLayer]

theorem eachHeld (h : Holds (step A) m l Y) (b : Side) :
    Holds A (mode b) l (part A b Y) := by
  refine ⟨fun i j e => h.1 (i := some (b,i)) (j := some (b,j)) ⟨rfl,e⟩,?_⟩
  rw [← partField A m]
  exact atLater (A := step A) (U := field (step A) m Y Y) moveAll
    ((step A).first (some (b,A.root))) h.2

def trim (A : Frame) (Y : Tab A) (P : V A) : Tab A
  | none => Y none
  | some (none,i) => Y (some (none,i))
  | some (some b,i) => meet A (part A (some b) Y) P i

def shares (A : Frame) (Y : Tab A) :=
  ∀ z, (∀ b, chosen b → Y (some (b,A.root)) z) → Y (some (none,A.root)) z

theorem smaller (A : Frame) (Y : Tab A) (P) : Inc (step A) (trim A Y P) Y := by
  rintro (_|⟨_|b,i⟩) _ v
  · exact v
  · exact v
  exact v.1

theorem goodTrim (h : Holds (step A) 0 l Y) (a : Adjust A) :
    ∃ Z, live (reach A) Z ∧ Z none = Y none ∧ Inc (step A) Z Y ∧ shares A Z ∧
      ∀ b, Holds A (mode b) l (part A b Z) := by
  obtain ⟨P,w,e,k⟩ := a _ _ (eachHeld h none)
  have r (b) : Holds A (mode b) l (part A b (trim A Y P)) := by
    cases b with
    | none => exact eachHeld h none
    | some b => exact meetHeld (eachHeld h (some b)) w
  refine ⟨trim A Y P,?_,rfl,smaller _ _ _,?_,r⟩
  · rintro (_|⟨b,i⟩) j g z v
    · rcases j with _|⟨_|b,j⟩
      · exact v
      · exact h.1 ((step A).first _) _ v
      refine ⟨h.1 ((step A).first _) _ v,w.1 (A.first j) z ?_⟩
      rw [e]
      exact h.1 ((step A).first _) _ v
    rcases j with _|⟨c,j⟩
    · cases g
    obtain ⟨rfl,d⟩ := g
    exact (r b).1 d z v
  intro z f
  exact k A.root z (f (some true) (by simp [chosen])).2

end F17.PackageDepth
