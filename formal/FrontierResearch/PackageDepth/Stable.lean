import FrontierResearch.PackageDepth.Thin

/-! Stability shifts by one level. The new map need only pass at the old test 4 root to cover the second copy. -/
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

def Stable (A : Frame) (s : Ty) := ∀ m : Nat, ∀ z, sees A m s z → sees A 0 s z
def Fails (A : Frame) (s : Ty) (z : Node) :=
  sees A 4 s z ∧ sees A 5 s z ∧ ¬sees A 0 s z

variable {s t : Ty}

theorem lowerStable {e r} (v : Embeds 0 s t e r) (h : Stable A t) : Stable A s := by
  intro n z b
  obtain ⟨q,k⟩ := ExactResources.existsTrace forest v z
  exact (through v k A 0).mpr (h n _ ((through v k A n).mp b))

theorem child (A : Frame) (m t b z) :
    value (step A) m t (some (b,A.root)) z ↔ sees A (mode b) t z :=
  iff_of_eq (congrFun (congrFun (partValue A m b t) A.root) z)

theorem moreMap (m) (h : Stable A s) (z)
    (g : arr (step A) (select A chosen) (value (step A) m s) none z) :
    arr (step A) (select A both) (value (step A) m s) none z := by
  rintro (_|⟨b,i⟩) w f
  · exact g _ w f
  have t := g (some (some true,A.root)) trivial ((fitsMembers _ _).mpr
    (fun _ _ => show chosen (some true) from by simp [chosen]))
  have v : sees A 4 s (forest.tm.result z) := (child A m s (some true) _).mp t
  apply up (step A) m s (i := some (b,A.root)) (j := some (b,i)) ⟨rfl,A.first _⟩
  apply (child A m s b _).mpr
  cases b
  · exact h 4 _ v
  exact v

theorem toBase (h : Stable (step A) s) (m) : Inc (step A) (value (step A) m s) (value (step A) 0 s) := by
  rintro (_|⟨b,i⟩) z u
  · exact h m z u
  rwa [laterValue A 0 m]

theorem sameField (h : Stable A s) (hs : Stable (step A) s) (m Y) :
    Inc (step A) (field (step A) 0 (value (step A) 0 s) Y)
      (field (step A) m (value (step A) m s) Y) := by
  intro i z g
  rw [fieldAt] at g ⊢
  intro j e L X v f r
  have a := toBase hs m
  rcases classify v with b|⟨rfl,k,rfl,u,rfl⟩
  · exact g j e _ _ b f ⟨includeBag (variance (same _ _) a j) r.1,
      includeBag (thin m (same _ _) _) r.2⟩
  have b : Inc (step A) (select A chosen) (select A both) := by
    rintro (_|⟨_,_⟩) _ w
    · exact w
    trivial
  exact g _ e _ _ (more (u.imp And.right And.right)) f
    ⟨includeBag (variance (same _ _) a _) (includeBag (moreMap m h) r.1),
      includeBag (thin m b _) r.2⟩

end F17.PackageDepth
