import FrontierResearch.PackageDepth.Seed

/-! Any one split for F after packaging must reflect the gap at every height, always off the result path. -/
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
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

variable {f g : Tm}

def Unbounded (s : Ty) :=
  ∀ n, ∃ z, EmptyPath.emptyPath z ∧ Leap (tower floor n) s z

theorem moveF (v : Embeds 0 (F t) s e d) (h : Leap A t z) :
    ∃ q, EmptyPath.emptyPath q ∧ Leap A s q := by
  obtain ⟨c,_,b,k,_⟩ := EmptyPath.carry v
  have a (m) := (through v (b (EmptyPath.N z)) A m).symm.trans (readF A m t z)
  exact ⟨_,k _ (EmptyPath.always z),ChargedTests.forces v (b _) (EmptyPath.retains h.1),
    (a 4).mpr h.2.1,(a 5).mpr h.2.2.1,fun g => h.2.2.2 ((a 0).mp g)⟩

theorem necessary (v : Embeds 0 (F (box s)) s e d) : Unbounded s := by
  intro n
  induction n with
  | zero =>
    obtain ⟨_,b⟩ := startF v
    exact moveF v (liftOne v.target (Bottom.receives b))
  | succ n h =>
    obtain ⟨_,_,k⟩ := h
    exact moveF v (liftOne v.target (signalAbove k))

theorem avoids (u : Unbounded s) (w : Embeds 0 t M f g) (k) :
    ¬ Embeds 0 s (boxes t k) e d := by
  obtain ⟨_,_,h⟩ := u k
  exact fun v => unstable h (lowerStable v (above w adjustM stableM (Nat.le_refl k)))

theorem noSplit {k} (u : Embeds 0 s (boxes t k) e d) (w : Embeds 0 t M f g) :
    ∀ c r, ¬ Embeds 0 (F (box s)) s c r :=
  fun _ _ v => avoids (necessary v) w k u

theorem atAnyDepth (k) : ∀ c r, ¬ Embeds 0 (F (box (boxes M k))) (boxes M k) c r :=
  noSplit (self (fitsBox LimitChoices.Iteration.ok k)) (self LimitChoices.Iteration.ok)

end F17.PackageDepth
