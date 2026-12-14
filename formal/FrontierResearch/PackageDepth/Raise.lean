import FrontierResearch.PackageDepth.Link

/-! Iterate the same demand construction on the older token. Its price and both verdicts survive. -/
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

def Leap (A : Frame) (s : Ty) (z : Node) := rigid forest s z ∧ Fails A s z

theorem liftOne (o : s.ok 0) {P : Pattern A} (u : Signal P s z) :
    Leap A (box s) (fork P.tag z) :=
  ⟨rigidFork _ o u.1,(detects 4 o u).mpr (.inl rfl),(detects 5 o u).mpr (.inr rfl),
    fun h => by have := (detects _ o u).mp h;omega⟩

theorem signalAbove (u : Leap A s z) : Signal (pattern A) s z := by
  refine ⟨u.1,?_⟩
  intro m
  change ∀ b : Side, value (step A) m s (some (b,A.root)) z ↔ chosen b
  intro b
  rw [child]
  cases b with
  | none => exact iff_of_false u.2.2.2 (fun g => g rfl)
  | some _ => exact iff_of_true u.2.1 (by simp [chosen])

theorem rises (o : s.ok 0) (v : BranchOffers.Signal s z) (n) :
    ∃ q, Leap (tower floor n) (boxes s (n+1)) q := by
  induction n with
  | zero => exact ⟨_,liftOne o (Bottom.receives v)⟩
  | succ n h =>
    obtain ⟨q,w⟩ := h
    exact ⟨_,liftOne (fitsBox o _) (signalAbove w)⟩

theorem unstable (u : Leap A s z) : ¬Stable A s := fun h => u.2.2.2 (h 4 _ u.2.1)

theorem transmit (a : Embeds 0 s t e d) (u : Leap A s z) : ∃ q, Leap A t q := by
  obtain ⟨q,w⟩ := ExactResources.existsTrace forest a z
  exact ⟨_,ChargedTests.forces a w u.1,(through a w A 4).mp u.2.1,
    (through a w A 5).mp u.2.2.1,fun g => u.2.2.2 ((through a w A 0).mpr g)⟩

theorem moreThan (v : Embeds 0 Jty s e d) (n) {t} (b : Stable (tower floor n) t) :
    ∀ f g, ¬Embeds 0 (boxes s (n+1)) t f g := by
  obtain ⟨_,a⟩ := BranchOffers.fromJ v
  obtain ⟨_,w⟩ := rises v.target a n
  exact fun _ _ k => unstable w (lowerStable k b)

end F17.PackageDepth
