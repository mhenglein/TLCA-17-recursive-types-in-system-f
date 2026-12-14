import FrontierResearch.HiddenChoices.Supply

/-! One value of L stores the entire eight-color test. -/
namespace F17.HiddenChoices.Counter
open Pure.Model ContinuumRequests
open Diagonal (code key hit vv validVV)
open Tags (ap absD bot cb cp finAp constFin closedAbs closedAp eval)
open Tags.Boundary (finId)
open Field (alg slot)
open Growth (letter)
open FiniteSpecialisation hiding diag

def tester := act (act handler (diag (code (letter 2)))) gate
def challenge (b : Index) : Row := constant fun j =>
  absD fun g => ap (ap (tester j) (via b j g)) bot

theorem challengeFin (b j) : Tags.Fin (fun g => ap (ap (tester j) (via b j g)) bot) :=
  finAp (finAp (constFin _) (inputFin _ _)) (constFin _)
theorem challengeGood (b) : good (challenge b) :=
  goodConst fun j => closedAbs (challengeFin b j) fun _ _ =>
    closedAp (closedAp (actGood (actGood goodHandler _) _ j) _) _

theorem run (b) {x g} (c : good x) (h : good g) :
    act (act (challenge b) x) g =
      invoke handler (letter 2) gate (feed b g) (diag bot) := by
  rw [challenge,value _ c]
  exact funext fun j => eval (challengeFin b _) (h j)

variable {W : Policy} {σ : Assignment} {s u : Palette} {r b : Index}

theorem full (h : s b) (p : Bool) :
    holds W (slot p) (extendAt 0 (allOf s) σ) (challenge b) := by
  intro x c _ g v m
  rw [run _ c v]
  refine matchesTrial Diagonal.validVV (W:=fun _ _ => True) (q:=hidden)
    ⟨fun _ => trivial,fun _ => trivial⟩ (fun _ => Or.inl rfl) trivial gateGood (gateHidden _ _) (feedGood _ v) ?_ goodBot
  intro y d z
  rw [feedAct _ _ d]
  exact m _ (pureGood (actGood (entryGood _) _)) (purePass p (admitted h y d z))

theorem action (b r) {x} (c : good x) :
    act (feed b (useK r)) x = act (rename r) (act (entry b) x) := by
  rw [feedAct _ _ c,usePure _ (actGood (entryGood _) _)]

theorem active (b r) : activeAt (code (letter 2)) (gate guard) (feed b (useK r) guard) := by
  refine ⟨Ent.refl,by simpa [detects,act] using fires,?_⟩
  change mark src (act (feed b (useK r)) (diag bot) guard)
  rw [action _ _ goodBot,baseOn _ (actGood (entryGood _) _)]
  · exact baseline
  rw [act,entryGuard,diag,atFix _ cb]; exact baseline

theorem relabelled (b r i) : pick (feed b (useK r) .main) i = pin i r.val := by
  change act (feed b (useK r)) (edge i) .main = _
  rw [action _ _ (edgeGood _),formula _ (actGood (entryGood _) _)]
  change repaint r (ap (fill b) (code (tag i))) = _
  rw [fill,PositiveRequests.atCode]
  exact repaintPin _ _ _

theorem visible (b r) : shows r (act (act (challenge b) (diag bot)) (useK r)) := by
  rw [run _ goodBot (useGood _)]
  constructor
  · rw [HiddenChoices.formula _ gateGood (feedGood _ (useGood _)) goodBot,guard,reply,if_pos rfl]
    exact guardOn (active _ _)
  rw [HiddenChoices.formula _ gateGood (feedGood _ (useGood _)) goodBot]
  exact hitAll (relabelled b r)

theorem fails (w : free W) (p : Bool) (h : s r) (m : ¬ u r) :
    ¬ holds W (slot p) (extendAt 0 (V s u) σ) (challenge b) := by
  intro v
  exact m (present (v _ goodBot (basic _ _ _) _ (useGood r) (usePass w h p)) (visible b r))

theorem both (w : free W) (h : s b) (v : s r) (m : ¬ u r) :
    good (challenge b) ∧
    (holds W (Joint.L a) (extendAt 0 (allOf s) σ) (challenge b) ∧
      ¬ holds W (Joint.L a) (extendAt 0 (V s u) σ) (challenge b)) ∧
    (holds W (Binary.L a) (extendAt 0 (allOf s) σ) (challenge b) ∧
      ¬ holds W (Binary.L a) (extendAt 0 (V s u) σ) (challenge b)) :=
  ⟨challengeGood _,⟨full h true,fails w true v m⟩,⟨full h false,fails w false v m⟩⟩

end F17.HiddenChoices.Counter
