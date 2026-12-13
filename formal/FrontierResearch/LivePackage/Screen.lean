import FrontierResearch.LivePackage.Transport

/-! A gate for a finite list of arbitrary semantic values. The
candidate policy need only account for these values at N. -/
namespace F17.FiniteSpecialisation.Joint.Live
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open Growth (union unionFin)
open OpenQueries (keyTy point pointClosed pointOk idAt bounds merge above noLoop noSignal
  good combine visit scan visits finVisit finScan closedVisit closedScan outer inner typesA typesB va vb tagN)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Samples := List Pure.Model.D
def w := start N ctor
theorem cw : Closed w := closedAp (closedRaw _ _) _

def covers (W : Policy) (xs : Samples) :=
  ∀ q, W N q → q.holds w ∨ ∃ x ∈ xs, q.holds x

def free (W : Policy) := ∀ i : Ty, i.ok 0 → i ≠ N → ∀ q, W i q

theorem allFin (xs : Samples) {f} (h : Tags.Fin f) (x) :
    FiniteAt x (fun y => ∀ t ∈ xs, ap (f y) t .ground) := by
  induction xs with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons t ts ih =>
    simp only [List.forall_mem_cons]
    exact both (finAp h (constFin t) x .ground) ih

def fire (l : Samples) (t j : Pure.Model.D) := t (key N) ∧ ∀ i ∈ l, ap j i .ground
def gate (l : Samples) (t j : Pure.Model.D) : Pure.Model.D := fun a => fire l t j ∧ node (ap j w) a
def branch (l t) := absD fun j => absD fun _ => gate l t j
def testK (l) := absD (branch l)

theorem gateFin (l) {t j} (v : Tags.Fin t) (u : Tags.Fin j) :
    Tags.Fin (fun x => gate l (t x) (j x)) :=
  fun x a => both (both (v x _) (allFin l u x))
    (Halving.packFin (constFin _) (finAp u (constFin w)) x a)

theorem askFin (l) : Tags.Fin (branch l) :=
  fun x a => gateFin l finId (constFin (hull (dom a))) x (cod (cod a))
theorem bodyFin (l t) : Tags.Fin (fun j => absD fun _ => gate l t j) :=
  fun x a => gateFin l (constFin t) finId x (cod a)
theorem closedK (l) : Closed (testK l) := by
  apply closedAbs (askFin l)
  intro t _
  apply closedAbs (bodyFin _ _)
  intro j cj
  apply closedAbs (constFin _)
  intro p _ a b e h
  exact ⟨h.1,Halving.packClosed (cp _) (closedAp cj w) e h.2⟩

theorem applyK (l) {t j p} (a : Closed t) (b : Closed j) (c : Closed p) :
    ap (ap (ap (testK l) t) j) p = gate l t j := by
  rw [testK,eval (askFin _) a,branch,eval (bodyFin _ _) b,eval (constFin _) c]

theorem passK {l W} (b : covers W l) (cl : ∀ x ∈ l, Closed x) :
    holds W (K a) inner (testK l) := by
  intro i _ q d j cj hj p cp' _
  rw [applyK _ (show Closed (code i) from cp _) cj cp']
  change bounds.holds (gate l (code i) j)
  by_cases e : fire l (code i) j
  · have out : bounds.holds (ap j w) := by
      rcases b _ (((hit i N).mp e.1) ▸ d) with r|⟨u,hu,r⟩
      · exact hj w cw r
      exact False.elim (noSignal (hj _ (cl u hu) r) (e.2 u hu))
    rw [show gate l (code i) j = node (ap j w) from
      funext (fun _ => propext ⟨And.right,fun h => ⟨e,h⟩⟩)]
    exact above out
  rw [show gate l (code i) j = bot from
    funext (fun _ => propext ⟨fun h => False.elim (e h.1),fun h => False.elim h⟩)]
  exact bounds.base

end F17.FiniteSpecialisation.Joint.Live
