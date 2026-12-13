import FrontierResearch.OpenQueries.Term
import FrontierResearch.SharedIteration.Towers
import FrontierResearch.Growth.Peak

/-! A passing answer is below some finite tower. This is stable under
finite unions and taking a node, and it excludes the ground signal. -/

namespace F17.FiniteSpecialisation.Joint.OpenQueries
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open BooleanPairing.Head (pulse closedPulse)
open Paths.Mixed.Boundary (tower strict)
open Growth (union unionFin)
open Joins (identity ci)

def bounds : Tags.Can := ⟨fun x => ∃ d, sub x (tower d),⟨0,.refl _⟩⟩

theorem liftNode {x y} (e : sub x y) : sub (node x) (node y) :=
  fun _ h => SharedIteration.nodeFin.mono e h

theorem higher {d n : Nat} (h : d ≤ n) : sub (tower d) (tower n) := by
  induction d generalizing n with
  | zero => exact fun _ a => False.elim a
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n => exact liftNode (ih (Nat.le_of_succ_le_succ h))

theorem merge {x y} (p : bounds.holds x) (q : bounds.holds y) :
    bounds.holds (union x y) := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,c⟩ := q
  exact ⟨max i j,fun t e => e.elim (b.trans (higher (Nat.le_max_left i j)) t)
    (c.trans (higher (Nat.le_max_right i j)) t)⟩

theorem above {x} (p : bounds.holds x) : bounds.holds (node x) := by
  obtain ⟨i,u⟩ := p
  exact ⟨i+1,liftNode u⟩

theorem noLoop {x} (p : bounds.holds x) (h : sub (node x) x) : False := by
  have all (i) : sub (tower i) x := by
    induction i with
    | zero => exact fun _ a => False.elim a
    | succ i ih => exact (liftNode ih).trans h
  obtain ⟨i,u⟩ := p
  exact strict i ((all (i+1)).trans u)

theorem high {x} (c : Closed x) (p : x Tok.ground) (y) : ap x y .ground :=
  ⟨[],c (Square.greatest _) p,by simp [Fits]⟩

theorem noSignal {x} (p : bounds.holds x) : ¬ x .ground := by
  obtain ⟨_|d,b⟩ := p
  · exact fun t => b _ t
  intro e
  have t : (node (tower d)) .ground := b _ e
  have c : Closed (node (tower d)) := by
    apply Halving.packClosed (cp _)
    clear b t
    induction d with
    | zero => exact cb
    | succ d ih => exact Halving.packClosed (cp _) ih
  have z : Square.obs (node (tower d)) 0 bot .ground :=
    high (closedAp c _) (high c t _) _
  rw [node,Halving.readPack _ _ _ cb,if_neg (by decide : 0 ≠ 1),
    if_neg (by decide : 0 ≠ 2)] at z
  exact z

def w := start N ctor
theorem cw : Closed w := closedAp (closedRaw _ _) _
def policy (l) := FiniteWatch.V N l w
def good (l : List Ty) := ∀ i ∈ l, Ty.ok 0 i ∧ i ≠ N

def fire (l : List Ty) (t j : Pure.Model.D) := t (key N) ∧ ∀ i ∈ l, ap j (pulse i) .ground
def gate (l : List Ty) (t j : Pure.Model.D) : Pure.Model.D := fun a => fire l t j ∧ node (ap j w) a
def branch (l t) := absD fun j => absD fun _ => gate l t j
def testK (l) := absD (branch l)

theorem gateFin (l) {t j} (v : Tags.Fin t) (u : Tags.Fin j) :
    Tags.Fin (fun x => gate l (t x) (j x)) :=
  fun x a => both (both (v x _) (Joins.every l
    (fun i y => ap (j y) (pulse i) .ground) (fun i => finAp u (constFin (pulse i)) x .ground)))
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

def outer := Tags.extendAt 0 bounds initial
def inner := Tags.extendAt 0 bounds outer

theorem passK (l) : holds (policy l) (K a) inner (testK l) := by
  intro i _ q d j cj hj p cp' _
  rw [applyK _ (show Closed (code i) from cp _) cj cp']
  change bounds.holds (gate l (code i) j)
  by_cases e : fire l (code i) j
  · have out : bounds.holds (ap j w) := by
      rcases d ((hit i N).mp e.1) with r|⟨u,hu,r⟩
      · exact hj w cw r
      exact False.elim (noSignal (hj _ (closedPulse u) r) (e.2 u hu))
    rw [show gate l (code i) j = node (ap j w) from
      funext (fun _ => propext ⟨And.right,fun h => ⟨e,h⟩⟩)]
    exact above out
  rw [show gate l (code i) j = bot from
    funext (fun _ => propext ⟨fun h => False.elim (e h.1),fun h => False.elim h⟩)]
  exact bounds.base

end F17.FiniteSpecialisation.Joint.OpenQueries
