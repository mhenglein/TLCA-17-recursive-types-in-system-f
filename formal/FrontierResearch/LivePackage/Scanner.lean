import FrontierResearch.LivePackage.Screen

/-! The scanner can be chosen separately from the samples. -/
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

def bothFields (l p i) := union (ap (ap p point) bot) (ap i (testK l))
def useL (l p) := absD (bothFields l p)
def testL (l) := absD (useL l)

theorem finL (l) : Tags.Fin (useL l) :=
  fun x v => unionFin (finAp (finAp finId (constFin point)) (constFin bot))
    (constFin (ap (hull (dom v)) (testK l))) x (cod v)

theorem finBoth (l p) : Tags.Fin (bothFields l p) :=
  unionFin (constFin _) (finAp finId (constFin _))

theorem closedL (l) : Closed (testL l) :=
  closedAbs (finL l) fun _ p => closedAbs (finBoth _ _) fun _ i =>
    combine (closedAp (closedAp p _) _) (closedAp i _)

theorem applyL (l) {p i} (u : Closed p) (v : Closed i) :
    ap (ap (testL l) p) i = bothFields l p i := by
  rw [testL,eval (finL _) u,useL,eval (finBoth _ _) v]

theorem passL {l W} (o : free W) (b : covers W l) (cl : ∀ x ∈ l, Closed x) :
    holds W (L a) inner (testL l) := by
  intro p u hp i v hi
  rw [applyL l u v]
  exact merge (hp _ pointOk Tags.tiny (o _ pointOk (differs _).2 _) bot cb rfl)
    (hi _ (closedK l) (passK b cl))

def total (xs l q) := union (scan l q) (visit q keyTy (testL xs))
def testH (xs l) := absD (total xs l)
theorem finTotal (xs l) : Tags.Fin (total xs l) := unionFin (finScan l) (finVisit _ _)
theorem closedH (xs l) : Closed (testH xs l) :=
  closedAbs (finTotal xs l) fun _ h => combine (closedScan h _) (closedVisit h _ _)
theorem applyH (xs l) {q} (h : Closed q) : ap (testH xs l) q = total xs l q :=
  eval (finTotal xs l) h

/-- At the transport along identities the reply is the scanner itself.
Its extra branch contains the old inspect test by monotonicity. -/
theorem stronger (xs l) : sub Active.inspect (testH xs l) := by
  intro a u
  change visit (hull (dom a)) keyTy bot (cod a) at u
  right
  exact (sub.refl _).app (fun _ e => False.elim e) _ u

theorem passVisit {W q i z} (oW : free W) (hq : holds W (Q a) outer q) (o : Ty.ok 0 i)
    (d : i ≠ N) (cz : Closed z) (v : holds W (L a) inner z) :
    bounds.holds (visit q i z) := by
  have ok (x) (h : Closed x) (p : bounds.holds x) : bounds.holds (ap identity x) := by
    rw [idAt h]
    exact p
  exact hq i o bounds (oW _ o d _) _ ci ok _ ci ok z cz v

theorem passScan {W q is} (oW : free W) (hq : holds W (Q a) outer q) (g : good is) :
    bounds.holds (scan is q) := by
  induction is with
  | nil => exact bounds.base
  | cons i is ih =>
    have k := g i (by simp)
    exact merge (passVisit oW hq k.1 k.2 cb (basic _ _ _))
      (ih fun j u => g j (List.mem_cons_of_mem _ u))

theorem passH {xs l W} (o : free W) (b : covers W xs) (cl : ∀ x ∈ xs, Closed x) (g : good l) :
    holds W (H a) outer (testH xs l) := by
  intro q u h
  rw [applyH xs l u]
  exact merge (passScan o h g) (passVisit o h pointOk (differs _).2 (closedL _) (passL o b cl))

end F17.FiniteSpecialisation.Joint.Live
