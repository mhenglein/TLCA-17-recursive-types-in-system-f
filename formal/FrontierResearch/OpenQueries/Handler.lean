import FrontierResearch.OpenQueries.Gate

/-! One semantic handler can look at the whole finite list as well as
execute the main branch. All branches use the same answer predicate. -/

namespace F17.FiniteSpecialisation.Joint.OpenQueries
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open BooleanPairing.Head (pulse closedPulse)
open Paths.Mixed.Boundary (tower strict)
open Growth (union unionFin)
open Joins (identity ci)

def keyTy := other N
def point := code keyTy
theorem pointClosed : Closed point := cp _
theorem pointOk : keyTy.ok 0 := (differs _).1
theorem pointFree (l q) : policy l keyTy q := fun e => False.elim ((differs _).2 e)
theorem idAt {x} (h : Closed x) : ap identity x = x := eval finId h
theorem combine {x y} (u : Closed x) (v : Closed y) : Closed (union x y) :=
  fun _ _ e h => h.imp (u e) (v e)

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

theorem passL (l) : holds (policy l) (L a) inner (testL l) := by
  intro p u hp i v hi
  rw [applyL l u v]
  exact merge (hp _ pointOk Tags.tiny (pointFree _ _) bot cb rfl)
    (hi _ (closedK l) (passK l))

def visit (q i z) := ap (ap (ap (ap q (code i)) identity) identity) z
def scan : List Ty → Pure.Model.D → Pure.Model.D
  | [], _ => bot
  | i::is, q => union (visit q i bot) (scan is q)
def total (l q) := union (scan l q) (visit q keyTy (testL l))
def testH (l) := absD (total l)

theorem finVisit (i z) : Tags.Fin (fun q => visit q i z) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem finScan (l) : Tags.Fin (scan l) := by
  induction l with
  | nil => exact constFin _
  | cons i is ih => exact unionFin (finVisit i bot) ih
theorem finTotal (l) : Tags.Fin (total l) := unionFin (finScan l) (finVisit _ _)

theorem closedVisit {q} (h : Closed q) (i z) : Closed (visit q i z) :=
  closedAp (closedAp (closedAp (closedAp h _) _) _) _
theorem closedScan {q} (h : Closed q) (l) : Closed (scan l q) := by
  induction l with
  | nil => exact cb
  | cons _ _ ih => exact combine (closedVisit h _ _) ih
theorem closedH (l) : Closed (testH l) :=
  closedAbs (finTotal l) fun _ h => combine (closedScan h _) (closedVisit h _ _)
theorem applyH (l) {q} (h : Closed q) : ap (testH l) q = total l q := eval (finTotal l) h

theorem visits {l i q} (u : i ∈ l) : sub (visit q i bot) (scan l q) := by
  induction l with
  | nil => contradiction
  | cons j is ih =>
    rcases List.mem_cons.mp u with rfl|v
    · exact fun _ h => .inl h
    exact fun t h => .inr (ih v t h)

theorem passVisit {l q i z} (hq : holds (policy l) (Q a) outer q) (o : Ty.ok 0 i)
    (d : i ≠ N) (cz : Closed z) (v : holds (policy l) (L a) inner z) :
    bounds.holds (visit q i z) := by
  have ok (x) (h : Closed x) (p : bounds.holds x) : bounds.holds (ap identity x) := by
    rw [idAt h]
    exact p
  exact hq i o bounds (fun e => False.elim (d e)) _ ci ok _ ci ok z cz v

theorem passScan {l q is} (hq : holds (policy l) (Q a) outer q) (g : good is) :
    bounds.holds (scan is q) := by
  induction is with
  | nil => exact bounds.base
  | cons i is ih =>
    have k := g i (by simp)
    exact merge (passVisit hq k.1 k.2 cb (basic _ _ _))
      (ih fun j u => g j (List.mem_cons_of_mem _ u))

theorem passH {l} (g : good l) : holds (policy l) (H a) outer (testH l) := by
  intro q u h
  rw [applyH l u]
  exact merge (passScan h g) (passVisit h pointOk (differs _).2 (closedL _) (passL _))

end F17.FiniteSpecialisation.Joint.OpenQueries
