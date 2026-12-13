import FrontierResearch.Height.Tree

namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)

/-- The branch function maps the recursive call over the predecessor. -/
def branches (r p : D) :=
  absD (fun t => absD (fun b => ap r (ap (ap p t) b)))

theorem branchFin {r p} (u : Tags.Fin r) (v : Tags.Fin p) :
    Tags.Fin (fun y => branches (r y) (p y)) :=
  fun y a => finAp u (finAp (finAp v (constFin (hull (dom a))))
    (constFin (hull (dom (cod a))))) y (cod (cod a))

theorem atFin (r p) : Tags.Fin (fun t => absD (fun b => ap r (ap (ap p t) b))) :=
  fun y a => finAp (constFin r) (finAp (finAp (constFin p) finId)
    (constFin (hull (dom a)))) y (cod a)

theorem branchClosed {r} (cr : Closed r) (p) : Closed (branches r p) :=
  closedAbs (atFin _ _) (fun _ _ =>
    closedAbs (finAp (constFin _) (finAp (constFin _) finId)) (fun _ _ => closedAp cr _))

theorem atBranch (z r p i) {b} (h : Closed b) :
    see z (branches r p) i b = ap r (see z p i b) := by
  rw [see,branches,eval (atFin _ _) (z.valid i),
    eval (finAp (constFin _) (finAp (constFin _) finId)) h]
  rfl

def finish (r p : D) := node (branches r p)
def readAll (r : D) := absD (finish r)

/-- Ignore both the abstract carrier tag and its map to the carrier.
This time the step uses the recursive call. -/
def algebra := absD (fun _ => absD (fun _ => absD readAll))

theorem finishFin (r) : Tags.Fin (finish r) :=
  Halving.packFin (constFin _) (branchFin (constFin _) finId)

theorem readFin : Tags.Fin readAll :=
  fun y a => Halving.packFin (constFin Fibre.hi)
    (branchFin finId (constFin (hull (dom a)))) y (cod a)

theorem algebraClosed : Closed algebra :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs readFin (fun r cr => closedAbs (finishFin r) (fun p _ =>
      Halving.packClosed (cp _) (branchClosed cr p)))))

theorem run {t j r p} (ct : Closed t) (cj : Closed j) (cr : Closed r) (hp : Closed p) :
    ap (ap (ap (ap algebra t) j) r) p = node (branches r p) := by
  rw [algebra,eval (constFin _) ct,eval (constFin _) cj,eval readFin cr,
    readAll,eval (finishFin _) hp]
  rfl

theorem step (z W) (t : Ty) (σ) :
    holds z W (RAlg (t.liftAt 0) (.var 0)) (extendAt 0 (trees z W) σ) algebra := by
  intro i _ c j cj _ r cr a p hp u
  rw [run (z.valid i) cj cr hp]
  apply build
  intro k w b g
  rw [atBranch _ _ _ _ g]
  have x : c.holds (see z p k b) :=
    u k w ⟨fun _ => True,trivial⟩ b g trivial
  exact a _ (closedAp (closedAp hp _) _) x

end F17.Height
