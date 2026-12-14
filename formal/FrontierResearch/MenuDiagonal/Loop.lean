import FrontierResearch.MenuDiagonal.Test

/-! Define one output of the whole family before choosing a
representation predicate or any of its interpretations. -/
namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (ap absD bot cb closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)

def diagonal (F : D → D) := absD fun t => F (ap t t)
def loop (F) := ap (diagonal F) (diagonal F)

theorem raw {F} (h : Tags.Fin (fun x => F (ap x x))) (c : ∀ x, Closed (F x)) :
    Closed (loop F) ∧ loop F = F (loop F) := by
  have d : Closed (diagonal F) := closedAbs h (fun x _ => c _)
  exact ⟨closedAp d _,eval h d⟩

def check (e c w j) := absD fun v => conj e c (ap j v) (ne e c w (ap j v))

theorem checkFin (e c) {w j} (h : Tags.Fin w) (v : Tags.Fin j) :
    Tags.Fin (fun x => check e c (w x) (j x)) := by
  intro x a
  have t := finAp v (constFin (hull (dom a)))
  exact conjFin e c t (neFin e c h t) x (cod a)

theorem checkInner (e c w j) :
    Tags.Fin (fun v => conj e c (ap j v) (ne e c w (ap j v))) :=
  conjFin _ _ (finAp (constFin _) finId)
    (neFin _ _ (constFin _) (finAp (constFin _) finId))

theorem checkGood (e c w j) : Closed (check e c w j) :=
  closedAbs (checkInner _ _ _ _) fun _ _ => ec _ _ _ _

def run (f w z : D) := ap (ap f w) z

def family (e : Tm) (b c : Ty) (f p w : D) :=
  absD fun z => E e b (check e c w (run f w z)) (run p w z)
def body (e a b c f p w) := forallAt e a (family e b c f p w)
def witness (e a b c f p) := loop (body e a b c f p)

theorem runFin (f) {w z} (a : Tags.Fin w) (b : Tags.Fin z) :
    Tags.Fin (fun x => run f (w x) (z x)) := finAp (finAp (constFin _) a) b

theorem familyFin (e b c f p) {w} (h : Tags.Fin w) :
    Tags.Fin (fun x => family e b c f p (w x)) :=
  fun x u => finite e b (checkFin e c h (runFin f h (constFin (hull (dom u)))))
    (runFin p h (constFin (hull (dom u)))) x (cod u)

theorem familyInner (e b c f p w) :
    Tags.Fin (fun z => E e b (check e c w (run f w z)) (run p w z)) :=
  finite _ _ (checkFin _ _ (constFin _) (runFin _ (constFin _) finId))
    (runFin _ (constFin _) finId)

theorem familyGood (e b c f p w) : Closed (family e b c f p w) :=
  closedAbs (familyInner _ _ _ _ _ _) fun _ _ => ec _ _ _ _

theorem fixpoint (e a b c f p) :
    Closed (witness e a b c f p) ∧
    witness e a b c f p = body e a b c f p (witness e a b c f p) :=
  raw (allFin _ _ (familyFin _ _ _ _ _ (finAp finId finId))) (fun _ => ec _ _ _ _)

end F17.MenuDiagonal
