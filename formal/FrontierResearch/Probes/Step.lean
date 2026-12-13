import FrontierResearch.Probes.Recursor

/-! A finite conjunction of observations on the map into N. -/
namespace F17.Probes
open Pure.Model
open Diagonal (code key grow)
open Tags (ap cp cb closedAp closedAbs absD eval constFin finAp bot)
open Tags.Boundary (finId)
open Fibre (hi)

def seen (j i) := ap (ap j (spike i)) (code i) .ground
def fires (n) (l : List Ty) (t j : D) := t (key n) ∧ ∀ i ∈ l, seen j i

def gate (n : Ty) (l : List Ty) (w t j u : D) : D := fun z => fires n l t j ∧ grow (ap u w) z
def stage (n l w t j) := absD (fun u => absD (fun _ => gate n l w t j u))
def step (n l w) := absD (fun t => absD (stage n l w t))

theorem allFin {j} (b : Tags.Fin j) (l : List Ty) (x) :
    FiniteAt x (fun y => ∀ i ∈ l, seen (j y) i) := by
  induction l with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons i rest ih =>
    simp only [List.forall_mem_cons]
    exact both (finAp (finAp b (constFin (spike i))) (constFin (code i)) x .ground) ih

theorem gateFin (n l w) {t j u : D → D} (a : Tags.Fin t) (b : Tags.Fin j) (c : Tags.Fin u) :
    Tags.Fin (fun x => gate n l w (t x) (j x) (u x)) := by
  have k : Tags.Fin (fun x => grow (ap (u x) w)) :=
    Halving.packFin (constFin hi) (fun x z => finAp c (constFin w) x (cod (cod z)))
  exact fun x z => both (both (a x _) (allFin b l x)) (k x z)

theorem outer (n l w) : Tags.Fin (fun t => absD (stage n l w t)) :=
  fun x a => gateFin n l w finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem middle (n l w t) : Tags.Fin (stage n l w t) :=
  fun x a => gateFin n l w (constFin t) finId (constFin (hull (dom a))) x (cod (cod a))

theorem inner (n l w t j) : Tags.Fin (fun u => absD (fun _ => gate n l w t j u)) :=
  fun x a => gateFin n l w (constFin t) (constFin j) finId x (cod a)

theorem closedStep (n l w) : Closed (step n l w) := by
  apply closedAbs (outer _ _ _)
  intro t _
  apply closedAbs (middle _ _ _ _)
  intro j _
  apply closedAbs (inner _ _ _ _ _)
  intro u h
  apply closedAbs (constFin _)
  intro p _
  have g : Closed (grow (ap u w)) :=
    Halving.packClosed (cp _) (closedAbs (constFin _) (fun _ _ =>
      closedAbs (constFin _) (fun _ _ => closedAp h w)))
  exact fun _ _ e a => ⟨a.1,g e a.2⟩

theorem run (n l w) {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap (step n l w) t) j) u) p = gate n l w t j u := by
  rw [step,eval (outer _ _ _) a,eval (middle _ _ _ _) b,stage,eval (inner _ _ _ _ _) c,
    eval (constFin _) d]

theorem success {n l t j} (a : fires n l t j) (w u) :
    gate n l w t j u = grow (ap u w) := by
  funext b; exact propext ⟨And.right,fun h => ⟨a,h⟩⟩

theorem silent {n l t j} (a : ¬ fires n l t j) (w u) :
    gate n l w t j u = bot := by
  funext b; exact propext ⟨fun h => a h.1,fun h => False.elim h⟩

end F17.Probes
