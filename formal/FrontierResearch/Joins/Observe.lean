import FrontierResearch.Joins.Recursor

/-! The tree contradiction needs only a finite positive observation
of the map into the carrier. Package the remaining proof once. -/
namespace F17.Joins
open Pure.Model Diagonal
open Tags (Can ap cb cp bot absD constFin eval closedAp closedAbs finAp)
open Tags.Boundary (finId)

structure Observation where
  test : D → Prop
  finite : ∀ {f}, Tags.Fin f → ∀ x, FiniteAt x (fun y => test (f y))

def identity := absD (fun x => x)
theorem ci : Closed identity := closedAbs finId (fun _ h => h)

namespace Observation

variable (s : Observation)

def gate (n : Ty) (w t j u : D) : D :=
  fun a => (t (key n) ∧ s.test j) ∧ grow (ap u w) a

def stage (n w t j) := absD (fun u => absD (fun _ => s.gate n w t j u))
def step (n w) := absD (fun t => absD (s.stage n w t))

theorem gateFin (n w) {t j u} (a : Tags.Fin t) (b : Tags.Fin j) (c : Tags.Fin u) :
    Tags.Fin (fun x => s.gate n w (t x) (j x) (u x)) := by
  have k : Tags.Fin (fun x => grow (ap (u x) w)) :=
    Halving.packFin (constFin Fibre.hi) (fun x z => finAp c (constFin w) x (cod (cod z)))
  exact fun x z => both (both (a x _) (s.finite b x)) (k x z)

theorem outer (n w) : Tags.Fin (fun t => absD (s.stage n w t)) :=
  fun x a => s.gateFin n w finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem middle (n w t) : Tags.Fin (s.stage n w t) :=
  fun x a => s.gateFin n w (constFin t) finId (constFin (hull (dom a))) x (cod (cod a))

theorem inner (n w t j) : Tags.Fin (fun u => absD (fun _ => s.gate n w t j u)) :=
  fun x a => s.gateFin n w (constFin t) (constFin j) finId x (cod a)

theorem closed (n w) : Closed (s.step n w) := by
  apply closedAbs (s.outer _ _)
  intro t _
  apply closedAbs (s.middle _ _ _)
  intro j _
  apply closedAbs (s.inner _ _ _ _)
  intro u h
  apply closedAbs (constFin _)
  intro p _
  have g : Closed (grow (ap u w)) :=
    Halving.packClosed (cp _) (closedAbs (constFin _) (fun _ _ =>
      closedAbs (constFin _) (fun _ _ => closedAp h w)))
  exact fun _ _ e a => ⟨a.1,g e a.2⟩

theorem invoke (n w) {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap (s.step n w) t) j) u) p = s.gate n w t j u := by
  rw [step,eval (s.outer _ _) a,eval (s.middle _ _ _) b,stage,eval (s.inner _ _ _ _) c,
    eval (constFin _) d]

theorem success {n t j} (a : t (key n) ∧ s.test j) (w u) :
    s.gate n w t j u = grow (ap u w) := by
  funext b; exact propext ⟨And.right,fun h => ⟨a,h⟩⟩

theorem silent {n t j} (a : ¬ (t (key n) ∧ s.test j)) (w u) :
    s.gate n w t j u = bot := by
  funext b; exact propext ⟨fun h => a h.1,fun h => False.elim h⟩

end Observation
end F17.Joins
