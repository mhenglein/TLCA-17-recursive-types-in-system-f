import FrontierResearch.Joins.Criterion
import FrontierResearch.BooleanPairing.Unsafe.Active

namespace F17.BooleanPairing.Head
open Pure.Model Diagonal Unsafe.Example
open Tags (ap absD closedAbs constFin finAp cp eval bot cb Can tiny initial)
open Tags.Boundary (finId)
open FiniteSelectors (sel policy outside)
open Joins (Observation identity)

def reply (i : Ty) (t : Pure.Model.D) : Pure.Model.D := fun _ => t (key i)
def pulse (i : Ty) := absD (reply i)
theorem finiteReply (i) : Tags.Fin (reply i) := fun x _ => finId x (key i)
theorem closedPulse (i) : Closed (pulse i) :=
  closedAbs (finiteReply i) (fun _ _ _ _ _ h => h)

theorem miss {i t} (d : t ≠ i) : ap (pulse i) (code t) = bot := by
  rw [pulse,eval (finiteReply _) (show Closed (code t) from cp _)]
  funext a
  exact propext ⟨fun h => False.elim (d ((hit t i).mp h)),fun h => False.elim h⟩

def lit (i x) := ap (ap x (code i)) bot .ground
theorem lights (i) : lit i (pulse i) := by
  rw [lit,pulse,eval (finiteReply _) (show Closed (code i) from cp _)]
  have e : reply i (code i) = Fibre.hi := by
    funext b; exact propext ⟨fun _ => Square.greatest b,fun _ => Ent.refl⟩
  rw [e,Fibre.hiAp cb]
  exact Ent.refl

abbrev left := sel 0
abbrev right := sel 1

theorem different : pulse left ≠ pulse right := by
  intro e
  have h := lights left
  rw [e,lit,miss (show left ≠ right by decide),Tags.apBot] at h
  exact h

def watch : Observation where
  test j := lit left (ap j (pulse left)) ∧ lit right (ap j (pulse right))
  finite := by
    intro f p x
    exact both (finAp (finAp (finAp p (constFin _)) (constFin _)) (constFin _) x .ground)
      (finAp (finAp (finAp p (constFin _)) (constFin _)) (constFin _) x .ground)

theorem watched : watch.test identity := by
  change lit left (ap identity _) ∧ lit right (ap identity _)
  rw [identity,eval finId (closedPulse _),eval finId (closedPulse _)]
  exact ⟨lights _,lights _⟩

def V (w : Pure.Model.D) : Policy := fun t q =>
  policy [2] t q ∧ (t = T → q.holds w ∨ q.holds (pulse left) ∨ q.holds (pulse right))

theorem available {i} (ne : i ≠ sel 2) (nt : i ≠ T) (w q) : V w i q :=
  ⟨FiniteSelectors.outside (by simpa [FiniteSelectors.free] using ne) _,fun h => False.elim (nt h)⟩

theorem dark {i w x} (o : Ty.ok 0 i) (h : V w i tiny)
    (p : holds (V w) T initial x) : ¬ lit i x := by
  have e : ap (ap x (code i)) bot = bot := p i o tiny h bot cb (basic _ _ _)
  rw [lit,e]
  exact fun a => a

theorem separates (w) : watch.separates (V w) T w := by
  intro q h j _ z g
  rcases h.2 rfl with v|v|v
  · exact v
  · exact False.elim (dark (i := left) (FiniteSelectors.shape 0).1 (available (by decide) (by decide) _ _)
      (g _ (closedPulse _) v) z.1)
  · exact False.elim (dark (i := right) (FiniteSelectors.shape 1).1 (available (by decide) (by decide) _ _)
      (g _ (closedPulse _) v) z.2)

end F17.BooleanPairing.Head
