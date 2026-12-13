import FrontierResearch.Rows.Policy

/-! Accessibility is only needed in the main coordinate. The original
open equation still computes on that coordinate. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code key hit other start raw closedRaw differs answer builds noFix)
open Tags (ap cp cb bot closedAp)
open Joins (Observation identity)
open Interaction (recursion)

def trees : Can := ⟨fun x => answer.holds (x none),answer.base⟩

def separates (s : Observation) (W : Policy) (n : Ty) (w : D) :=
  ∀ q, W n q → ∀ j, good j → s.test (j none) →
    (∀ x, good x → q.holds x → holds W n initial (act j x)) → q.holds (diag w)

variable (s : Observation)

theorem accessible {W n c r f} (y : W (other n) trees)
    (p : holds W n initial (diag (start n c)))
    (z : holds W (recursion n f) initial (diag (raw n r)))
    (a : separates s W n (start n c)) :
    answer.holds (ap (s.call n c r) (start n c)) := by
  let w := start n c
  have hw : good (diag w) := fun _ => closedAp (closedRaw n c) _
  apply z (other n) (differs n).1 trees y (solo (s.step n w)) (soloGood (s.closed _ _)) _ (diag w) hw
  · rw [weaken]; exact p
  intro i _ q d j hj u v hv b x hx _
  change answer.holds (ap (ap (ap (ap (s.step n w) (code i)) (j none)) (v none)) (x none))
  rw [s.invoke _ _ (show Closed (code i) from cp _) (hj none) (hv none) (hx none)]
  change answer.holds (s.gate n w (code i) (j none) (v none))
  by_cases e : code i (key n) ∧ s.test (j none)
  · rw [s.success e]
    apply builds
    apply b (diag w) hw
    apply a q ((hit i n).mp e.1 ▸ d) j hj e.2
    intro t ht g
    have k := u t ht g
    rw [weaken,weaken] at k
    exact k
  · rw [s.silent e]
    exact answer.base

theorem criterion {W n c r f} (o : n.ok 0) (y : W (other n) trees)
    (p : holds W n initial (diag (start n c)))
    (z : holds W (recursion n f) initial (diag (raw n r)))
    (k : s.test identity) (a : separates s W n (start n c)) : ¬ Algebra.Law n c r :=
  fun h => noFix (accessible s y p z a) (s.self o h k)

end F17.Rows
