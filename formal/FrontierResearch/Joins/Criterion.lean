import FrontierResearch.Joins.Observe

namespace F17.Joins.Observation
open Pure.Model
open F17.Stream hiding code
open Diagonal
open Tags (Can ap cp cb bot initial closedAp)
open Interaction (recursion)

/-- If a map from q to N passes the observation, q contains w. -/
def separates (s : Observation) (W : Policy) (n : Ty) (w : D) :=
  ∀ q, W n q → ∀ j, Closed j → s.test j →
    (∀ x, Closed x → q.holds x → holds W n initial (ap j x)) → q.holds w

variable (s : Observation)

def call (n c r) := ap (ap (raw n r) (code (other n))) (s.step n (start n c))

theorem accessible {W n c r f} (y : W (other n) answer)
    (p : holds W n initial (start n c)) (z : holds W (recursion n f) initial (raw n r))
    (a : s.separates W n (start n c)) :
    answer.holds (ap (s.call n c r) (start n c)) := by
  let w := start n c
  apply z (other n) (differs n).1 answer y (s.step n w) (s.closed _ _) _ w (closedAp (closedRaw n c) _)
  · rw [weaken]; exact p
  intro i _ q d j hj u v hv b x hx _
  rw [s.invoke _ _ (show Closed (code i) from cp _) hj hv hx]
  change answer.holds (s.gate n w (code i) j v)
  by_cases e : code i (key n) ∧ s.test j
  · rw [s.success e]
    apply builds
    apply b w (closedAp (closedRaw n c) _)
    apply a q ((hit i n).mp e.1 ▸ d) j hj e.2
    intro y hy g
    have k := u y hy g
    rw [weaken,weaken] at k
    exact k
  · rw [s.silent e]
    exact answer.base

theorem self {n c r} (o : n.ok 0) (h : Algebra.Law n c r) (k : s.test identity) :
    ap (s.call n c r) (start n c) = grow (ap (s.call n c r) (start n c)) := by
  let w := start n c
  let g := s.step n w
  let t := code (other n)
  let ξ := push t (coded (base n))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := s.closed n w
  have ct : Closed t := cp _
  have e := sound h ((valid (base n)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have fr : val (Algebra.foldAt r) ξ ρ = s.call n c r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 t (coded (base n)) from (insert_zero _ _).symm,tagUp,
      packed (legalBase _),literal o]
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = identity := by
    rw [val,tn]
    exact Tags.eval (Tags.constFin identity) (cp _)
  have cr : Closed (s.call n c r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [fr,lift,tn,idEq,s.invoke n w (show Closed (code n) from cp _) ci cr cb,
    s.success (n := n) (t := code n) ⟨Ent.refl,k⟩] at e
  exact e

theorem criterion {W : Policy} {n c r f} (o : n.ok 0) (y : W (other n) answer)
    (p : holds W n initial (start n c)) (z : holds W (recursion n f) initial (raw n r))
    (k : s.test identity) (a : s.separates W n (start n c)) : ¬ Algebra.Law n c r :=
  fun h => noFix (s.accessible y p z a) (s.self o h k)

end F17.Joins.Observation
