import FrontierResearch.ExactStep.Record

/-! All comparisons belong to the result predicate. A whole set of
open answers can be excluded at once, even for a non-rigid carrier. -/
namespace F17.ExactStep
open Pure.Model Diagonal ProperSubtree
open Tags (ap bot cb cp Can initial extendAt eval closedAp)
open Interaction (recursion)

def outside (n : Ty) (r : Tm) (S : D → Prop) : Can where
  holds x := ∀ p, S p → x ≠ output n r p
  base _ _ := (present _ _ _ _).symm

/-- All four arguments of a failed step are determined. The last
predicate uses exactly the context of the step body in recursion. -/
structure Cut (W : Policy) (n f : Ty) (r : Tm) (S : D → Prop) (p : D) (q : Can) : Prop where
  chosen : S p
  clean : Closed p
  allowed : W n q
  inside : ∀ x, Closed x → q.holds x → holds W n initial x
  avoids : ∀ x, Closed x → q.holds x → (outside n r S).holds (ap (call n r) x)
  shape : holds W f (extendAt 0 q (extendAt 0 (outside n r S) initial)) p

variable {n f : Ty} {c r : Tm} {W : Policy} {S : D → Prop}

theorem extract (o : n.ok 0) (law : Algebra.Law n c r)
    (recursor : holds W (recursion n f) initial (raw n r))
    (permit : W (other n) (outside n r S))
    {p} (cp' : Closed p) (sp : S p) (input : holds W n initial (ap (raw n c) p)) :
    ∃ v q, Cut W n f r S v q := by
  apply Classical.byContradiction
  intro none
  have misses : (outside n r S).holds (ap (call n r) (ap (raw n c) p)) := by
    apply recursor (other n) (differs n).1 _ permit step closedStep _ (ap (raw n c) p) (closedAp (closedRaw n c) p)
    · rw [weaken]; exact input
    intro i _ q legal j cj hj u cu hu a ca ha
    rw [run (show Closed (code i) from cp _) cj cu ca]
    intro v hv eq
    obtain ⟨tagEq,mapEq,recEq,argEq⟩ := fields eq
    have same : i = n := (hit i n).mp (tagEq.symm ▸ (show code n (key n) from Ent.refl))
    subst i j u v
    apply none
    refine ⟨a,q,hv,ca,legal,?_,hu,ha⟩
    intro x cx hx
    have h := hj x cx hx
    rw [weaken,weaken,Joins.identity,eval Tags.Boundary.finId cx] at h
    exact h
  exact misses p sp (equation o law cp')

theorem Cut.omits {v q} (cut : Cut W n f r S v q) (o : n.ok 0)
    (law : Algebra.Law n c r) {p} (cp' : Closed p) (sp : S p) :
    ¬ q.holds (ap (raw n c) p) :=
  fun h => cut.avoids _ (closedAp (closedRaw _ _) _) h p sp (equation o law cp')

/-- A useful form for any closed type. All type substitutions, including
nonliteral matches, must be justified by the policy. -/
theorem family (o : n.ok 0) (law : Algebra.Law n c r)
    (hr : Has 0 [] r (recursion n f)) (k : accepts W W) (free : ∀ q, W (other n) q)
    {p} (cp' : Closed p) (sp : S p) (input : holds W n initial (ap (raw n c) p)) :
    ∃ v q, Cut W n f r S v q ∧ ∀ z, Closed z → S z → ¬ q.holds (ap (raw n c) z) := by
  obtain ⟨v,q,h⟩ := extract o law (typed k (free Tags.tiny) hr) (free _) cp' sp input
  exact ⟨v,q,h,fun _ a b => h.omits o law a b⟩

end F17.ExactStep
