import FrontierResearch.MIterator.Shape

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

variable {A : Type}

/-- Take the inverse image of the result test, adding the bottom
pair so this defines a candidate even when the functions fail. -/
def pre (b : Can) (r s : D) : Can :=
  ⟨fun x => (x .a = bot ∧ x .b = bot) ∨ b.holds (act (two r s) x),Or.inl ⟨rfl,rfl⟩⟩

theorem preUniform {f : A → A → Can} (u : Uniform f) :
    Uniform (fun p q : A × D => pre (f p.1 q.1) p.2 q.2) := by
  obtain ⟨R,r,e⟩ := u
  let z (x : (A × D) × D) := x.2 = bot
  let read (x : (A × D) × D) := (x.1.1,ap x.1.2 x.2)
  exact ⟨_,(box z z).combine (r.pull read read) Or,
    fun p q x => or_congr Iff.rfl (e p.1 q.1 _)⟩

theorem firstPair {c} (m : small c) {x y : Row}
    (a : x .a = y .a) (b : x .b = y .b) : c.holds x ↔ c.holds y := by
  obtain ⟨R,_,e⟩ := m
  rw [e,e,a,b]

theorem preAt {c} (m : small c) {r : Row} (zero : c.holds (act r (diag bot))) (x) :
    (pre c (r .a) (r .b)).holds x ↔ c.holds (act r x) := by
  have a : c.holds (act (two (r .a) (r .b)) x) ↔ c.holds (act r x) :=
    firstPair m rfl rfl
  constructor
  · rintro (⟨l,u⟩|k)
    · exact (firstPair m (x := act r (diag bot)) (y := act r x)
        (congrArg (ap (r .a)) l.symm) (congrArg (ap (r .b)) u.symm)).mp zero
    · exact a.mp k
  · exact fun k => Or.inr (a.mpr k)

abbrev full := policy True
abbrev test (t : Ty) (ρ : Assignment) := interp full t ρ

/-- At the default tag every hidden candidate is allowed. For each
pair of functions r it suffices to use the largest possible relation
on closed tuples. Existence of any choice requires the bottom test. -/
theorem eliminate {b v ρ} (s : small (test b ρ)) (n : sign false 0 v) (f : Row) :
    (∀ c, holds full (stepBody b v) (extendAt 0 c ρ) f) ↔
    ∀ r, good r → holds full b ρ (act r (diag bot)) →
      holds full v (extendAt 0 (pre (test b ρ) (r .a) (r .b)) ρ) (act f r) := by
  constructor
  · intro h r g a
    apply h _ r g
    intro x _ m
    rw [weaken]
    exact (preAt s a _).mp m
  · intro h c r g e
    have a (x) (gx : good x) (m : c.holds x) : (test b ρ).holds (act r x) := by
      have d := e x gx m
      rwa [weaken] at d
    have z := a _ (fun _ => cb) c.base
    have sub (x) (gx : good x) (m : c.holds x) :
        (pre (test b ρ) (r .a) (r .b)).holds x := (preAt s z x).mpr (a x gx m)
    exact (varyClosed (W := full) sub v ρ 0 _).2 n (h r g z)

end F17.MIterator
