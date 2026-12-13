import FrontierResearch.ProperSubtree.Bounds

/-! A reusable test for a single rigid component K. Equality is
required at that tag because both signs are allowed in the carrier. -/
namespace F17.ProperSubtree.Exact
open Pure.Model Diagonal
open Tags (Can initial)
open Interaction (recursion)

def scope (k : Ty) : Scope := fun _ t => t = k
def policy (k : Ty) (Q : Can) : Policy := fun t q => t = k → ∀ x, q.holds x ↔ Q.holds x

theorem outside {t k} (Q) (v : t ≠ k) (q) : policy k Q t q := fun e => False.elim (v e)

structure Solution (k : Ty) (Q : Can) : Prop where
  valid : k.ok 0
  bare : Diagonal.bare k
  plus : check true k
  minus : check false k
  original : ∀ x, Q.holds x ↔ holds (policy k Q) k initial x

variable {k : Ty} {Q : Can} (s : Solution k Q)
include s

theorem guarded {n w} (u : n ≠ k) (e : w ≠ Fibre.hi) (x) :
    Q.holds x ↔ holds (add (policy k Q) n w) k initial x := by
  rw [s.original]
  have h := move (outside Q u) e k initial x
  exact ⟨h.1 s.plus,h.2 s.minus⟩

theorem repair {V : Policy} (p : ∀ x, Q.holds x ↔ holds V k initial x) :
    accepts (policy k Q) V ∧ Bridge (scope k) (policy k Q) V := by
  constructor
  · intro τ σ l h a
    by_cases v : ∃ i, a = Ty.var i
    · obtain ⟨i,rfl⟩ := v
      simpa [interp,fill,holds] using h i
    intro e x
    have d := Diagonal.unique s.bare a ⟨v,τ,l,e⟩
    subst a
    change holds V k σ x ↔ Q.holds x
    rw [fixed s.valid V σ initial]
    exact (p x).symm
  constructor
  · intro t q m u x y
    change t = k at m
    subst t
    exact (u rfl x).mpr ((p x).mpr y)
  · intro t q m u x y
    change t = k at m
    subst t
    exact (p x).mp ((u rfl x).mp y)

theorem ready {n} (u : n ≠ k) (r : covers (scope k) true n) :
    Ready (scope k) (policy k Q) n :=
  ⟨r,outside Q u,⟨Q,fun _ _ => Iff.rfl⟩,(repair s s.original).1,
    fun _ e => repair s (guarded s u e)⟩

theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers (scope k) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  by_cases u : n = k
  · subst n
    exact Diagonal.noRule o s.bare g p v
  obtain ⟨t,y,m⟩ := spare [n,k]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  exact (ready s u z).noRule o g y m.1 (outside Q m.2) p v

end F17.ProperSubtree.Exact
