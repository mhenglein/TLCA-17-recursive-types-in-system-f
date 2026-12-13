import FrontierResearch.SelectorReader.Recovery

namespace F17.SelectorReader
open Pure.Model
open Tags (Can extendAt)
open ProperSubtree (Scope covers)

def Q (i : Slot) : Can := ⟨L i,(bounds.complete i).base⟩
def policy : Policy := fun t q =>
  Good q.holds ∧ ∀ i, t = ty i → ∀ x, q.holds x ↔ L i x

theorem outside {t q} (d : Free t) (g : Good q.holds) : policy t q := by
  refine ⟨g,?_⟩
  rintro (_|_) h
  · exact False.elim (d.1 h)
  exact False.elim (d.2 h)

theorem own (s) : policy (ty s) (Q s) := by
  refine ⟨goodL _,?_⟩
  intro i e
  have : s = i := by cases s <;> cases i <;> simp_all [ty,I,B]
  subst i
  exact fun _ => Iff.rfl

theorem soundPolicy : Sound policy :=
  ⟨fun _ _ v => v.1,⟨_,(shape .one).1,_,own .one⟩⟩

def front : Slot → Ty
  | .one => .var 0
  | .read => .arr I (.var 0)

theorem meaning (s) (r : ∀ (q : Can) x, Input s (L .one) q.holds x ↔
    holds policy (front s) (extendAt 0 q initial) x) (f) :
    L s f ↔ holds policy (ty s) initial f := by
  have e : ty s = .all (.arr (front s) (.var 0)) := by cases s <;> rfl
  rw [fixedPoint,e]
  constructor
  · intro v t o q k x c a
    have m := (goodHolds soundPolicy (front s) (σ := extendAt 0 q initial)
      (by intro j; cases j; exact k.1; exact smallGood)).cap c a
    have u := (r _ _).mpr a
    by_cases h : ∃ j, t = ty j
    · obtain ⟨i,rfl⟩ := h
      exact (k.2 i rfl _).mpr (v.2 i x c m (inputMono (same L .one)
        (fun y h => (k.2 i rfl y).mp h) u))
    exact v.1 t o ⟨fun b => h ⟨.one,b⟩,fun b => h ⟨.read,b⟩⟩ q k.1 x c m u
  intro p
  exact ⟨fun t o d q g x c _ a => p t o q (outside d g) x c ((r q x).mp a),
    fun i x c _ a => p (ty i) (shape i).1 (Q i) (own i) x c ((r _ _).mp a)⟩

theorem original (s f) : L s f ↔ holds policy (ty s) initial f := by
  have i := meaning .one (fun _ _ => Iff.rfl)
  cases s with
  | one => exact i f
  | read =>
    apply meaning
    intro q x
    have e (y) : L .one y ↔ holds policy I (extendAt 0 q initial) y := by
      rw [i,fixed (shape .one).1 policy initial (extendAt 0 q initial)]
      exact Iff.rfl
    exact ⟨fun p y c u => p y c ((e y).mpr u),fun p y c u => p y c ((e y).mp u)⟩

def scope : Scope := fun _ t => ∃ i, t = ty i

theorem parts (s p) : covers scope p (ty s) := by
  cases s <;> simp [ty,I,B,covers,Ty.ok]
  exact ⟨.one,rfl⟩

/-- A type expression filling to B may expose the literal I or a hole
instantiated with I. Compare both signs through every such expression. -/
theorem repair {V} (w : Sound V) (p : ∀ i f, L i f ↔ holds V (ty i) initial f) :
    accepts policy V ∧ Bridge scope policy V := by
  have b : Bridge scope policy V := by
    constructor
    · rintro t q ⟨i,rfl⟩ u x y
      exact (u.2 i rfl x).mpr ((p i x).mpr y)
    · rintro t q ⟨i,rfl⟩ u x y
      exact (p i x).mp ((u.2 i rfl x).mp y)
  refine ⟨?_,b⟩
  intro τ σ l h a
  refine ⟨goodHolds w a (fun i => (h i).1),?_⟩
  intro i e x
  have z := compareFill b l a 0 σ x h
  rw [e] at z
  change holds V a σ x ↔ L i x
  rw [p,fixed (shape i).1 V initial σ]
  exact ⟨z.2 (fun _ _ => ⟨i,rfl⟩) (parts i false),
    z.1 (fun _ _ => ⟨i,rfl⟩) (parts i true)⟩

theorem before : accepts policy policy := (repair soundPolicy original).1

end F17.SelectorReader
