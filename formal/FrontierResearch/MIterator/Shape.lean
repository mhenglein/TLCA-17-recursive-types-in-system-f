import FrontierResearch.Rectangles.Extra

/-! A negative binder supplies one function leaving the hidden type.
Its codomain B is independent of X. The tail can use X negatively. -/
namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

def stepBody (b v : Ty) : Ty := .arr (.arr (.var 0) (b.liftAt 0)) v
def step (b v : Ty) : Ty := .all (stepBody b v)

inductive Shape : Bool → Ty → Prop where
  | var (p i) : Shape p (.var i)
  | arr {p a b} : Shape (!p) a → Shape p b → Shape p (.arr a b)
  | poly {p a} : Shape p a → Shape p (P a)
  | call {b v} : Shape true b → Shape false v → sign false 0 v → Shape false (step b v)

theorem simple {t} (u : Body t) (p) : Shape p t := by
  induction u generalizing p with
  | var i => exact .var _ _
  | arr _ _ a b => exact .arr (a _) (b _)
  | poly _ a => exact .poly (a _)

/-- An inclusion on closed tuples suffices. On the positive side the
tested tuple must be closed. On the negative side the first occurrence
of the variable lies below a domain, where typing already demands it. -/
theorem varyClosed {W : Policy} {c d : Can} (sub : ∀ x, good x → c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (sign true j t → good x → holds W t (extendAt j c ρ) x → holds W t (extendAt j d ρ) x) ∧
    (sign false j t → holds W t (extendAt j d ρ) x → holds W t (extendAt j c ρ) x) := by
  induction t generalizing ρ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p g f u h r
      exact (hb _ _ _).1 p.2 (Algebra.actGood g u) (f _ h ((ha _ _ _).2 p.1 r))
    · intro p f u h r
      exact (hb _ _ _).2 p.2 (f _ h ((ha _ _ _).1 p.1 h r))
  | all b ih =>
    constructor
    · intro p g f i a m
      rw [← Square.next]
      exact (ih _ _ _).1 p (Algebra.actGood g _) (by rw [Square.next]; exact f i a m)
    · intro p f i a m
      rw [← Square.next]
      exact (ih _ _ _).2 p (by rw [Square.next]; exact f i a m)

/-- At a positive position every baseline test suffices for the full
policy. At a negative position the full policy implies the baseline. -/
theorem transfer {p t} (h : Shape p t) (ρ x) :
    holds (policy (!p)) t ρ x → holds (policy p) t ρ x := by
  induction h generalizing ρ x with
  | var => exact id
  | @arr p a b _ _ ha hb =>
    intro f u g r
    apply hb
    apply f u g
    apply ha
    rwa [Bool.not_not]
  | poly _ ih =>
    rw [polyTest,polyTest]
    exact fun f i w u g => ih _ _ (f i w u g)
  | @call b v _ _ _ hb hv =>
    intro f i c w r g k
    have a : policy true i c := by
      rcases w with ⟨u,e|e|⟨e,_⟩⟩
      · exact ⟨u,Or.inl e⟩
      · exact ⟨u,Or.inr (.inl e)⟩
      · contradiction
    apply hv
    apply f i c a r g
    intro y hy m
    rw [weaken]
    exact hb _ _ (by have := k y hy m; rwa [weaken] at this)

end F17.MIterator
