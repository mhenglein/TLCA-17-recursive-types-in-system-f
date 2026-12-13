import FrontierResearch.Diagonal.Policy

/-! At a safe binder the two available enlargements test every
candidate. A direct argument such as the input of X → X is harmless. -/
namespace F17.Diagonal
open Pure.Model Instances
open Tags (Can extendAt next)

def safe (k : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => sign true k a ∧ safe k b
  | .all b => safe (k+1) b

theorem vary {W : Policy} {c d : Can} (sub : ∀ x, c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (sign true j t → holds W t (extendAt j c ρ) x → holds W t (extendAt j d ρ) x) ∧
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
    · intro p f u g r
      exact (hb _ _ _).1 p.2 (f _ g ((ha _ _ _).2 p.1 r))
    · intro p f u g r
      exact (hb _ _ _).2 p.2 (f _ g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i a m l
      rw [← next]
      exact (ih _ _ _).1 p (by rw [next]; exact f i a m l)
    · intro p f i a m l
      rw [← next]
      exact (ih _ _ _).2 p (by rw [next]; exact f i a m l)

def extra (q : Can) (x : D) : Can := ⟨fun y => q.holds y ∨ y = x,.inl q.base⟩

theorem meet {q : Can} {u v} (e : u ≠ v) {k t} (s : safe k t) {W σ y}
    (a : holds W t (extendAt k (extra q u) σ) y)
    (b : holds W t (extendAt k (extra q v) σ) y) :
    holds W t (extendAt k q σ) y := by
  induction t generalizing k σ y with
  | var i =>
    by_cases i0 : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte,extra] at a b ⊢
      exact a.elim id (fun m => b.elim id (fun p => False.elim (e (m.symm.trans p))))
    · simpa [holds,extendAt,i0] using a
  | arr d t _ p =>
    intro x g h
    apply p s.2
    · exact a x g ((vary (d := extra q u) (fun _ z => Or.inl z) d σ k x).1 s.1 h)
    · exact b x g ((vary (d := extra q v) (fun _ z => Or.inl z) d σ k x).1 s.1 h)
  | all t p =>
    intro i o c l
    rw [← next]
    apply p s
    · rw [next]; exact a i o c l
    · rw [next]; exact b i o c l

theorem allowedAt {n w} {t i : Ty} (o : i.ok 0) {σ y} (s : safe 0 t)
    (e : w ≠ Fibre.hi) (h : holds (guard n w) (.all t) σ y) (q) :
    holds (guard n w) t (extendAt 0 q σ) (Tags.ap y (code i)) :=
  meet e s (h i o _ (fun _ => Or.inl (Or.inr rfl)))
    (h i o _ (fun _ => Or.inr (Or.inr rfl)))

end F17.Diagonal
