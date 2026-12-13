import FrontierResearch.Diagonal.Typing

namespace F17.Diagonal
open Pure.Model
open Tags (initial bot cb ap)

/-- A compound pattern which can instantiate to the entire carrier. -/
def pattern (n a : Ty) := (¬ ∃ i, a = .var i) ∧ ∃ τ, legal τ ∧ fill τ a 0 = n

/-- While checking r the literal N is already permitted. -/
def critical (n : Ty) (later : Bool) : Sites := fun a b =>
  pattern n a ∧ (later = true → a ≠ n) ∧ ¬ safe 0 b

def atSite (n later m) := contains (critical n later) 0 [] m

def admissible (n : Ty) (w) := holds (guard n w) n initial w
def start (n c) := ap (raw n c) bot

theorem distinct {c a n} (p : Has 0 [] c (.arr a n)) : start n c ≠ Fibre.hi := by
  have h : holds full n initial (start n c) := normal p n _ cb (basic _ _ _)
  intro e
  rw [e] at h
  exact rejects validVV trivial n h

theorem permit {n : Ty} (o : n.ok 0) {w} (e : w ≠ Fibre.hi)
    {later} (ok : later = true → admissible n w) :
    permits (guard n w) (critical n later) := by
  intro a b τ σ f l h miss p
  by_cases t : safe 0 b
  · exact allowedAt (filledClosed l _ _) t e p _
  apply p _ (filledClosed l _ _)
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [interp,fill,holds] using h i
  intro g
  by_cases q : later = true ∧ a = n
  · obtain ⟨y,rfl⟩ := q
    left
    change holds _ _ σ w
    rw [fixed o _ σ initial]
    exact ok y
  exact False.elim (miss ⟨⟨v,τ,l,g⟩,fun z eq => q ⟨z,eq⟩,t⟩)

theorem passes {n : Ty} (o : n.ok 0) {w} (e : w ≠ Fibre.hi)
    {later} (ok : later = true → admissible n w)
    {m t} (p : Has 0 [] m t) (h : ¬ atSite n later m) :
    holds (guard n w) t initial (raw n m) :=
  typing (permit o e ok) p h (legalBase n) (fun _ a => False.elim ((differs n).2 a))
    Stream.Raw.valid (by intro i a z; simp at z)

theorem accepted {n : Ty} (o : n.ok 0) {a c} (p : Has 0 [] c (.arr a n))
    (h : ¬ atSite n false c) : admissible n (start n c) :=
  passes o (distinct p) (fun t => by contradiction) p h _ cb (basic _ _ _)

end F17.Diagonal
