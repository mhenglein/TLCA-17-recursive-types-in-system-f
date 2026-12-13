import FrontierResearch.Joins.Palette

/-! The polarity condition is local to the handler. Nested positive
binders in the carrier need to restore only one omitted predicate. -/
namespace F17.Joins
open Pure.Model Diagonal
open Tags (Can extendAt)
open Probes (width top)
open Instances (sign)

def reduced (l : List Ty) (q : Can) := q = top ∨ ∃ a ∈ l, q = omitOne a
def options (l : List Ty) (q : Can) := q = palette ∨ reduced l q
def small (W : Policy) (i : Ty) (l : List Ty) : Policy := fun t q =>
  W t q ∧ (t = i → reduced l q)

/-- p = true means a position positive within the handler itself. -/
def check (m : Nat) : Bool → Ty → Prop
  | _, .var _ => True
  | p, .arr a b => check m (!p) a ∧ check m p b
  | p, .all b =>
    (p = false → sign false 0 b ∨ (direct 0 b ∧ width b < m)) ∧ check m p b

theorem recover {W i l σ y b} (h : ∀ q, W i q ↔ options l q) (d : l.Nodup)
    (s : sign false 0 b ∨ (direct 0 b ∧ width b < l.length))
    (p : holds (small W i l) (.all b) σ y) (o : Ty.ok 0 i) :
    holds (small W i l) b (extendAt 0 palette σ) (Tags.ap y (code i)) := by
  rcases s with r|⟨r,g⟩
  · have k := p i o top ⟨(h _).mpr (.inr (.inl rfl)),fun _ => .inl rfl⟩
    exact (vary (c := palette) (d := top) (fun _ _ => trivial) b σ 0 _).2 r k
  · apply restore r d g
    intro a v
    have e : reduced l (omitOne a) := .inr ⟨a,v,rfl⟩
    exact p i o _ ⟨(h _).mpr (.inr e),fun _ => e⟩

theorem move {W : Policy} {i l} (h : ∀ q, W i q ↔ options l q) (d : l.Nodup)
    (t σ y) :
    (check l.length true t → holds W t σ y → holds (small W i l) t σ y) ∧
    (check l.length false t → holds (small W i l) t σ y → holds W t σ y) := by
  induction t generalizing σ y with
  | var _ => exact ⟨fun _ p => p,fun _ p => p⟩
  | arr a b u v =>
    constructor
    · intro s p x g r; exact (v _ _).1 s.2 (p x g ((u _ _).2 s.1 r))
    · intro s p x g r; exact (v _ _).2 s.2 (p x g ((u _ _).1 s.1 r))
  | all b u =>
    constructor
    · intro s p j o q r; exact (u _ _).1 s.2 (p j o q r.1)
    · intro s p j o q r
      apply (u _ _).2 s.2
      by_cases e : j = i
      · subst j
        rcases (h q).mp r with rfl|z
        · exact recover h d (s.1 rfl) p o
        · exact p i o q ⟨r,fun _ => z⟩
      exact p j o q ⟨r,fun t => False.elim (e t)⟩

def carrier (u : Ty) := Ty.all (.arr (.all u) (.var 0))

theorem transfer {W : Policy} {is l : List Ty} {u σ y}
    (h : ∀ i ∈ is, ∀ q, W i q ↔ options l q)
    (d : l.Nodup) (two : ∀ t, ∃ i ∈ is, t ≠ i) (g : check l.length true (.all u))
    (p : ∀ i ∈ is, holds (small W i l) (carrier u) σ y) : holds W (carrier u) σ y := by
  intro t o q z x v b
  obtain ⟨i,m,e⟩ := two t
  exact p i m t o q ⟨z,fun j => False.elim (e j)⟩ x v ((move (h i m) d _ _ _).1 g b)

end F17.Joins
