import FrontierResearch.SelectorArrows.Carrier

/-! Exact scope condition for admitting all substitutions. Both
children of a restricted arrow must be restricted, even for assignments
of just the two variables in X → Y. -/
namespace F17.SelectorArrows
open Pure.Model Diagonal ProperSubtree
open Tags (Can bot tiny cp ap absD eval extendAt)
open Tags.Boundary (finId)
open Fibre (hi)

def total : Can := ⟨fun _ => True,trivial⟩

theorem absent {J i} (v : i ∉ J) (q) : policy J (ty i) q := by
  apply outside
  intro j m e
  exact v ((injective e).symm ▸ m)

theorem notHigh (J i) : ¬ (Q J i).holds hi := fun h =>
  noGround (show Closed hi from cp _) (inside J i hi h) .refl

theorem twoHoles {J V a b} (k : accepts (policy J) V) (m : Tree.arr a b ∈ J)
    {u v} (p : policy J (ty a) u) (q : policy J (ty b) v) (f) :
    (∀ x, Closed x → u.holds x → v.holds (ap f x)) ↔ (Q J (.arr a b)).holds f := by
  let τ := extend (ty a) (fun _ => ty b)
  let σ := extendAt 0 u (fun _ => v)
  have l : legal τ := by intro i; cases i; exact (shape a).1; exact (shape b).1
  have h : agrees (policy J) τ σ := by intro i; cases i; exact p; exact q
  exact k l h (.arr (.var 0) (.var 1)) _ m rfl f

theorem children {J V a b} (k : accepts (policy J) V) (m : Tree.arr a b ∈ J) :
    a ∈ J ∧ b ∈ J := by
  constructor
  · apply Classical.byContradiction
    intro d
    have w := twoHoles k m (absent d tiny) (own J b) (absD (fun x => x))
    have h := w.mp (by
      intro x c z
      rw [eval finId c,show x = bot from z]
      exact (Q J b).base)
    have c : Closed hi := cp _
    have y := (twoHoles k m (absent d total) (own J b) _).mpr h hi c trivial
    rw [eval finId c] at y
    exact notHigh _ _ y
  apply Classical.byContradiction
  intro d
  exact notHigh J _ ((twoHoles k m (own J a) (absent d total) hi).mp (fun _ _ _ => trivial))

theorem necessary {J V} (k : accepts (policy J) V) : Nested J := by
  intro i
  induction i with
  | atom s => exact fun _ p => FiniteSelectors.Carrier.coversBare _ p (FiniteSelectors.shape s).2.1
  | arr a b l r =>
    intro m p
    obtain ⟨x,y⟩ := children k m
    exact ⟨⟨fun _ => ⟨a,x,rfl⟩,l x _⟩,⟨fun _ => ⟨b,y,rfl⟩,r y _⟩⟩

theorem admission (J) : accepts (policy J) (policy J) ↔ Nested J :=
  ⟨necessary,fun z => (repair z (original J)).1⟩

theorem guardedAdmission {J n w} (d : free J n) (e : w ≠ hi) :
    accepts (policy J) (add (policy J) n w) ↔ Nested J :=
  ⟨necessary,fun z => (repair z (guarded d e)).1⟩

end F17.SelectorArrows
