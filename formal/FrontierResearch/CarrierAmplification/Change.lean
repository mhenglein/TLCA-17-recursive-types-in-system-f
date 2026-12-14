import FrontierResearch.CarrierAmplification.Operations

/-! The split demands a negative binder that distinguishes
one predicate from every other predicate on closed values. -/
namespace F17.CarrierAmplification
open Pure.Model Diagonal FiniteSpecialisation.Relative
open Tags (initial extendAt)

def check (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => check (!p) a ∧ check p b
  | .all t => (p = false → safe 0 t ∨ domains 0 t) ∧ check p t

variable {b c : Ty}

theorem change (ne : b ≠ c) (t σ y) :
    (check true t → holds (upper b c dark) t σ y → holds (lower b c dark) t σ y) ∧
    (check false t → holds (lower b c dark) t σ y → holds (upper b c dark) t σ y) := by
  induction t generalizing σ y with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr _ _ p q =>
    constructor
    · exact fun t h x v u => (q _ _).1 t.2 (h _ v ((p _ _).2 t.1 u))
    · exact fun t h x v u => (q _ _).2 t.2 (h _ v ((p _ _).1 t.1 u))
  | all t ih =>
    constructor
    · exact fun g h i o q u => (ih _ _).1 g.2 (h i o q (Or.inl u))
    · intro g h i o q u
      rcases u with u|⟨rfl,rfl⟩
      · exact (ih _ _).2 g.2 (h i o q u)
      · apply restore (g.1 rfl)
        exact fun r a => (ih _ _).2 g.2 (h _ o r ⟨fun _ => a,fun v => False.elim (ne v)⟩)

theorem necessary {n e d} (h : Embeds 0 (T n) n e d) : ¬ check true n := by
  intro g
  obtain ⟨b,c,ne,_,_,y,_,k⟩ := deletion h
  exact (k dark).2 ((change ne n initial y).1 g (k dark).1)

end F17.CarrierAmplification
