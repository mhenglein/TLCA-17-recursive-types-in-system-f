import FrontierResearch.Diagonal.Loop

/-! The program condition can sometimes be discharged by reading
only the carrier. Inspect quantifiers at negative positions. -/
namespace F17.Diagonal
open Pure.Model
open Tags (ap bot cb initial)
open Interaction (recursion)

def check (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => check (!p) a ∧ check p b
  | .all b => (p = false → safe 0 b) ∧ check p b

theorem change {n w} (e : w ≠ Fibre.hi) (t σ y) :
    (check true t → holds full t σ y → holds (guard n w) t σ y) ∧
    (check false t → holds (guard n w) t σ y → holds full t σ y) := by
  induction t generalizing σ y with
  | var _ => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b p q =>
    constructor
    · intro t h x v u; exact (q _ _).1 t.2 (h _ v ((p _ _).2 t.1 u))
    · intro t h x v u; exact (q _ _).2 t.2 (h _ v ((p _ _).1 t.1 u))
  | all b p =>
    constructor
    · intro t h i o c _; exact (p _ _).1 t.2 (h i o c trivial)
    · intro t h i o c _; exact (p _ _).2 t.2 (allowedAt o (t.1 rfl) e h c)

theorem fromType {n a c} (p : Has 0 [] c (.arr a n)) (s : check true n) :
    admissible n (start n c) :=
  (change (distinct p) n initial _).1 s (normal p n bot cb (basic _ _ _))

def rigid (n : Ty) := ∀ a, pattern n a → a = n

theorem impossible {n} (g : rigid n) (m k Γ) : ¬ contains (critical n true) k Γ m := by
  induction m generalizing k Γ with
  | var _ => exact fun e => e
  | app f x a b => exact fun e => e.elim (a _ _) (b _ _)
  | lam _ _ p => exact p _ _
  | gen _ p => exact p _ _
  | inst f a p =>
    rintro (u|⟨b,_,q,z,_⟩)
    · exact p _ _ u
    · exact z rfl (g a q)

theorem restricted {n c r a f} (o : n.ok 0) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) (h : Algebra.Law n c r) (u : rigid n) :
    atSite n false c ∧ ¬ check true n :=
  ⟨(necessary o p v h).resolve_right (impossible u r 0 []),
    fun z => impossible u r 0 [] (forced o p v h (fromType p z))⟩

end F17.Diagonal
