import FrontierResearch.Probes.Values

/-! Recover the whole test if each positive binder off the spine
uses its bound variable only negatively. -/
namespace F17.Probes
open Pure.Model Diagonal
open Tags (extendAt ap count)
open Instances (sign)

def check : Bool → Ty → Prop
  | _, .var _ => True
  | p, .arr a b => check (!p) a ∧ check p b
  | p, .all b => (p = false → sign false 0 b) ∧ check p b

def allowed : Ty → Prop
  | .var _ => True
  | .arr a b => check true a ∧ allowed b
  | .all b => allowed b

theorem move (n w l i t σ y) :
    (check true t → holds (big n w l) t σ y → holds (small n w l i) t σ y) ∧
    (check false t → holds (small n w l i) t σ y → holds (big n w l) t σ y) := by
  induction t generalizing σ y with
  | var _ => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b p q =>
    constructor
    · intro t h x v u; exact (q _ _).1 t.2 (h _ v ((p _ _).2 t.1 u))
    · intro t h x v u; exact (q _ _).2 t.2 (h _ v ((p _ _).1 t.1 u))
  | all b p =>
    constructor
    · intro t h j o c k; exact (p _ _).1 t.2 (h j o c k.1)
    · intro t h j o c k
      apply (p _ _).2 t.2
      by_cases m : j = i
      · have a := h j o top ⟨fun _ => .inl trivial,fun _ => rfl⟩
        exact (vary (c := c) (d := top) (fun _ _ => trivial) b σ 0 _).2 (t.1 rfl) a
      · exact h j o c ⟨k,fun e => False.elim (m e)⟩

theorem support {n w l t σ y} (g : allowed t) (h : ¬ holds (big n w l) t σ y) :
    ∃ u : List Ty, u.length ≤ count t ∧ ∀ i, i ∉ u → ¬ holds (small n w l i) t σ y := by
  induction t generalizing σ y with
  | var _ => exact ⟨[],Nat.le_refl 0,fun _ _ => h⟩
  | arr a b _ p =>
    by_cases k : ∃ x, Closed x ∧ holds (big n w l) a σ x ∧
        ¬ holds (big n w l) b σ (ap y x)
    · obtain ⟨x,v,u,z⟩ := k
      obtain ⟨us,m,e⟩ := p g.2 z
      exact ⟨us,m,fun i d f => e i d (f _ v ((move n w l i a _ x).1 g.1 u))⟩
    · exact False.elim (h (fun x v u => Classical.byContradiction (fun z => k ⟨x,v,u,z⟩)))
  | all b p =>
    by_cases k : ∃ j, Ty.ok 0 j ∧ ∃ c, big n w l j c ∧
        ¬ holds (big n w l) b (extendAt 0 c σ) (ap y (code j))
    · obtain ⟨j,o,c,v,z⟩ := k
      obtain ⟨us,m,e⟩ := p g z
      refine ⟨j :: us,Nat.succ_le_succ m,?_⟩
      intro i d f
      apply e i (fun u => d (List.mem_cons_of_mem _ u))
      exact f j o c ⟨v,fun h => False.elim (d (List.mem_cons.mpr (.inl h.symm)))⟩
    · exact False.elim (h (fun j o c v => Classical.byContradiction (fun z => k ⟨j,o,c,v,z⟩)))

theorem transfer {n w l t σ y} (g : allowed t) (m : count t < List.length l)
    (d : l.Nodup) (p : ∀ i ∈ l, holds (small n w l i) t σ y) :
    holds (big n w l) t σ y := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,k,v⟩ := support g h
  have sub : l ⊆ u := fun {i} e => Classical.byContradiction (fun b => v i b (p i e))
  exact Nat.not_lt_of_ge (Nat.le_trans (d.length_le_of_subset sub) k) m

end F17.Probes
