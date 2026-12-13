import FrontierResearch.Algebra.Controls

/-! Count rows with the left and right parameters included.
Each predicate can depend on all parameters of its own side. -/
namespace F17.Rectangles
open Pure.Model Square Fibre

variable {A B C E : Type}

def FiniteRows (R : A → B → Prop) := ∃ l : List (B → Prop), ∀ x, R x ∈ l

theorem constant (Q : B → Prop) : FiniteRows (fun _ : A => Q) :=
  ⟨[Q],fun _ => List.mem_singleton.mpr rfl⟩

theorem FiniteRows.pull {R : A → B → Prop} (r : FiniteRows R)
    (f : C → A) (g : E → B) : FiniteRows (fun x y => R (f x) (g y)) := by
  obtain ⟨l,h⟩ := r
  exact ⟨l.map (fun q y => q (g y)),fun x => List.mem_map.mpr ⟨_,h (f x),rfl⟩⟩

theorem FiniteRows.combine {R S : A → B → Prop} (r : FiniteRows R)
    (s : FiniteRows S) (op : Prop → Prop → Prop) :
    FiniteRows (fun x y => op (R x y) (S x y)) := by
  obtain ⟨as,h⟩ := r
  obtain ⟨bs,k⟩ := s
  exact ⟨as.flatMap (fun p => bs.map (fun q y => op (p y) (q y))),
    fun x => List.mem_flatMap.mpr ⟨_,h x,List.mem_map.mpr ⟨_,k x,rfl⟩⟩⟩

theorem box (p : A → Prop) (q : B → Prop) :
    FiniteRows (fun x y => p x ∧ q y) := by
  refine ⟨[q,fun _ => False],fun x => ?_⟩
  by_cases a : p x <;> simp [a]

/-- Both choices are independent. No bound on C or E is needed. -/
theorem FiniteRows.quantify {R : A × C → B × E → Prop} (r : FiniteRows R) :
    FiniteRows (fun a b => ∀ c e, R (a,c) (b,e)) := by
  obtain ⟨l,h⟩ := r
  refine ⟨meets (l.map (fun p b => ∀ e, p (b,e))),fun a => ?_⟩
  exact inter (fun c b => ∀ e, R (a,c) (b,e))
    (fun c => List.mem_map.mpr ⟨_,h (a,c),rfl⟩)

theorem allList (l : List C) (R : C → A → B → Prop)
    (r : ∀ c ∈ l, FiniteRows (R c)) : FiniteRows (fun a b => ∀ c ∈ l, R c a b) := by
  induction l with
  | nil =>
    simpa using (constant (A := A) (fun _ : B => True))
  | cons c l ih =>
    simp only [List.forall_mem_cons]
    exact (r _ List.mem_cons_self).combine (ih (fun _ m => r _ (List.mem_cons_of_mem _ m))) And

end F17.Rectangles
