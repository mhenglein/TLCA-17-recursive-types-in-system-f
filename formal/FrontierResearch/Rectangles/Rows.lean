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

/-- All conjunctions of predicates from a finite list. -/
def intersections : List (B → Prop) → List (B → Prop)
  | [] => [fun _ => True]
  | p :: ps => intersections ps ++ (intersections ps).map (fun q b => p b ∧ q b)

theorem member {l : List (B → Prop)} (q : A → B → Prop)
    (h : ∀ a, q a ∈ l) : (fun y => ∀ a, q a y) ∈ intersections l := by
  induction l generalizing A with
  | nil =>
    have e (i : A) : False := List.not_mem_nil (h i)
    exact List.mem_singleton.mpr (funext fun _ => propext
      ⟨fun _ => trivial,fun _ i => False.elim (e i)⟩)
  | cons p l ih =>
    simp only [intersections,List.mem_append]
    by_cases hit : ∃ i, q i = p
    · obtain ⟨j,e⟩ := hit
      let J := {i : A // q i ≠ p}
      have m (i : J) : q i.val ∈ l := (List.mem_cons.mp (h i.val)).resolve_left i.property
      refine Or.inr (List.mem_map.mpr ⟨_,ih (fun i : J => q i.val) m,?_⟩)
      funext y; apply propext
      constructor
      · intro a i
        by_cases t : q i = p
        · rw [t]; exact a.1
        · exact a.2 ⟨i,t⟩
      · exact fun b => ⟨e ▸ b j,fun i => b i.val⟩
    · exact Or.inl (ih q (fun i => (List.mem_cons.mp (h i)).resolve_left
        (fun e => hit ⟨i,e⟩)))

/-- Both choices are independent. No bound on C or E is needed. -/
theorem FiniteRows.quantify {R : A × C → B × E → Prop} (r : FiniteRows R) :
    FiniteRows (fun a b => ∀ c e, R (a,c) (b,e)) := by
  obtain ⟨l,h⟩ := r
  refine ⟨intersections (l.map (fun p b => ∀ e, p (b,e))),fun a => ?_⟩
  exact member (fun c b => ∀ e, R (a,c) (b,e))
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
