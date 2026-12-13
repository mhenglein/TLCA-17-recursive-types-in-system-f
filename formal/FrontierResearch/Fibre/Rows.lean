import FrontierResearch.Returning.Spine

/-! Count distinct rows of a binary relation. The relation need not be
reflexive or symmetric. This is a bound on observations, not on model values. -/
namespace F17.Fibre
open Pure.Model Square
open Tags (codes bot cb ap apBot point cp)

abbrev Pred := D → Prop
abbrev Rel := D → Pred

def Few (R : Rel) := ∃ l : List Pred, ∀ x, R x ∈ l

/-- All intersections of subfamilies, including the empty intersection. -/
def meets {B : Type} : List (B → Prop) → List (B → Prop)
  | [] => [fun _ => True]
  | p :: l => meets l ++ (meets l).map (fun q y => p y ∧ q y)

theorem inter {I B : Type} {l : List (B → Prop)} (p : I → B → Prop) (h : ∀ i, p i ∈ l) :
    (fun y => ∀ i, p i y) ∈ meets l := by
  induction l generalizing I with
  | nil =>
    have empty (i : I) : False := List.not_mem_nil (h i)
    exact List.mem_singleton.mpr (funext fun _ => propext
      ⟨fun _ => trivial,fun _ i => False.elim (empty i)⟩)
  | cons a l ih =>
    simp only [meets,List.mem_append]
    by_cases hit : ∃ i, p i = a
    · obtain ⟨j, e⟩ := hit
      let J := {i : I // p i ≠ a}
      have m (i : J) : p i.val ∈ l :=
        (List.mem_cons.mp (h i.val)).resolve_left i.property
      refine Or.inr (List.mem_map.mpr ⟨_,ih (I := J) (fun i => p i.val) m,?_⟩)
      funext y
      apply propext
      constructor
      · intro b i
        by_cases t : p i = a
        · rw [t]; exact b.1
        · exact b.2 ⟨i,t⟩
      · exact fun b => ⟨e ▸ b j,fun i => b i.val⟩
    · exact Or.inl (ih p (fun i => (List.mem_cons.mp (h i)).resolve_left
        (fun e => hit ⟨i,e⟩)))

def arrow (A B : Rel) : Rel :=
  fun f g => ∀ x y, Closed x → Closed y → A x y → B (ap f x) (ap g y)

def clause (p q : Pred) : Pred := fun g => ∀ y, Closed y → p y → q (ap g y)

theorem fewArrow {A B} (a : Few A) (b : Few B) : Few (arrow A B) := by
  obtain ⟨as, ha⟩ := a
  obtain ⟨bs, hb⟩ := b
  let ls := as.flatMap (fun p => bs.map (clause p))
  refine ⟨meets ls, fun f => ?_⟩
  let check (x : {x : D // Closed x}) := clause (A x.val) (B (ap f x.val))
  have eq : arrow A B f = (fun g => ∀ x, check x g) := by
    funext g
    exact propext ⟨fun h x y => h x.val y x.property,fun h x y u => h ⟨x,u⟩ y⟩
  rw [eq]
  exact inter check (fun x => List.mem_flatMap.mpr
    ⟨_,ha x.val,List.mem_map.mpr ⟨_,hb _,rfl⟩⟩)

def polyRel (R : Rel) : Rel :=
  fun f g => ∀ i, three i → ∀ x y, Closed x → Closed y → R (obs f i x) (obs g i y)

def query (i : Nat) (p : Pred) : Pred := fun g => ∀ y, Closed y → p (obs g i y)

theorem fewPoly {R} (r : Few R) : Few (polyRel R) := by
  obtain ⟨rs, h⟩ := r
  let ls := (List.range 4).flatMap (fun i => rs.map (query i))
  refine ⟨meets ls, fun f => ?_⟩
  let J := {i // three i} × {x : D // Closed x}
  let check (j : J) := query j.1.val (R (obs f j.1.val j.2.val))
  have eq : polyRel R f = (fun g => ∀ j, check j g) := by
    funext g
    exact propext ⟨fun h j y => h j.1.val j.1.property j.2.val y j.2.property,
      fun h i u x y v => h (⟨i,u⟩,⟨x,v⟩) y⟩
  rw [eq]
  exact inter check (fun j => List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le j.1.property),List.mem_map.mpr ⟨_,h _,rfl⟩⟩)

theorem repeatRow {R} (h : Few R) (x : Nat → D) :
    ∃ i j, i < j ∧ R (x i) = R (x j) := by
  obtain ⟨l,m⟩ := h
  suffices ∀ k, (∀ i, k ≤ i → R (x i) ∈ l) → ∃ i j, i < j ∧ R (x i) = R (x j) from
    this 0 (fun i _ => m (x i))
  clear m
  induction l with
  | nil => intro k hk; have := hk k (Nat.le_refl _); contradiction
  | cons a l ih =>
    intro k hk
    by_cases r : ∃ i, k ≤ i ∧ R (x i) = a
    · obtain ⟨i,u,e⟩ := r
      by_cases s : ∃ j, i < j ∧ R (x j) = a
      · obtain ⟨j,v,d⟩ := s; exact ⟨i,j,v,e.trans d.symm⟩
      · exact ih (i+1) (fun j v => (List.mem_cons.mp (hk j (by omega))).resolve_left
          (fun d => s ⟨j,v,d⟩))
    · exact ih k (fun i u => (List.mem_cons.mp (hk i u)).resolve_left
        (fun e => r ⟨i,u,e⟩))

end F17.Fibre
