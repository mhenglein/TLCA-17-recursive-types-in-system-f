import FrontierResearch.Arrays.Admission

/-! All arguments, at the single stage reached by the final X
argument. Pick a common offset after this list is fixed. -/
namespace F17.Arrays

def All (W : Policy) (q : Can) (n : Stage) : List Path → List Row → Prop
  | [], [] => True
  | p :: l, f :: fs => good f ∧ passes W q p n f ∧ All W q n l fs
  | _, _ => False

def give (z : Row) : List Row → Row
  | [] => z
  | f :: fs => give (act z f) fs

theorem manyTest (W l σ n z) :
    holds W (inputs l) σ n z ↔ ∀ m, n ≤ m → ∀ fs, All W (σ 0) m l fs →
    ∀ x, good x → (σ 1).holds m x → (σ 0).holds m (act (give z fs) x) := by
  induction l generalizing n z with
  | nil =>
    refine ⟨?_,fun h m e => h m e [] trivial⟩
    intro h m e fs p; cases fs with
    | nil => exact h m e
    | cons => contradiction
  | cons p l ih =>
    constructor
    · intro h m e fs u; cases fs with
      | nil => contradiction
      | cons f fs =>
        obtain ⟨c,g,v⟩ := u
        exact (ih _ _).mp (h m e _ c ((interpret _ _ _ _ _ _).mpr g)) m (stay _) fs v
    intro h m e f c u
    rw [interpret] at u
    apply (ih _ _).mpr
    intro r a fs v
    exact h r (move e a) (f::fs) ⟨c,laterPath a u,v⟩

theorem fewer {W U k} (a : Alphabet W k) (d : Alphabet U k) {n b l fs}
    (h : All W b n l fs) : All U b n l fs := by
  induction l generalizing fs with
  | nil => cases fs <;> exact h
  | cons p l ih => cases fs with
    | nil => contradiction
    | cons f fs => exact ⟨h.1,restrict a d h.2.1,ih h.2.2⟩

theorem common {k W U n l fs} (a : Alphabet W k) (d : Alphabet U k)
    (h : All W full n l fs) :
    ∃ b : Lists, Rate (most l) b ∧ ∀ t : Lists, (∀ m, b m ⊆ t m) → All U (band t) n l fs := by
  induction l generalizing fs with
  | nil => cases fs with
    | nil => exact ⟨_,Rate.empty _,fun _ _ => trivial⟩
    | cons => contradiction
  | cons p l ih => cases fs with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨c,u,v⟩ := h
      obtain ⟨b,g,z⟩ := budget a u
      obtain ⟨r,w,y⟩ := ih v
      have cost : Rate (max (depth p) (most l)) (plus b r) :=
        (g.up (Nat.le_max_left _ _)).add (w.up (Nat.le_max_right _ _))
      refine ⟨_,cost,fun t e => ⟨c,admitInputs a d u (z.grow ?_),y t ?_⟩⟩
      · exact fun m _ j => List.mem_append_left _ (e m (List.mem_append_left _ j))
      · exact fun m _ j => e m (List.mem_append_right _ j)

end F17.Arrays
