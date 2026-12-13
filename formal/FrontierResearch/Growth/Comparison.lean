import FrontierResearch.Growth.Order

/-! A simple input passes a growing test iff it passes in full and
one fixed test on it is within the current bound. -/
namespace F17.Growth

theorem changeTime {p n m x} (u : accepts full p n x) : accepts full p m x := by
  induction p generalizing x m n with
  | atom => exact u
  | fn s t a b =>
    intro r _ y v h
    exact b (u n (Nat.le_refl _) y v (a h))

theorem compareAt (p : Form) {b n x} (c : good x) :
    accepts (band b) p n x ↔ accepts full p n x ∧ limited (n+b) (extract p x) := by
  induction p generalizing n x with
  | atom =>
    exact ⟨fun h => ⟨includes h,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  | fn s t a d =>
    constructor
    · intro h
      refine ⟨?_,((tests (bandStable b) _).2 h).2⟩
      intro r _ y v g
      obtain ⟨m,e⟩ := ((tests fullStable _).2 g).2
      let k := n + m
      have u : accepts (band b) s k y :=
        (a v).mpr ⟨changeTime g,limitUp (by unfold k; omega) e⟩
      have w := h k (Nat.le_add_right _ _) y v u
      exact changeTime ((d (goodAct c y)).mp w).1
    · rintro ⟨h,l⟩ r e y v g
      have z := (a v).mp g
      exact (d (goodAct c y)).mpr ⟨h _ e y v z.1,fromArg v z.2
        (limitUp (Nat.add_le_add_right e b) l)⟩

theorem eventually {p n x} (c : good x) (u : accepts full p n x) :
    ∃ d, ∀ b, d ≤ b → accepts (band b) p n x := by
  obtain ⟨m,e⟩ := ((tests fullStable p).2 u).2
  exact ⟨m,fun b w => (compareAt p c).mpr ⟨u,limitUp (by omega) e⟩⟩

end F17.Growth
