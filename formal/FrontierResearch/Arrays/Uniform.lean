import FrontierResearch.Growth.Control

/-! A bound for every sequence of choices gives one bound for
all the choices in every sufficiently large copy. -/
namespace F17.Arrays

def Soon (p : Nat → Prop) := ∃ n, ∀ m, n ≤ m → p m

theorem always {p} (h : ∀ i, p i) : Soon p := ⟨0,fun m _ => h m⟩
theorem Soon.imp {p q} (u : Soon p) (v : ∀ m, p m → q m) : Soon q :=
  u.elim fun n h => ⟨n,fun m e => v _ (h m e)⟩
theorem Soon.and {p q} (u : Soon p) (v : Soon q) : Soon (fun m => p m ∧ q m) := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,g⟩ := v
  exact ⟨max a b,fun m e => ⟨h _ (Nat.le_trans (Nat.le_max_left _ _) e),
    g _ (Nat.le_trans (Nat.le_max_right _ _) e)⟩⟩

theorem worst {α : Type} {p : α → Nat → Prop}
    (h : ∀ x a b, a ≤ b → p x a → p x b) (d : α) (m : Nat) :
    ∃ x, ∀ i, i ≤ m → p x i → ∀ y, p y i := by
  induction m with
  | zero =>
    by_cases e : ∀ x, p x 0
    · exact ⟨d,fun i l _ => by rw [Nat.eq_zero_of_le_zero l]; exact e⟩
    obtain ⟨x,v⟩ := Classical.not_forall.mp e
    exact ⟨x,fun _ l f => False.elim (v (h _ _ _ l f))⟩
  | succ m ih =>
    by_cases e : ∀ x, p x (m+1)
    · obtain ⟨x,v⟩ := ih
      refine ⟨x,fun i l f => ?_⟩
      by_cases z : i = m+1
      · rw [z]; exact e
      exact v i (by omega) f
    obtain ⟨x,v⟩ := Classical.not_forall.mp e
    exact ⟨x,fun _ l f => False.elim (v (h _ _ _ l f))⟩

theorem uniform {A : Nat → Type} {p : ∀ m, A m → Nat → Prop}
    (h : ∀ m x a b, a ≤ b → p m x a → p m x b) (d : ∀ m, A m)
    (v : ∀ f : (∀ m, A m), ∃ c, Soon (fun m => p m (f m) c)) :
    ∃ c, Soon (fun m => ∀ x, p m x c) := by
  have w := fun m => worst (h m) (d m) m
  let f := fun m => Classical.choose (w m)
  obtain ⟨c,e⟩ := v f
  exact ⟨c,(e.and (show Soon (fun m => c ≤ m) from ⟨c,fun _ a => a⟩)).imp
    (fun m g => Classical.choose_spec (w m) c g.2 g.1)⟩

/-! Constant sequences alone miss a moving failure. -/
theorem moving :
    (∀ i : Nat, Soon (fun m => i ≠ m)) ∧ ¬ Soon (fun m => ∀ i : Nat, i ≠ m) :=
  ⟨fun i => ⟨i+1,fun m h => by omega⟩,fun ⟨n,h⟩ => h n (Nat.le_refl _) _ rfl⟩

end F17.Arrays
