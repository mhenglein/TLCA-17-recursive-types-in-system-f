import FrontierResearch.Joins.Pattern

/-! Two private types for both programs. Every compound used at an
instantiation in either program misses both tags. -/
namespace F17.Joins
open Pure.Model Diagonal
open Probes (limit width supply bound properties)

def names (u c r) := supply (bound (carrier u) (.app c r)) 1

theorem two (u c r t) : ∃ i ∈ names u c r, t ≠ i := by
  let m := bound (carrier u) (.app c r)
  have z := Probes.distinct m 1
  have h : Probes.spare m 0 ≠ Probes.spare m 1 := by
    simpa [supply,List.range_succ] using z
  change ∃ i ∈ supply m 1, t ≠ i
  simp only [supply,List.range_succ,List.range_zero,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,or_false]
  by_cases e : t = Probes.spare m 0
  · exact ⟨_,.inr rfl,e ▸ h⟩
  · exact ⟨_,.inl rfl,e⟩

theorem proper {u c r i} (v : i ∈ names u c r) :
    Ty.ok 0 i ∧ rigid i ∧ (limit c < width i ∧ limit r < width i) ∧
    i ≠ carrier u ∧ i ≠ other (carrier u) := by
  have h := properties v
  simpa only [limit,Nat.max_lt] using h

def avoids (is : List Ty) (m : Tm) := ∀ i ∈ is, rigid i ∧ limit m < width i

theorem avoidBoth (u c r) : avoids (names u c r) c ∧ avoids (names u c r) r :=
  ⟨fun _ v => ⟨(proper v).2.1,(proper v).2.2.1.1⟩,
   fun _ v => ⟨(proper v).2.1,(proper v).2.2.1.2⟩⟩

theorem miss {is m} (v : avoids is m) {τ a} (h : legal τ) (z : ¬ ∃ k, a = Ty.var k)
    (b : width a ≤ limit m) : fill τ a 0 ∉ is := by
  intro e
  obtain ⟨r,k⟩ := v _ e
  exact Nat.not_lt_of_ge b (by rw [r a ⟨z,τ,h,rfl⟩]; exact k)

theorem sites {s : Sites} {m} (k Γ) (h : ¬ contains s k Γ m) :
    ¬ contains (fun a b => limit m < width a ∨ s a b) k Γ m := by
  suffices ∀ p, limit m ≤ p → ¬ contains (fun a b => p < width a ∨ s a b) k Γ m
      from this _ (Nat.le_refl _)
  induction m generalizing k Γ with
  | var i => exact fun _ _ e => e
  | lam _ _ u | gen _ u => exact u _ _ h
  | app a b u v =>
    rw [limit]
    intro p e
    exact fun t => t.elim (u _ _ (fun y => h (.inl y)) p (Nat.le_trans (Nat.le_max_left _ _) e))
      (v _ _ (fun y => h (.inr y)) p (Nat.le_trans (Nat.le_max_right _ _) e))
  | inst f a u =>
    rw [limit]
    intro p e
    rintro (t|⟨b,y,z⟩)
    · exact u _ _ (fun v => h (.inl v)) p (Nat.le_trans (Nat.le_max_left _ _) e) t
    exact z.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_right _ _) e))
      (fun v => h (.inr ⟨b,y,v⟩))

theorem bounded (k Γ m) : ¬ contains (fun a _ => limit m < width a ∨ False) k Γ m := by
  apply sites (s := fun _ _ => False)
  induction m generalizing k Γ <;> simp_all [contains]

end F17.Joins
