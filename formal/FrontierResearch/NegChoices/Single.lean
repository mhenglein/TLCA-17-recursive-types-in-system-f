import FrontierResearch.Arrays.Alphabet

/-! A single active auxiliary coordinate per copy has degree zero.
A single varying sequence of letters can witness all the failures. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Tags (bot ap apBot)

def isolated (i : Letters) (x : Row) :=
  (∀ m, x (m,none) = bot) ∧ ∀ m j, j ≠ i m → x (m,some j) = bot

theorem isolated.apply {i x} (h : isolated i x) (y) : isolated i (act x y) :=
  ⟨fun m => by rw [act,h.1,apBot],fun m j v => by rw [act,h.2 _ _ v,apBot]⟩

theorem isolated.fullAt {i x} (h : isolated i x) (n) : full.holds n x := by
  refine ⟨always ?_,⟨fun m => [i m],1,fun _ => by simp⟩,always ?_⟩
  · intro m
    rw [h.1]
    exact ⟨fun v => v,fun _ v => False.elim v⟩
  intro m j v
  unfold off
  rw [h.2 _ _ (by simpa using v)]
  exact fun _ a => a

theorem chooseLetter {k W} (h : Alphabet W k) (m) : ∃ i, i ∈ k m :=
  ⟨_,List.getElem_mem (n := 0) (by rw [h.length]; unfold size; omega)⟩

/-- One sequence can select an arbitrary local failure in every copy. -/
theorem allSoon {k W} (a : Alphabet W k) {p : Nat → Ty → Prop}
    (v : ∀ t, over k t → Soon (fun m => p m (t m))) :
    Soon (fun m => ∀ i ∈ k m, p m i) := by
  have pick (m) : ∃ i ∈ k m, p m i → ∀ j ∈ k m, p m j := by
    by_cases u : ∀ j ∈ k m, p m j
    · obtain ⟨i,h⟩ := chooseLetter a m
      exact ⟨i,h,fun _ => u⟩
    have y : ∃ j ∈ k m, ¬ p m j := by
      obtain ⟨j,h⟩ := Classical.not_forall.mp u
      exact ⟨j,Classical.byContradiction (fun e => h (fun c => False.elim (e c))),
        fun v => h (fun _ => v)⟩
    obtain ⟨j,h,b⟩ := y
    exact ⟨j,h,fun z => False.elim (b z)⟩
  exact (v (fun m => Classical.choose (pick m)) (fun m => (Classical.choose_spec (pick m)).1)).imp
    (fun m => (Classical.choose_spec (pick m)).2)

theorem finiteList {X : D} {p : Ty → D → Prop} (v : ∀ i, FiniteAt X (p i))
    (l : List Ty) : FiniteAt X (fun y => ∀ i ∈ l, p i y) := by
  induction l with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact both (v i) ih

end F17.NegChoices
