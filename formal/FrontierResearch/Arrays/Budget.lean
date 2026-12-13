import FrontierResearch.Arrays.Uniform

/-! Stages use a uniformly bounded list in each copy. Offsets may
grow polynomially with the size of the finite alphabet. -/
namespace F17.Arrays

abbrev Lists := Nat → List Ty
def size (m : Nat) := m+4
def Rate (d : Nat) (s : Lists) := ∃ c, ∀ m, (s m).length ≤ c * size m ^ d
def plus (s t : Lists) : Lists := fun m => s m ++ t m

theorem Rate.up {s d e} (h : Rate d s) (a : d ≤ e) : Rate e s := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun m => Nat.le_trans (h m) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0 < size m by unfold size; omega) a))⟩

theorem Rate.add {s t d} (h : Rate d s) (k : Rate d t) : Rate d (plus s t) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨c+b,fun m => ?_⟩
  rw [plus,List.length_append,Nat.add_mul]
  exact Nat.add_le_add (h m) (k m)

theorem Rate.empty (d) : Rate d (fun _ => []) := ⟨0,fun _ => Nat.zero_le _⟩

structure Stage where
  sets : Lists
  cost : Rate 0 sets

def start : Stage := ⟨_,Rate.empty 0⟩
def join (n m : Stage) : Stage := ⟨_,n.cost.add m.cost⟩
instance : LE Stage where le n m := ∀ j, n.sets j ⊆ m.sets j

theorem stay (n : Stage) : n ≤ n := fun _ _ h => h
theorem move {n m r : Stage} (a : n ≤ m) (b : m ≤ r) : n ≤ r :=
  fun j _ h => b j (a j h)
theorem beginAt (n : Stage) : start ≤ n := fun _ _ h => by simp [start] at h
theorem advance (n m) : n ≤ join n m := fun _ _ h => List.mem_append_left _ h

theorem Rate.spare {d s} {k : Lists} (p : Rate d s) (v : ∀ m, (k m : List Ty).Nodup)
    (e : ∀ m, (k m).length = size m) :
    Soon (fun m => ∃ i ∈ Finite.words (k m) (d+1), i ∉ s m) := by
  obtain ⟨c,h⟩ := p
  refine ⟨c,fun m u => Classical.byContradiction fun a => ?_⟩
  have r : Finite.words (k m) (d+1) ⊆ s m :=
    fun {_} g => Classical.byContradiction (fun o => a ⟨_,g,o⟩)
  have z := Nat.le_trans ((Finite.nodup (v m) _).length_le_of_subset r) (h m)
  rw [Finite.size,e,Nat.pow_succ,Nat.mul_comm] at z
  have b : c < size m := by unfold size; omega
  exact Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) b))) z

end F17.Arrays
