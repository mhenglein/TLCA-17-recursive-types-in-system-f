import FrontierResearch.Arrays.Measure

/-! One polynomial budget for the results of all words, with a
coefficient independent of the copy and its alphabet size. -/
namespace F17.Arrays
open Pure.Model
open Finite (words)

def silent (k : Lists) (p : Path) (f : Row) (m : Nat) (s i : Ty) :=
  ∀ u, ¬ run k p (m,some i) s (f (m,some i)) u

def amount (k : Lists) (p : Path) (f : Row) (m : Nat) (s : Ty) (c : Nat) :=
  ∃ z : List Ty, z.length ≤ c ∧ ∀ i ∉ z, silent k p f m s i

theorem many {W k p n f} (a : Alphabet W k) (h : passes W full p n f) :
    ∃ c, Soon (fun m => ∀ s ∈ words (k m) (depth p), amount k p f m s c) := by
  let A := fun m => {s // s ∈ words (k m) (depth p)}
  have inhabit (m) : Nonempty (A m) := by
    have u : 0 < (words (k m) (depth p)).length := by
      rw [Finite.size,a.length]; exact Nat.pow_pos (by unfold size; omega)
    exact ⟨⟨_,List.getElem_mem (n := 0) u⟩⟩
  have g (s : ∀ m, A m) : ∃ c, Soon (fun m => amount k p f m (s m).val c) := by
    obtain ⟨b,r⟩ := (measured (s := fun m => (s m).val) a h (fun m => (s m).property)).2
    obtain ⟨c,e⟩ := b.cost
    exact ⟨c,r.imp fun m z => ⟨b.sets m,by simpa using e m,z⟩⟩
  have mono (m) (s : A m) (i j) (e : i ≤ j) : amount k p f m s.val i → amount k p f m s.val j :=
    fun ⟨l,b,v⟩ => ⟨l,Nat.le_trans b e,v⟩
  obtain ⟨c,v⟩ := uniform (p := fun m (s : A m) => amount k p f m s.val) mono
    (fun m => Classical.choice (inhabit m)) g
  exact ⟨c,v.imp (fun _ r s e => r ⟨s,e⟩)⟩

def fits (k : Lists) (b : Lists) (p : Path) (f : Row) :=
  Soon (fun m => ∀ i ∉ b m, ∀ s ∈ words (k m) (depth p), silent k p f m s i)

theorem budget {W k p n f} (a : Alphabet W k) (h : passes W full p n f) :
    ∃ b, Rate (depth p) b ∧ fits k b p f := by
  obtain ⟨c,r,u⟩ := many a h
  have atM (m) : ∃ z : List Ty, z.length ≤ c * size m ^ depth p ∧
      (r ≤ m → ∀ i ∉ z, ∀ s ∈ words (k m) (depth p), silent k p f m s i) := by
    by_cases e : r ≤ m
    · obtain ⟨z,g,v⟩ := Rows.collect (P := silent k p f m) (n := c) (u m e)
      rw [Finite.size,a.length,Nat.mul_comm] at g
      exact ⟨z,g,fun _ => v⟩
    exact ⟨[],Nat.zero_le _,fun r => False.elim (e r)⟩
  exact ⟨fun m => Classical.choose (atM m),
    ⟨c,fun m => (Classical.choose_spec (atM m)).1⟩,
    ⟨r,fun m => (Classical.choose_spec (atM m)).2⟩⟩

end F17.Arrays
