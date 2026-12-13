import FrontierResearch.OffSpine.SparseExclusion

/-! Given k≥2 inputs, cap auxiliary support at k−1. If each position
can be omitted at k distinct slots, a greedy injection defeats the cap.
All choices can vary with the copy. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays Transfer
open Tags (ap bot cb cp)
open Rows (Below same apBelow)
open Fibre (hi)
open Ty (var)
open Sparse (empty hot)

abbrev count (d : Nat) := d+2

def op : Nat → Ty → Ty
  | 0, t => t
  | k+1, t => .arr t (op k t)

def call {α : Type} (a : α → α → α) : Nat → α → (Nat → α) → α
  | 0, f, _ => f
  | k+1, f, x => call a k (a f (x k)) x

theorem atSlot (k f x j) : call act k f x j = call ap k (f j) (fun a => x a j) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih _

theorem passAll {W σ q r f k} (p : holds W (op k (var 0)) (extendAt 0 q σ) r f)
    (x : Nat → Row) (h : ∀ a < k, good (x a) ∧ q.holds r (x a)) :
    q.holds r (call act k f x) := by
  induction k generalizing f with
  | zero => exact p
  | succ k ih =>
    have b := h k (by omega)
    exact ih (p r (stay _) _ b.1 b.2) (fun a v => h a (by omega))

def Small (k : Nat) (p : Ty → Prop) :=
  ∃ s : List Ty, s.length < k ∧ ∀ i, p i → i ∈ s
def limited (d : Nat) (x : Row) :=
  Soon fun m => Small (count d) (fun i => x (m,some i) ≠ bot)
def cap (d : Nat) : Can where
  holds _ x := linked x ∧ limited d x
  base _ := ⟨always fun _ => ⟨fun v => v,fun _ v => False.elim v⟩,
    always fun _ => ⟨[],by simp [count],fun _ h => False.elim (h rfl)⟩⟩
  later _ h := h

def probe (j a : Nat) : D := if a = j then bot else hi
def omitted (k : Nat) (f : Row) (m j : Nat) (i : Ty) :=
  call ap k (f (m,some i)) (probe j) ≠ bot

def slots (k : Nat) (s : Nat → Ty) := (List.range k).map s
theorem slot (k s) {j} (h : j < k) : s j ∈ slots k s :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩

theorem greedy {k} {p : Nat → Ty → Prop} (h : ∀ j < k, ¬Small k (p j)) :
    ∃ s, (slots k s).Nodup ∧ ∀ j < k, p j (s j) := by
  suffices b : ∀ l ≤ k, ∃ s, (slots l s).Nodup ∧ ∀ j < l, p j (s j) from b _ (Nat.le_refl _)
  intro l
  induction l with
  | zero => exact fun _ => ⟨fun _ => N,by simp [slots],by simp⟩
  | succ l ih =>
    intro t
    obtain ⟨s,g,w⟩ := ih (by omega)
    have u : ∃ i, p l i ∧ i ∉ slots l s := by
      apply Classical.byContradiction
      intro b
      apply h l (by omega)
      exact ⟨slots l s,by simp [slots]; omega,
        fun i a => Classical.byContradiction fun v => b ⟨i,a,v⟩⟩
    obtain ⟨i,a,v⟩ := u
    have eq : slots (l+1) (put s l i) = slots l s ++ [i] := by
      have old : slots l (put s l i) = slots l s :=
        List.map_congr_left fun j e => before i _ (List.mem_range.mp e)
      unfold slots at *
      rw [List.range_succ,List.map_append,old]
      simp [put]
    refine ⟨put s l i,?_,?_⟩
    · rw [eq,List.nodup_append]
      exact ⟨g,by simp,fun x y z u b => v (by simp only [List.mem_singleton] at u; rwa [← u,← b])⟩
    intro j z
    by_cases r : j = l
    · subst j; simpa [put] using a
    rw [before (r := s) (k := l) i j (by omega)]
    exact w j (by omega)

/-- Each input omits exactly its selected slot. -/
def panel (k : Nat) (s : Nat → Nat → Ty) (a : Nat) : Row
  | (_,none) => bot
  | (m,some i) => if i ∈ (slots k (s m)).erase (s m a) then hi else bot

theorem panelGood (k s a) : good (panel k s a) := by
  rintro ⟨m,_|i⟩
  · exact cb
  simp only [panel]; split
  · exact cp _
  exact cb

theorem panelPass (d s r) {a} (e : a < count d) :
    (cap d).holds r (panel (count d) s a) := by
  refine ⟨always fun _ => ⟨fun v => v,fun _ v => False.elim v⟩,always ?_⟩
  intro m
  refine ⟨(slots (count d) (s m)).erase (s m a),?_,?_⟩
  · rw [List.length_erase_of_mem (slot _ _ e)]
    simp [slots,count]
  exact fun i v => Classical.byContradiction fun g => v (by simp [panel,g])


theorem slotsInj {k s} (h : (slots k s).Nodup) {i j} (a : i < k) (b : j < k)
    (v : s i = s j) : i = j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have e : slots (k+1) s = slots k s ++ [s k] := by simp [slots,List.range_succ]
    rw [e,List.nodup_append] at h
    by_cases r : i = k
    · subst i
      by_cases u : j = k
      · exact u.symm
      exact False.elim (h.2.2 _ (slot k s (j := j) (by omega)) _ (by simp) v.symm)
    by_cases u : j = k
    · subst j
      exact False.elim (h.2.2 _ (slot k s (j := i) (by omega)) _ (by simp) v)
    exact ih h.1 (by omega) (by omega)

theorem panelAt {s : Nat → Nat → Ty} {k m} (h : (slots k (s m)).Nodup)
    {j a} (p : j < k) (w : a < k) :
    panel k s a (m,some (s m j)) = probe j a := by
  by_cases v : a = j
  · subst a
    simp [panel,probe,h.not_mem_erase]
  have ne : s m j ≠ s m a := fun e => v (slotsInj h w p e.symm)
  simp [panel,probe,v,(List.mem_erase_of_ne ne).mpr (slot k (s m) p)]

theorem callMono {x y : Nat → D} {k f g} (e : Below f g)
    (h : ∀ i < k, Below (x i) (y i)) : Below (call ap k f x) (call ap k g y) := by
  induction k generalizing f g with
  | zero => exact e
  | succ k ih => exact ih (apBelow e (h k (by omega))) (fun j p => h j (by omega))

abbrev Pass (d W σ n f) :=
  holds W (op (count d) (var 0)) (extendAt 0 (cap d) σ) n f

theorem someSide {d W σ n f} (h : Pass d W σ n f) :
    Soon fun m => ∃ j < count d, Small (count d) (omitted (count d) f m j) := by
  classical
  let k := count d
  let bad := fun m => ∀ j < k, ¬Small k (omitted k f m j)
  have pick (m) : ∃ s, bad m → (slots k s).Nodup ∧ ∀ j < k, omitted k f m j (s j) := by
    by_cases b : bad m
    · obtain ⟨s,w⟩ := greedy b; exact ⟨s,fun _ => w⟩
    exact ⟨fun _ => N,fun w => False.elim (b w)⟩
  let s := fun m => Classical.choose (pick m)
  have a := passAll h (panel k s) (fun j e => ⟨panelGood _ _ _,panelPass d s n e⟩)
  apply a.2.imp
  intro m v
  apply Classical.byContradiction
  intro z
  obtain ⟨l,r,y⟩ := v
  have b : bad m := fun j e u => z ⟨j,e,u⟩
  have w : (slots k (s m)).Nodup ∧ ∀ j < k, omitted k f m j (s m j) :=
    Classical.choose_spec (pick m) b
  have sub : slots k (s m) ⊆ l := by
    intro i o
    obtain ⟨j,p,rfl⟩ := List.mem_map.mp o
    have e := List.mem_range.mp p
    apply y
    rw [atSlot]
    intro eq
    apply w.2 j e
    apply empty
    have t : Below (call ap k (f (m,some (s m j))) (probe j))
        (call ap k (f (m,some (s m j))) (fun a => panel k s a (m,some (s m j)))) :=
      callMono (same _) (fun a u => by rw [panelAt w.1 e u]; exact same _)
    rw [eq] at t
    exact t
  have u := w.1.length_le_of_subset sub
  rw [slots,List.length_map,List.length_range] at u
  exact Nat.not_le_of_lt r u

theorem strictSide {d W σ n f} (h : Pass d W σ n f) :
    ∃ j : Nat → Nat, ∃ b : Stage, (∀ m, j m < count d) ∧
      Soon fun m => ∀ i ∉ b.sets m, ∀ x : Nat → D, x (j m) = bot →
        call ap (count d) (f (m,some i)) x = bot := by
  classical
  obtain ⟨r,g⟩ := someSide h
  have pick (m) : ∃ j < count d, ∃ l : List Ty, l.length < count d ∧
      (r ≤ m → ∀ i, omitted (count d) f m j i → i ∈ l) := by
    by_cases e : r ≤ m
    · obtain ⟨j,v,l,u,w⟩ := g m e
      exact ⟨j,v,l,u,fun _ => w⟩
    exact ⟨0,by simp [count],[],by simp [count],fun z => False.elim (e z)⟩
  let j := fun m => Classical.choose (pick m)
  let b := fun m => Classical.choose (Classical.choose_spec (pick m)).2
  have t := fun m => Classical.choose_spec (Classical.choose_spec (pick m)).2
  refine ⟨j,⟨b,count d,fun m => by simpa using Nat.le_of_lt (t m).1⟩,
    fun m => (Classical.choose_spec (pick m)).1,r,?_⟩
  intro m u i v x e
  have w : call ap (count d) (f (m,some i)) (probe (j m)) = bot :=
    Classical.byContradiction fun y => v ((t m).2 u i y)
  apply empty
  have z : Below (call ap (count d) (f (m,some i)) x)
      (call ap (count d) (f (m,some i)) (probe (j m))) := by
    apply callMono (same _)
    intro a _
    unfold probe
    split
    · subst a; rw [e]; exact same _
    exact fun t _ => Square.greatest t
  rw [w] at z
  exact z

end F17.OffSpine.Arity
