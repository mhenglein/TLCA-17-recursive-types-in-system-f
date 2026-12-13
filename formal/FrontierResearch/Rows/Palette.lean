import FrontierResearch.Rows.Path

/-! Deleting row i is equivalent, on the original relation, to the
absence of a signal in auxiliary slot i. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code key)
open Tags (bot ap cp cb)
open Fibre (hi)

def paint (i : Ty) : Row
  | none => code i
  | some t => if t = i then hi else bot

def palette : Can := ⟨fun x => x = diag bot ∨ ∃ k, x = paint k, .inl rfl⟩

def omitOne (i : Ty) : Can :=
  ⟨fun x => palette.holds x ∧ x (some i) = bot, palette.base,rfl⟩

theorem absentKey {i x} (p : (omitOne i).holds x) : ¬ x none (key i) := by
  apply Joins.absentKey (i := i)
  obtain ⟨h,b⟩ := p
  rcases h with rfl|⟨k,rfl⟩
  · exact .inl rfl
  refine .inr ⟨k,?_,rfl⟩
  intro e; subst k
  have m : paint i (some i) .ground := by simp only [paint]; exact Ent.refl
  rw [b] at m
  exact m

theorem low {x} (p : palette.holds x) : ¬ x none .ground := by
  apply Joins.low
  rcases p with rfl|⟨k,rfl⟩
  · exact .inl rfl
  exact .inr ⟨k,rfl⟩

def reduced (l : List Ty) (q : Can) := q = top ∨ ∃ a ∈ l, q = omitOne a
def options (l : List Ty) (q : Can) := q = palette ∨ reduced l q
def small (W : Policy) (i : Ty) (l : List Ty) : Policy := fun t q =>
  W t q ∧ (t = i → reduced l q)

def Below (x y : D) := ∀ a, x a → y a

theorem apBelow {f g x y} (u : Below f g) (v : Below x y) : Below (ap f x) (ap g y) :=
  fun _ ⟨us,h,b⟩ => ⟨us,u _ h,fun _ a => v _ (b _ a)⟩

theorem same (x) : Below x x := fun _ h => h

theorem collect {l : List Ty} {P : Ty → Ty → Prop} {n : Nat}
    (h : ∀ t ∈ l, ∃ z : List Ty, z.length ≤ n ∧ ∀ i ∉ z, P t i) :
    ∃ z : List Ty, z.length ≤ l.length * n ∧ ∀ i ∉ z, ∀ t ∈ l, P t i := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons t l ih =>
    obtain ⟨u,b,g⟩ := h t (by simp)
    obtain ⟨v,c,r⟩ := ih (fun a m => h a (by simp [m]))
    refine ⟨u ++ v,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    intro i e a m
    simp only [List.mem_append,not_or] at e
    rcases List.mem_cons.mp m with rfl|w
    · exact g i e.1
    exact r i e.2 a w

end F17.Rows
