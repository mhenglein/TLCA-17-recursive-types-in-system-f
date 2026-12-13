import FrontierResearch.Finite.Probe

/-! The two private tags only need to differ from N and O. No
program can supply either one except via a type variable. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (initial bot cb)
open Probes (top)
open Joins (options small)

def secondTag := Ty.all (.arr (.var 0) (.arr (.var 0) (.var 0)))
def reserved := [I, secondTag]
def keys (d) := N d :: other (N d) :: reserved
def tests (d) := words (keys d) (d+1)

theorem either (t) : ∃ i ∈ reserved, t ≠ i := by
  by_cases h : t = I
  · exact ⟨secondTag,by simp [reserved],by rw [h]; decide⟩
  exact ⟨I,by simp [reserved],h⟩

theorem fresh (d) {i} (v : i ∈ reserved) :
    i.ok 0 ∧ i ≠ N d ∧ i ≠ other (N d) := by
  simp [reserved] at v
  rcases v with rfl|rfl <;>
    simp [Ty.ok,I,secondTag,N,Joins.carrier,other,vv]

theorem distinct (d) : (keys d).Nodup := by
  simp [keys,reserved,N,Joins.carrier,other,vv,I,secondTag]

def big (d : Nat) (w : D) : Policy := fun t q =>
  t ∈ keys d ∧
  (t = N d → q.holds w ∨ ∃ i ∈ reserved, q.holds (probe (tests d) i)) ∧
  (t ∈ reserved → options (tests d) q)

theorem allKeys (d w) : Alphabet (big d w) (keys d) where
  valid := by
    intro t h
    simp only [keys,List.mem_cons] at h
    rcases h with rfl|rfl|v
    · exact (shape _).1
    · exact (differs _).1
    · exact (fresh d v).1
  total := fun _ v => ⟨v,fun _ => .inl trivial,fun _ => .inr (.inl rfl)⟩
  only := fun _ _ h => h.1

theorem privateAt (d w) {i} (v : i ∈ reserved) (q) :
    big d w i q ↔ options (tests d) q :=
  ⟨fun h => h.2.2 v,fun h => ⟨by simp [keys,v],fun e => False.elim ((fresh d v).2.1 e),fun _ => h⟩⟩

theorem free (d w q) : big d w (other (N d)) q :=
  ⟨by simp [keys],fun e => False.elim ((differs _).2 e),fun v => False.elim ((fresh d v).2.2 rfl)⟩

theorem ready (d w) {i} (v : i ∈ reserved) : Ready (N d) (small (big d w) i (tests d)) := by
  have a := allKeys d w
  have b : Alphabet (small (big d w) i (tests d)) (keys d) :=
    ⟨a.valid,fun t h => ⟨a.total t h,fun _ => .inl rfl⟩,fun _ _ h => h.1.1⟩
  refine ⟨fun q => ⟨free _ _ _,fun e => False.elim ((fresh d v).2.2 e.symm)⟩,
    ⟨⟨by simp [keys],fun _ => .inr ⟨i,v,?_⟩,fun h => False.elim ((fresh d h).2.1 rfl)⟩,
      fun e => False.elim ((fresh d v).2.1 e.symm)⟩⟩
  exact probePasses b (fun _ h => h.2 rfl)

theorem constructorPasses {d c a} (p : Has 0 [] c (.arr a (N d))) (w) :
    holds (big d w) (N d) initial (start (N d) (mark (N d) c)) := by
  apply transfer (allKeys d w) (distinct d) rfl (fun _ h => privateAt d w h) either
  intro i h
  exact typed (shape d).1 (ready d w h) p bot cb (basic _ _ _)

theorem available {d w} (p : holds (big d w) (N d) initial w) : Ready (N d) (big d w) :=
  ⟨free _ _,by simp [keys],fun _ => .inl p,fun h => False.elim ((fresh d h).2.1 rfl)⟩

end F17.Finite
