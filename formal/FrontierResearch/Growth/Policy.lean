import FrontierResearch.Growth.Probe

namespace F17.Growth
open Pure.Model
open Diagonal (start other differs vv)
open Finite (reserved secondTag either mark)
open Tags (bot)

theorem fresh (l) {i} (v : i ∈ reserved) :
    i.ok 0 ∧ i ≠ N l ∧ i ≠ other (N l) := by
  simp [reserved] at v
  rcases v with rfl|rfl <;>
    simp [Ty.ok,I,secondTag,N,Joins.carrier,other,vv]

def big (l : List Form) (w : Row) : Policy := fun t q =>
  (t = N l → q.holds 0 w ∨ ∃ i ∈ reserved, q.holds 0 (probe i)) ∧
  (t ∈ reserved → options q)

theorem total (l w t) : big l w t top :=
  ⟨fun _ => .inl trivial,fun _ => .inr (.inl rfl)⟩

theorem privateAt (l w) {i} (v : i ∈ reserved) (q) :
    big l w i q ↔ options q :=
  ⟨fun h => h.2 v,fun h => ⟨fun e => False.elim ((fresh l v).2.1 e),fun _ => h⟩⟩

theorem free (l w q) : big l w (other (N l)) q :=
  ⟨fun e => False.elim ((differs _).2 e),fun v => False.elim ((fresh l v).2.2 rfl)⟩

theorem ready (l w) {i} (v : i ∈ reserved) : Ready (N l) (small (big l w) i) := by
  refine ⟨fun q => ⟨free _ _ _,fun e => False.elim ((fresh l v).2.2 e.symm)⟩,
    ⟨⟨fun _ => .inr ⟨i,v,?_⟩,fun h => False.elim ((fresh l h).2.1 rfl)⟩,
      fun e => False.elim ((fresh l v).2.1 e.symm)⟩⟩
  exact probePasses (fun _ => ⟨total _ _ _,fun _ => .inl rfl⟩) (fun _ h => h.2 rfl)

theorem constructorPasses {l c a} (p : Has 0 [] c (.arr a (N l))) (w) :
    holds (big l w) (N l) initial 0 (diag (start (N l) (mark (N l) c))) := by
  apply transfer (fun _ h => privateAt l w h) either
  intro i h
  exact typed (shape l).1 (ready l w h) p 0 (Nat.le_refl _) (diag bot) goodBot (basic _ _ _ _)

theorem available {l w} (p : holds (big l w) (N l) initial 0 w) : Ready (N l) (big l w) :=
  ⟨free _ _,fun _ => .inl p,fun h => False.elim ((fresh l h).2.1 rfl)⟩

end F17.Growth
