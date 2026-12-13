import FrontierResearch.Rows.Probe

/-! Reserve enough distinct tags for a strict inequality in the count.
Unlike the number of markers this depends only on the list length. -/
namespace F17.Rows
open Pure.Model Diagonal
open Tags (bot cb)
open Probes (width)
open Finite (mark words)

def reserved (d : List Path) := Probes.supply 1 (d.length + 1)
def keys (d) := N d :: other (N d) :: reserved d
def tests (d) := words (keys d) (most d + 1)

theorem enough (d : List Path) : d.length < (keys d).length := by
  simp [keys,reserved,Probes.size]; omega

theorem either (d t) : ∃ i ∈ reserved d, t ≠ i := by
  have a : (reserved d).Nodup := Probes.distinct _ _
  have b : (reserved d).length = d.length + 1 + 1 := Probes.size _ _
  generalize reserved d = l at *
  match l with
  | [] => simp at b
  | [_] => simp at b
  | i :: j :: l =>
    by_cases h : t = i
    · exact ⟨j,by simp,fun e => (List.nodup_cons.mp a).1 (by simp [← h,e])⟩
    exact ⟨i,by simp,h⟩

theorem fresh (d) {i} (v : i ∈ reserved d) :
    i.ok 0 ∧ i ≠ N d ∧ i ≠ other (N d) := by
  obtain ⟨o,_,b⟩ := Probes.fresh v
  refine ⟨o,?_,?_⟩ <;> intro h <;> subst i <;>
    simp [width,N,Joins.carrier,other,vv] at b

theorem distinct (d) : (keys d).Nodup := by
  have h : N d ∉ reserved d := fun v => (fresh d v).2.1 rfl
  have g : other (N d) ∉ reserved d := fun v => (fresh d v).2.2 rfl
  exact List.nodup_cons.mpr ⟨by simp [Ne.symm (differs (N d)).2,h],
    List.nodup_cons.mpr ⟨g,Probes.distinct _ _⟩⟩

def big (d : List Path) (w : Row) : Policy := fun t q =>
  t ∈ keys d ∧
  (t = N d → q.holds w ∨ ∃ i ∈ reserved d, q.holds (solo (probe d (tests d) i))) ∧
  (t ∈ reserved d → options (tests d) q)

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

theorem privateAt (d w) {i} (v : i ∈ reserved d) (q) :
    big d w i q ↔ options (tests d) q :=
  ⟨fun h => h.2.2 v,fun h => ⟨by simp [keys,v],fun e => False.elim ((fresh d v).2.1 e),fun _ => h⟩⟩

theorem free (d w q) : big d w (other (N d)) q :=
  ⟨by simp [keys],fun e => False.elim ((differs _).2 e),fun v => False.elim ((fresh d v).2.2 rfl)⟩

theorem ready (d w) {i} (v : i ∈ reserved d) : Ready (N d) (small (big d w) i (tests d)) := by
  have a := allKeys d w
  have b : Alphabet (small (big d w) i (tests d)) (keys d) :=
    ⟨a.valid,fun t h => ⟨a.total t h,fun _ => .inl rfl⟩,fun _ _ h => h.1.1⟩
  refine ⟨fun q => ⟨free _ _ _,fun e => False.elim ((fresh d v).2.2 e.symm)⟩,
    ⟨⟨by simp [keys],fun _ => .inr ⟨i,v,?_⟩,fun h => False.elim ((fresh d h).2.1 rfl)⟩,
      fun e => False.elim ((fresh d v).2.1 e.symm)⟩⟩
  exact probePasses b (fun _ h => h.2 rfl)

theorem constructorPasses {d c a} (p : Has 0 [] c (.arr a (N d))) (w) :
    holds (big d w) (N d) initial (diag (start (N d) (mark (N d) c))) := by
  apply transfer (allKeys d w) (distinct d) (enough d) (fun _ h => privateAt d w h) (either d)
  intro i h
  exact typed (shape d).1 (ready d w h) p (diag bot) (fun _ => cb) (basic _ _ _)

theorem available {d w} (p : holds (big d w) (N d) initial w) : Ready (N d) (big d w) :=
  ⟨free _ _,by simp [keys],fun _ => .inl p,fun h => False.elim ((fresh d h).2.1 rfl)⟩

end F17.Rows
