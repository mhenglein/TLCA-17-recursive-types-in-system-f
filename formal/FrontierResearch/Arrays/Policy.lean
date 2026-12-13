import FrontierResearch.Arrays.Probe

/-! Use total at any varying sequence of type arguments. Reserve
the same two constant sequences in every copy. -/
namespace F17.Arrays
open Pure.Model
open Probes (width supply)
open Diagonal (other differs vv)
open Finite (mark)
open Tags (bot)

def reserved := Rows.reserved []
def keys (l : List Path) : Lists := fun m => N l :: other (N l) :: supply 1 (m+1)

theorem fresh (l) {m i} (v : i ∈ supply 1 m) :
    i.ok 0 ∧ i ≠ N l ∧ i ≠ other (N l) := by
  obtain ⟨o,_,b⟩ := Probes.fresh v
  refine ⟨o,?_,?_⟩ <;> intro h <;> subst i <;>
    simp [width,N,Joins.carrier,other,vv] at b

theorem safe (l) {i} (v : i ∈ reserved) :
    i.ok 0 ∧ i ≠ N l ∧ i ≠ other (N l) := fresh l (m := 1) v

theorem distinct (l m) : (keys l m).Nodup := by
  have h : N l ∉ supply 1 (m+1) := fun v => (fresh l v).2.1 rfl
  have g : other (N l) ∉ supply 1 (m+1) := fun v => (fresh l v).2.2 rfl
  exact List.nodup_cons.mpr ⟨by simp [Ne.symm (differs (N l)).2,h],
    List.nodup_cons.mpr ⟨g,Probes.distinct _ _⟩⟩

theorem reserveTag (l) {i} (v : i ∈ reserved) : over (keys l) (fixed i) := by
  obtain ⟨j,e,rfl⟩ := List.mem_map.mp (show i ∈ supply 1 1 from v)
  intro m
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by have := List.mem_range.mp e; omega),rfl⟩

theorem equal {a b} (h : fixed a = fixed b) : a = b := congrFun h 0

def big (l : List Path) (w : Row) : Policy := fun t q =>
  over (keys l) t ∧ (q = top ∨ ∃ r, t = fixed r) ∧
  (t = fixed (N l) → q.holds start w ∨ ∃ i ∈ reserved, q.holds start (witness l (keys l) i)) ∧
  (∀ i ∈ reserved, t = fixed i → options (most l) q)

theorem allKeys (l w) : Alphabet (big l w) (keys l) where
  valid := by
    intro t h m
    have v := h m
    simp only [keys,List.mem_cons] at v
    rcases v with e|e|v
    · rw [e]; exact (shape _).1
    · rw [e]; exact (differs _).1
    · exact (fresh l v).1
  total := fun _ v => ⟨v,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩
  only := fun _ _ h => h.1
  length := fun m => by simp [keys,size,Probes.size]

theorem privateAt (l w) {i} (v : i ∈ reserved) (q) :
    big l w (fixed i) q ↔ options (most l) q :=
  ⟨fun h => h.2.2.2 _ v rfl,fun h => ⟨reserveTag l v,.inr ⟨i,rfl⟩,
    fun e => False.elim ((safe l v).2.1 (equal e)),fun _ _ _ => h⟩⟩

theorem free (l w q) : big l w (fixed (other (N l))) q :=
  ⟨fun m => by simp [fixed,keys],.inr ⟨_,rfl⟩,
    fun e => False.elim ((differs _).2 (equal e)),
    fun _ v e => False.elim ((safe l v).2.2 (equal e.symm))⟩

theorem ready (l w) {i} (v : i ∈ reserved) :
    Ready (N l) (small (most l) (big l w) i) := by
  refine ⟨fun q => ⟨free _ _ _,fun e => False.elim ((safe l v).2.2 (equal e.symm))⟩,
    ⟨⟨fun _ => by simp [fixed,keys],.inr ⟨_,rfl⟩,fun _ => .inr ⟨i,v,?_⟩,
      fun _ h e => False.elim ((safe l h).2.1 (equal e.symm))⟩,
      fun e => False.elim ((safe l v).2.1 (equal e.symm))⟩⟩
  exact witnessPasses (sub (allKeys l w) _ _) (distinct l) (fun _ _ h => h.1.2.1) (fun _ h => h.2 rfl)

theorem constructorPasses {l c a} (p : Has 0 [] c (.arr a (N l))) (w) :
    holds (big l w) (N l) initial start (diag (Diagonal.start (N l) (mark (N l) c))) := by
  apply transfer (allKeys l w) (fun _ h => privateAt l w h) (Rows.either [])
  intro i h
  exact typed (shape l).1 (ready l w h) p start (stay _) (diag bot) goodBot (basic _ _ _ _)

theorem available {l w} (p : holds (big l w) (N l) initial start w) : Ready (N l) (big l w) :=
  ⟨free _ _,fun _ => by simp [fixed,keys],.inr ⟨_,rfl⟩,fun _ => .inl p,
    fun _ h e => False.elim ((safe l h).2.1 (equal e.symm))⟩

end F17.Arrays
