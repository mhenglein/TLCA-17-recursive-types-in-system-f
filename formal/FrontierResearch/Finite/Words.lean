import FrontierResearch.Finite.Typing

/-! A word is stored as a chain of arrows ending at vv.
These are answer codes. They need not be permitted type arguments. -/
namespace F17.Finite
open Diagonal

def words (k : List Ty) : Nat → List Ty
  | 0 => [vv]
  | d+1 => k.flatMap fun a => (words k d).map (Ty.arr a)

theorem step {k d s} :
    s ∈ words k (d+1) ↔ ∃ a ∈ k, ∃ t ∈ words k d, Ty.arr a t = s := by
  simp only [words,List.mem_flatMap,List.mem_map]

theorem nodup {k : List Ty} (h : k.Nodup) (d) : (words k d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun v e => v (Ty.arr.inj e).2) ih
    · apply List.Pairwise.imp _ h
      intro a b u x v y w e
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp v
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp w
      exact u (Ty.arr.inj e).1

theorem size (k : List Ty) (d) : (words k d).length = k.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    have h (l : List Ty) :
        (l.flatMap fun a => (words k d).map (Ty.arr a)).length = l.length * k.length ^ d := by
      induction l with
      | nil => simp
      | cons a l u => simp [ih,u,Nat.succ_mul,Nat.add_comm]
    rw [words,h,Nat.pow_succ,Nat.mul_comm]

theorem missing {k : List Ty} (p : k.Nodup) (m : k.length = 4) (d) (f : Ty → Ty) :
    ∃ i ∈ words k (d+1), i ∉ (words k d).map f := by
  apply Classical.byContradiction
  intro h
  have a : words k (d+1) ⊆ (words k d).map f :=
    fun {i} v => Classical.byContradiction (fun u => h ⟨i,v,u⟩)
  have e := (nodup p (d+1)).length_le_of_subset a
  rw [List.length_map,size,size,m,Nat.pow_succ] at e
  have : 0 < 4^d := Nat.pow_pos (by decide)
  omega

end F17.Finite
