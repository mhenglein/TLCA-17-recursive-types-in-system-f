import FrontierResearch.Diagonal.Pattern

/-! Enough type arguments that cannot be built by a given program.
Each test type has no proper closed subtree. -/
namespace F17.Probes
open Diagonal

def width : Ty → Nat
  | .var _ => 0
  | .arr _ b => width b + 1
  | .all b => width b

def limit : Tm → Nat
  | .var _ => 0
  | .app m k => max (limit m) (limit k)
  | .lam _ m | .gen m => limit m
  | .inst m a => max (limit m) (width a)

def line : Nat → Ty
  | 0 => .var 0
  | i+1 => .arr (.var 0) (line i)

theorem shape (i) : (line i).ok 1 ∧ ¬ (line i).ok 0 ∧ bare (line i) ∧ width (line i) = i := by
  induction i with
  | zero => simp [line,Ty.ok,bare,width]
  | succ i ih => simp [line,Ty.ok,bare,width,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]

def spare (k i) := Ty.all (line (k+i+1))
def supply (k m) := (List.range (m+1)).map (spare k)

theorem size (k m) : (supply k m).length = m+1 := by simp [supply]
theorem distinct (k m) : (supply k m).Nodup := by
  unfold supply List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hne e
  have h := congrArg width e
  simp only [spare,width,(shape _).2.2.2] at h
  omega

theorem fresh {k m i} (h : i ∈ supply k m) : Ty.ok 0 i ∧ rigid i ∧ k < width i := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  refine ⟨(shape _).1,Diagonal.unique ⟨(shape _).2.1,(shape _).2.2.1⟩,?_⟩
  simp only [spare,width,(shape _).2.2.2]
  omega

theorem absent {i m} (h : limit m < width i) (k Γ) :
    ¬ contains (fun a _ => a = i) k Γ m := by
  induction m generalizing Γ k with
  | var => exact fun e => e
  | app _ _ p q =>
    simp only [limit,Nat.max_lt] at h
    exact fun e => e.elim (p h.1 _ _) (q h.2 _ _)
  | lam _ _ p | gen _ p => exact p h _ _
  | inst _ _ p =>
    simp only [limit,Nat.max_lt] at h
    rintro (v|⟨_,_,rfl⟩)
    · exact p h.1 _ _ v
    · exact Nat.lt_irrefl _ h.2

end F17.Probes
