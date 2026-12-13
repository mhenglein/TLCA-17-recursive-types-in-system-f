import FrontierResearch.Probes.Transfer

/-! Validate an arbitrary constructor without assuming its value
passes at the carrier. Choose the omitted test only after a failure. -/
namespace F17.Probes
open Pure.Model Diagonal
open Tags (initial count bot cb)
open Returning (endsAt)

def bound (n c) := max (limit c) (max (width n) (width (other n)))
abbrev tests (n c) := supply (bound n c) (count n)

theorem properties {n c i m} (h : i ∈ supply (bound n c) m) :
    Ty.ok 0 i ∧ rigid i ∧ limit c < width i ∧ i ≠ n ∧ i ≠ other n := by
  obtain ⟨o,r,y⟩ := fresh h
  simp only [bound,Nat.max_lt] at y
  exact ⟨o,r,y.1,fun g => Nat.ne_of_lt y.2.1 (congrArg width g.symm),
    fun g => Nat.ne_of_lt y.2.2 (congrArg width g.symm)⟩

theorem smallPermits {b i w l} (e : endsAt 0 b) (v : i ∈ l) (r : rigid i) :
    permits (small (.all b) w l i) (fun a _ => a = i) := by
  intro a _ τ σ _ h d no p
  apply p _ (filledClosed h _ _)
  by_cases g : ∃ k, a = Ty.var k
  · obtain ⟨k,rfl⟩ := g
    simpa [interp,fill,holds] using d k
  exact ⟨fun t => .inr ⟨i,v,accepts e ⟨g,τ,h,t⟩ _ _ _ _⟩,
    fun t => False.elim (no (r _ ⟨g,τ,h,t⟩))⟩

theorem one {b a c w} (e : endsAt 0 b) (p : Has 0 [] c (.arr a (.all b)))
    {i m} (v : i ∈ supply (bound (.all b) c) m) :
    holds (small (.all b) w (supply (bound (.all b) c) m) i) (.all b) initial (start (.all b) c) := by
  obtain ⟨_,r,z,_,neq⟩ := properties v
  have d : agrees (small (.all b) w (supply (bound (.all b) c) m) i) (base (.all b)) initial :=
    fun _ => ⟨fun t => False.elim ((differs _).2 t),fun t => False.elim (neq t.symm)⟩
  have k := typing (smallPermits e v r) p (absent z 0 []) (legalBase _) d
    Stream.Raw.valid (by intro j t h; simp at h)
  exact k bot cb (basic _ _ _)

theorem constructorPasses {b a c w} (e : endsAt 0 b) (g : allowed (.all b))
    (p : Has 0 [] c (.arr a (.all b))) :
    holds (big (.all b) w (tests (.all b) c)) (.all b) initial (start (.all b) c) := by
  apply transfer g _ (distinct _ _) (fun _ v => one e p v)
  rw [size]; exact Nat.lt_succ_self _

end F17.Probes
