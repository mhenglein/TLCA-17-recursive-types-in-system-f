import FrontierResearch.Rows.Control

/-! In one coordinate, an endomorphism can project a longer code to
any deleted code, even though it preserves the whole palette. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code key hit)
open Tags (bot ap absD cp cb eval closedAbs)
open Tags.Boundary (finId)

def shorter : Ty → Ty
  | .arr i _ => i
  | i => i

def lower (x : D) : D := fun a => ∃ t, x (key t) ∧ code (shorter t) a

theorem lowerFin : Tags.Fin lower := by
  rintro x _ ⟨t,b,h⟩
  obtain ⟨u,v,g⟩ := finId x (key t) b
  exact ⟨u,v,fun _ w => ⟨t,g _ w,h⟩⟩

theorem lowerClosed (x) : Closed (lower x) := by
  rintro a b e ⟨t,v,h⟩
  exact ⟨t,v,Ent.trans h e⟩

theorem lowerCode (i) : lower (code i) = code (shorter i) := by
  funext a; apply propext
  constructor
  · rintro ⟨t,r,h⟩
    rw [(hit i t).mp r]; exact h
  exact fun h => ⟨i,Ent.refl,h⟩

def unary (q : Tags.Can) (g : D) := ∀ x, Closed x → q.holds x → q.holds (ap g x)

theorem noUnary : ∃ g, Closed g ∧ unary Joins.palette g ∧ ∀ i, ¬ unary (Joins.omitOne i) g := by
  refine ⟨absD lower,closedAbs lowerFin (fun x _ => lowerClosed x),?_,?_⟩
  · intro x v p
    rw [eval lowerFin v]
    rcases p with rfl|⟨k,rfl⟩
    · exact .inl (by funext a; simp [lower,bot])
    rw [lowerCode]; exact .inr ⟨_,rfl⟩
  intro i h
  have e : Ty.arr i i ≠ i := by
    intro m
    have t := congrArg sizeOf m
    simp at t
  have v : Closed (code (.arr i i)) := cp _
  have m := h _ v (.inr ⟨_,e,rfl⟩)
  rw [eval lowerFin v,lowerCode,shorter] at m
  exact Joins.absentKey m Ent.refl

end F17.Rows
