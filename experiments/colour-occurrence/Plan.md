# Obtain both plans from historical connected components

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Preserve

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/-- A connected component uses only actual free slots at the births
    in the prefix. Keeping isolated choices needs no exception. -/
inductive Joined (t : Ty) (past : List Event) (keep : Nat) : Nat → Nat → Prop where
  | self {i} : keep ≤ i → Joined t past keep i i
  | edge {d g i j} : Born t past d g → keep ≤ i → keep ≤ j →
      slotAt d g.slots i → slotAt d g.slots j → Joined t past keep i j
  | step {i j k} : Joined t past keep i j → Joined t past keep j k → Joined t past keep i k

noncomputable def component (t : Ty) (past : List Event) (keep seed i : Nat) : Bool := by
  classical
  exact decide (Joined t past keep seed i)

theorem closedComponent (t past keep seed) :
    ClosedBits t past keep (component t past keep seed) := by
  classical
  intro a g born i j li lj x y
  have h : Joined t past keep seed i ↔ Joined t past keep seed j :=
    ⟨fun q => .step q (.edge born li lj x y),fun q => .step q (.edge born lj li y x)⟩
  simp [component,h]

structure Plan (t : Ty) (past : List Event) (cuts : Dates) where
  keep : Nat
  split : Nat
  later : Bool
  bits : Nat → Bool
  start : if later then keep = 0 ∧ split = 0 else (keep,split) ∈ cuts
  closed : ClosedBits t past keep bits

namespace Plan
variable {t past cuts}

noncomputable def suffix (b : Nat × Nat) (h : b ∈ cuts) (seed : Nat) : Plan t past cuts :=
  ⟨b.1,b.2,false,component t past b.1 seed,h,closedComponent _ _ _ _⟩

noncomputable def whole (seed : Nat) : Plan t past cuts :=
  ⟨0,0,true,component t past 0 seed,⟨rfl,rfl⟩,closedComponent _ _ _ _⟩

noncomputable def anchor (a : Plan t past cuts) : Ink := cutInk t past a.keep a.bits

def use (a : Plan t past cuts) (p : Ink) : Scheme := ⟨a.split,a.keep,a.later,p⟩

theorem wholeOnly (a : Plan t past cuts) (e : a.later = true) : a.keep = 0 :=
  by
    have h := a.start
    rw [if_pos e] at h
    exact h.1

theorem safeOld {v n j ds s u} (a : Plan t past ((n,j)::ds)) (h : Dated n j ds s u v) :
    Stored (Quiet a.keep a.split) v := by
  cases e : a.later with
  | false =>
    have z := a.start
    simp only [e,Bool.false_eq_true,if_false] at z
    exact h.old z
  | true =>
    rw [a.wholeOnly e]
    apply h.start.map
    intro x hx
    clear hx
    induction x with
    | rx _ _ g => exact ⟨fun y => False.elim (Nat.not_lt_zero _ y),g⟩
    | arr _ _ l r => exact ⟨l,r⟩
    | all _ g => exact g
    | _ => trivial

theorem oldInk {n m} (a : Plan t past cuts) (h : Forest t n m past)
    {p} (w : Retain n m a.anchor p) : Coloured t past a.keep p := by
  intro d g born i le slot
  have size := Cut17.Numbered.scope h born
  rw [w.1 _ (atBound size.2.1 slot),w.2 _ size.1]
  exact cutValid h a.closed d g born i le slot

end Plan

end Colour117
````
