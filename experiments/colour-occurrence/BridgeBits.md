# Compare with the lead component and test private arguments

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import EveryPass
import BaseD

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17.Numbered.Shadow

theorem agrees {t past keep i j} (p : Joined t past keep i j) :
    Connected t past keep i j := by
  intro b h
  induction p with
  | self => rfl
  | edge e le lr x y => exact h _ _ e _ _ le lr x y
  | step _ _ u v => exact u.trans v

theorem componentOn {t past keep i j} :
    component t past keep i j = true ↔ Joined t past keep i j := by
  classical
  simp [component]

theorem samePart {t past keep i} (le : keep ≤ i) :
    component t past keep i = part t past keep i := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [componentOn,part_on]
  refine ⟨agrees,fun h => ?_⟩
  have p : component t past keep i i = true := componentOn.mpr (.self le)
  exact componentOn.mp ((h _ (closedComponent t past keep i)).symm.trans p)

namespace Control

def site : Site := ⟨0,rootTag,.var 0,base,base⟩
def line : Line := ⟨site,[],false,[]⟩
def bothBits : Ink := ⟨fun i => decide (i ≠ 2),fun _ => true⟩
def wholeCut : Scheme := ⟨0,0,true,bothBits⟩
def lateCut : Scheme := ⟨2,3,false,bothBits⟩

def secret := A.rx 2 (.all (.arr (.rx 1 (.ext 0)) (.idx 0)))

/-- The gate mentions choice 3 only. Choice 1 still changes a name
    hidden inside the older choice 2, under the private binder. -/
theorem hidden :
    expand wholeCut true (.rx 3 secret) = .all false (.arr (.old 0 true) (.idx 0)) ∧
    expand wholeCut false secret = expand wholeCut true (.rx 3 secret) ∧
    expand lateCut false secret = expand lateCut true secret := ⟨rfl,rfl,rfl⟩

/-- The age bound really is needed for an omitted slot. -/
theorem impossibleAge :
    ¬Quiet 3 2 (.rx 1 (.ext 4)) ∧
    expand lateCut true (.rx 1 (.ext 4)) ≠ expand lateCut false (.ext 4) := by
  refine ⟨fun h => ?_,?_⟩
  · have v : 4 < 2 := h.1 (by decide)
    omega
  · intro e
    cases e

/-- A later bare operand crosses. Its compound wrapper subsequently
    preserves even the inner fresh bit, the binder and old choice 1. -/
def privateOperand : Paint (.all (.arr (.rx 4 (.ext 9)) secret)) :=
  .all [] (.arr (.rx 4 6 line (.fresh [] 9)) (.old [] secret))

theorem keepCompound :
    paint wholeCut (.rx 5 7 line privateOperand) = paint wholeCut privateOperand ∧
    paint wholeCut privateOperand =
      .all false (.arr (.fresh 9 true) (.all false (.arr (.old 0 true) (.idx 0)))) ∧
    paint wholeCut (.rx 5 7 (line.child 6) (.rx 4 6 line (.fresh [] 9))) =
      .fresh 9 false := ⟨rfl,rfl,rfl⟩

end Control
end Colour117
````
