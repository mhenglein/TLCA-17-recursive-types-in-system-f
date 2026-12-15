# Distinguish two uses of one gate with the same tag

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Child

namespace Colour117.Control
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

def a := Ty.var 0
def w := Tm.app (.app (.lam a (.lam a (.var 0))) (.var 0)) (.var 0)
def val : FirstPass.V := .gate a base base (.ref 0 (.ext 0))
def copies : D (.code w base (fun _ => val)) :=
  .code fun _ => .gate rootTag (by intro i; simp [rootTag]) (.ref 31)

def coord (i : Nat) : Address := ⟨0,31,.ext 0,[⟨i,rootTag,a,base,base⟩]⟩
theorem sameTag :
    address copies 0 [] 0 = none ∧
    address copies 0 [] 1 = some (coord 1) ∧
    address copies 0 [] 2 = some (coord 2) ∧
    coord 1 ≠ coord 2 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro e
  have h := congrArg (fun c => c.gates.map Site.firstLeaf) e
  exact Nat.noConfusion (show (0:Nat) = 1 from Nat.succ.inj (List.cons.inj h).1)

theorem later : Conv (selected [a] w) (.var 2) :=
  .trans (.app (.beta a (.lam a (.var 0)) (.var 1)) (.refl (x:=.var 2)))
    (.beta a (.var 0) (.var 2))

theorem wrongCopy : ¬ Conv (selected [a] w) (.var 1) := by
  intro e
  have bad : Conv (.var 2) (.var 1) := .trans (.symm later) e
  have h := Pure.Model17.sound (erase_conv bad)
    (ρ:=fun i => N i []) (fun _ => nClosed _ _)
  have p : (2:Nat) = 1 := (nInj h).1
  omega

end Colour117.Control
````
