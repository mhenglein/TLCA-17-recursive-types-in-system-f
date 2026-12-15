# Identify the exact contributing cut leaf

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Track

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

def Contributes (Γ : List Ty) (x : Tm) (i key : Nat) :=
  Leaf x (key / Γ.length) i ∧ count key (selected Γ x) = 1 ∧
  Conv (selected Γ x) (.var key) ∧ (∀ l, Conv (selected Γ x) (.var l) → l = key)

theorem fixed {Γ x i k k'} (h : Contributes Γ x i k) (e : Contributes Γ x i k') : k = k' :=
  e.2.2.2 _ h.2.2.1

theorem winner {j Γ x t i v n m past k h hist o c l d s}
    {a : D v} {z : Deck l} (wt : Has j Γ x t)
    (u : Unpack (FirstPass.erase v) x) (decl : Γ[i]? = some t) (eq : Conv x (.var i))
    (run : Run (z:=.ref i c) n m past k h hist a (entry s j d) (.ref o) z)
    (start : Colours s) :
    ∃ key path, Contributes Γ x i key ∧
      address a 0 [] (key / Γ.length) = some ⟨i,o,c,path⟩ ∧
      ∃ y : Rack z, ∃ log,
        Trip (z:=.ref i c) (c:=.ref o) n m past k h hist (prime a 0 []) (startRack [] start j d)
          (.ref (.cut (key / Γ.length)) path (.old path c)) y log := by
  obtain ⟨_,_,key,_,lf,ct,_,sel,uniq,_,_⟩ := select wt eq
  obtain ⟨x',y,log,r⟩ := travel run (prime a 0 []) (startRack [] start j d)
  cases x' with
  | ref j0 path col =>
    obtain ⟨b,rfl,e⟩ := identifies r _ _ (initialValue u a sel)
    have hi : i < Γ.length := List.getElem?_eq_some_iff.mp decl |>.choose
    have he : key / Γ.length = b := by
      rw [← e]
      simp [row,Nat.add_mul_div_left _ _ (show 0 < Γ.length by omega),Nat.div_eq_of_lt hi]
    obtain ⟨ad,eqcol⟩ := (followAll r (known a)
      (allProbes (f:=LookupOK (address a 0 [])) (fun _ _ _ _ => trivial) _ _ _ _)).1
    subst col
    refine ⟨key,path,⟨lf,ct,sel,uniq⟩,?_,y,log,?_⟩
    · rw [he]; exact ad
    · rw [he]; exact r

end Colour117
````
