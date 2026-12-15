# cert/CheckTree.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Choose
import NumberedTree
open F17 F17.CutSub FirstPass R2Split Cut17.Numbered
namespace CheckTree

/-- At an arbitrary node the full marked term fixes a unique reference.
    The conclusion concerns the reference name, not the retained label. -/
theorem leaf {d s t v i j n p Γ x h b past seed}
    (tr : Tree d s t v i j n p Γ x h b past seed) :
    ∃ k, Leaf x (k / Γ.length) i ∧ count k (selected Γ x) = 1 ∧
      Conv (selected Γ x) (.var k) ∧
      (∀ a, Conv (selected Γ x) (.var a) → a = k) ∧
      merge Γ.length k = i ∧ SameWinner (selected Γ x) k := by
  cases tr with
  | head _ _ _ _ _ _ ty read _ _ eq _ _ run _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_,back,k,_,le,ct,_,cv,u,_,w⟩ := R2Split.select ty eq
    refine ⟨k,le,ct,cv,u,?_,w⟩
    have same : Pure.Conv (F17.erase x)
        (F17.erase (subst Ty.var (names (merge Γ.length)) (selected Γ x))) := by
      rw [back]
      exact .refl _
    exact (w read same run.forget).symm
#print axioms leaf
end CheckTree

````
