# The positive bodies required by Problem 17

[Mendler's source rule](../../../sources/mendler.md) admits the body `Z a`. Every definition over the full language must cover these bodies without nested fixed points. The two excluded specifications below are separate necessary tests. [How to test](README.md).

````lean
import Shared

/- An interpretation of the whole language must work at least for every
   positive body built using variables, arrows and universal quantification.
   No assumption about translations of nested fixed points is needed. -/
namespace TLCA17
open F17 F17.CarrierAmplification.Continuation
open F17.FiniteSpecialisation.Relative Cut17.Numbered.Shadow

/-- Check each free occurrence of X. The counter k locates X under
    binders. The counter m counts exactly the domains traversed. -/
def test (accept : Nat → Prop) (k m : Nat) : Ty → Prop
  | .var i => i = k → accept m
  | .arr u v => test accept k (m+1) u ∧ test accept k m v
  | .all u => test accept (k+1) m u

def positive (f : Ty) := f.ok 1 ∧ test (fun m => m % 2 = 0) 0 0 f
def strict (f : Ty) := f.ok 1 ∧ test (fun m => m = 0) 0 0 f

/-- X is index zero in f. The recursor has an extra result binder
    outside X. In its step, X remains zero and Y has index one. -/
def realizes (f s : Ty) (c r : Tm) : Prop :=
  s.ok 0 ∧ Has 0 [] c (.arr (Ty.put 0 s f) s) ∧
  Has 0 [] r (Interaction.recursion s (f.liftAt 1)) ∧ Algebra.Law s c r

def retracts (f s : Ty) (c d : Tm) : Prop :=
  Embeds 0 (Ty.put 0 s f) s c d

def defines (spec : Ty → Ty → Tm → Tm → Prop) :=
  ∀ f, positive f → ∃ s c r, spec f s c r

theorem exampleAllowed : positive (Z a) ∧ ¬ strict (Z a) := by
  simp [positive, strict, test, Z, a, Ty.liftAt, Ty.ok]

theorem substitute (s : Ty) : Ty.put 0 s (Z a) = Z s := rfl

theorem noRecursor : ¬ defines realizes := by
  intro grant
  obtain ⟨s,c,r,ok,hc,hr,law⟩ := grant (Z a) exampleAllowed.1
  exact noLaw ok hc hr law

theorem noUnfold : ¬ defines retracts := by
  intro grant
  obtain ⟨s,c,d,h⟩ := grant (Z a) exampleAllowed.1
  exact noRetraction h.target h.code h.decode h.left

/-- Distinguish binding, single-domain occurrence and free indices. -/
theorem scopeControl :
    strict (.all (.arr (.var 0) (.var 1))) ∧
    ¬ positive (.all (.arr (.var 1) (.var 0))) ∧
    ¬ positive (.var 1) := by
  simp [strict, positive, Ty.ok, test]

/-- A single allowed instance of the unfold specification is easy. -/
theorem identityControl {s : Ty} (ok : s.ok 0) :
    positive a ∧ retracts a s (.lam s (.var 0)) (.lam s (.var 0)) :=
  ⟨by simp [positive, a, Ty.ok, test],
    ok,ok,.lam ok (.var rfl),.lam ok (.var rfl),
    .trans (.beta _ _ _) (.beta _ _ _)⟩

end TLCA17
````
