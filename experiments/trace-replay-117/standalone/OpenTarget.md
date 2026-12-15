# Allow arbitrary common parameters for each body

These stronger necessary tests allow a different finite context, carrier and pair of terms for every [positive System F body](Target.md). The [source application](../../../notes/trace-replay-117.md#scope-of-the-source-rule) needs only one closed instance.

````lean
import Flexible

namespace TLCA17.Open
open F17 Tm
open F17.CarrierAmplification.Continuation F17.FiniteSpecialisation.Relative

/-- Even the carrier and both operators may depend on a finite ambient
    context, chosen separately for each body, before Y, g and p are added. -/
def provides (rule : Nat → List Ty → Ty → Ty → Tm → Tm → Prop) :=
  ∀ f, positive f → ∃ n Γ s c r, wellFormed n Γ ∧ s.ok n ∧ rule n Γ f s c r

def recursor (n : Nat) (Γ : List Ty) (f s : Ty) (c r : Tm) :=
  Has n Γ c (.arr (Ty.put 0 s f) s) ∧
  Has n Γ r (Interaction.recursion s (f.liftAt 1)) ∧ Algebra.Law s c r

def unfoldRule (n : Nat) (Γ : List Ty) (f s : Ty) (c d : Tm) :=
  Has n Γ c (.arr (Ty.put 0 s f) s) ∧
  Has n Γ d (.arr s (Ty.put 0 s f)) ∧ inverse c d

theorem noRecursor : ¬ provides recursor := by
  intro grant
  obtain ⟨n,Γ,s,c,r,g,o,hc,hr,law⟩ := grant (Z a) exampleAllowed.1
  exact noLaw o g hc hr law

theorem noUnfold : ¬ provides unfoldRule := by
  intro grant
  obtain ⟨n,Γ,s,c,d,g,o,hc,hd,law⟩ := grant (Z a) exampleAllowed.1
  exact noRetraction o g hc hd law

namespace Controls

-- The two variables trivially meet the type demands. The open test
-- moves both of them under p and g, and the type a under Y.
def ctx := [Ty.arr (Z a) a, Interaction.recursion a (Z a)]

theorem genuine :
    wellFormed 1 ctx ∧ a.ok 1 ∧
    Has 1 ctx (var 0) (.arr (Z a) a) ∧
    Has 1 ctx (var 1) (Interaction.recursion a (Z a)) ∧
    ¬ Algebra.Law a (var 0) (var 1) := by
  have g : wellFormed 1 ctx := by
    simp [ctx, wellFormed, Z, a, Ty.ok, Ty.liftAt, Interaction.recursion]
  have o : a.ok 1 := Nat.zero_lt_succ 0
  have c : Has 1 ctx (var 0) (.arr (Z a) a) := .var rfl
  have r : Has 1 ctx (var 1) (Interaction.recursion a (Z a)) := .var rfl
  exact ⟨g,o,c,r,noLaw o g c r⟩

-- In the context X, x:X, let the two maps use x as a dummy argument.
def dummy := app (lam a (lam a (var 0))) (var 0)

theorem works : wellFormed 1 [a] ∧ a.ok 1 ∧ unfoldRule 1 [a] a a dummy dummy := by
  have o : a.ok 1 := Nat.zero_lt_succ 0
  have h : Has 1 [a] dummy (.arr a a) := .app (.lam o (.lam o (.var rfl))) (.var rfl)
  refine ⟨by simp [wellFormed, a, Ty.ok],o,h,h,?_⟩
  exact (FiniteSpecialisation.Check.norm 12
    (app (dummy.liftAt 0) (app (dummy.liftAt 0) (var 0)))).property

end Controls
end TLCA17.Open
````
