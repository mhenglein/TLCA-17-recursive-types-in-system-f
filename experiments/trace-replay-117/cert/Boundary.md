# cert/Boundary.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Descent
import SuffixTests
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

open F17.CarrierAmplification.Continuation F17.FiniteSpecialisation.Relative Tm
open F17.FiniteSpecialisation.Check (sound norm)
open F17.Stream

/-- The actual instance of the recursor in named mathematical notation
    is ∀Y.(∀X.(X→S)→(X→Y)→(∀A.(X→A)→A)→Y)→S→Y.
    In the innermost type X has index one, not zero. -/
theorem signature (s : Ty) :
    Interaction.recursion s (Z a) =
      .all (.arr (.all (.arr (.arr (.var 0) ((s.liftAt 0).liftAt 0))
        (.arr (.arr (.var 0) (.var 1))
          (.arr (.all (.arr (.arr (.var 1) (.var 0)) (.var 0))) (.var 1)))))
        (.arr (s.liftAt 0) (.var 0))) := rfl

namespace Exercise

def empty : Ty := .all (.var 0)
def pack : Tm := lam (Z empty) (app (inst (var 0) empty) (lam empty (var 0)))
def unpack : Tm := lam empty (inst (var 0) (Z empty))
def recur : Tm := gen (lam (alg empty a) (lam empty (inst (var 0) a)))

theorem tried :
    Has 0 [] pack (.arr (Z empty) empty) ∧
    Has 0 [] unpack (.arr empty (Z empty)) ∧
    Has 0 [] recur (Interaction.recursion empty (Z a)) :=
  ⟨sound rfl,sound rfl,sound rfl⟩

theorem failInverse : ¬ Conv (app unpack (app pack (var 0))) (var 0) :=
  noRetraction (by simp [Ty.ok,empty]) tried.1 tried.2.1

theorem failRule : ¬ Algebra.Law empty pack recur :=
  noLaw (by simp [Ty.ok,empty]) tried.1 tried.2.2

/-- In the opposite direction there is an actual split for every
    closed S. Send x to evaluation at x, then use the identity. -/
def send (s : Ty) := lam s (gen (lam (.arr (s.liftAt 0) a) (app (var 0) (var 1))))
def run (s : Ty) := lam (Z s) (app (inst (var 0) s) (lam s (var 0)))

theorem selfControl {s w} (o : Ty.ok 0 s) (word : Written s w) :
    ∃ v, Written s v ∧ w ≤ v :=
  transferAll (Test.identityControl s o) word

#print axioms signature
#print axioms tried
#print axioms failInverse
#print axioms failRule
#print axioms selfControl

theorem reverse {s} (o : Ty.ok 0 s) :
    Has 0 [] (send s) (.arr s (Z s)) ∧ Has 0 [] (run s) (.arr (Z s) s) ∧
    Conv (app (run s) (app (send s) (var 0))) (var 0) := by
  refine ⟨.lam o (.gen (.lam ?_ (.app (.var rfl) (.var rfl)))),.lam (good o) ?_,?_⟩
  · simp [a,Ty.ok,liftClosed o,larger o]
  · have h : Has 0 [Z s] (var 0) (Z s) := .var rfl
    have j := Has.inst h o
    simp only [Ty.put,Ty.cancel,a,if_false,Nat.lt_irrefl,if_true] at j
    exact .app j (.lam o (.var rfl))
  · exact (norm 12 (app (run s) (app (send s) (var 0)))).property

#print axioms reverse
end Exercise
end Cut17.Numbered.Shadow

````
