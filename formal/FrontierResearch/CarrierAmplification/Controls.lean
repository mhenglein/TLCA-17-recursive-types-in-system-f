import FrontierResearch.CarrierAmplification.Full
import FrontierResearch.ArbitraryCarrier.Limit

/-! A closed carrier with a proper Church subtree and an unsafe
negative binder, plus the actual recovery and iteration controls. -/
namespace F17.CarrierAmplification.Controls
open Tm FiniteSpecialisation
open Instances (sign)
open Diagonal (safe bare)
open Interaction (recursion)

def church := Ty.all (.arr (.arr a a) (.arr a a))
def relay := Ty.all (.arr (.arr (F17.P a) (.var 1)) (.arr (F17.P a) (.var 1)))
def test := Ty.all (.arr (.arr a a) (.arr (relay.liftAt 0) (.arr a (.arr (.var 1) a))))
def sample := Ty.all (.arr test (.arr church a))

theorem sampleTest : sample.ok 0 ∧ ¬ bare sample ∧ ¬ Diagonal.check true sample ∧
    check true sample := by
  simp [sample,church,relay,test,a,F17.P,Ty.ok,Ty.liftAt,bare,check,Diagonal.check,
    safe,domains,operation,sign]

-- The second argument always returns its X. The extra Church
-- argument is filled by zero.
def empty := gen (lam (.arr a a) (lam (relay.liftAt 0)
  (lam a (lam (.var 1) (var 1)))))
def zero := gen (lam (.arr a a) (lam a (var 0)))
def recursor := gen (lam (.all (.arr (.arr a sample)
  (.arr (.arr a (.var 1)) (.arr (Relative.T a) (.var 1)))))
  (lam sample (app (app (inst (var 0) a) empty) zero)))

-- Eliminate the supplied H(sample) by taking the first possible child.
def make := lam (Relative.T sample)
  (app (inst (var 0) sample) (gen (lam (.arr a sample)
    (lam (.arr a sample) (lam (F17.P a) (app (var 2) (app (inst (var 0) I) ident)))))))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem inhabited : Has 0 [] make (.arr (Relative.T sample) sample) ∧
    Has 0 [] recursor (recursion sample (Relative.T a)) :=
  ⟨Check.sound rfl,Check.sound rfl⟩

theorem excludes {c r} (hc : Has 0 [] c (.arr (Relative.T sample) sample))
    (hr : Has 0 [] r (recursion sample (Relative.T a))) : ¬ Algebra.Law sample c r :=
  Full.exclusion sampleTest.1 sampleTest.2.2.2 hc hr

theorem packages :
    (¬ check true Joint.N) ∧ (¬ check true Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs := by
  refine ⟨?_,?_,Joint.split,Joint.iterateLaw,Binary.split,Binary.iterateLaw⟩
  · simp [Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Joint.P,R,a,Ty.liftAt,
      check,domains,safe,operation,sign]
  · simp [Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Binary.F,R,bit,sel,a,Ty.liftAt,
      check,domains,safe,operation,sign]

end F17.CarrierAmplification.Controls
