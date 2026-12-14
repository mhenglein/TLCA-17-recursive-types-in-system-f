import FrontierResearch.PositiveRequests.Syntax
import FrontierResearch.CarrierAmplification.Controls

namespace F17.PositiveRequests.Controls
open Tm FiniteSpecialisation Instances
open Interaction (recursion)
open Joins (direct)
open Diagonal (bare safe)
open CarrierAmplification (operation domains)

def sample := Ty.all (.arr (.all (.arr (.arr a (.var 1))
  (.arr (F17.P a) (.arr I (.var 1))))) a)

def make := lam (Relative.T sample)
  (app (inst (var 0) sample) (gen (lam (.arr a sample)
    (lam (.arr a sample) (lam (F17.P a) (app (var 2) (app (inst (var 0) I) ident)))))))

def takeChild := gen (lam (.arr a (.var 1))
  (lam (F17.P a) (lam I (app (var 2) (app (inst (var 1) I) ident)))))

def recursor := gen (lam (.all (.arr (.arr a sample)
  (.arr (.arr a (.var 1)) (.arr (Relative.T a) (.var 1)))))
  (lam sample (app (inst (var 0) a) takeChild)))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The new test applies while the earlier negative-binder test,
the bare-carrier test and the unmixed positive-binder test do not. -/
theorem shape : sample.ok 0 ∧ easy sample ∧ ¬ CarrierAmplification.check true sample ∧
    ¬ bare sample ∧ ¬ Probes.allowed sample := by
  simp [sample,F17.P,I,a,Ty.ok,Ty.liftAt,easy,inspect,sign,direct,
    CarrierAmplification.check,safe,domains,operation,bare,Probes.allowed,Probes.check]

theorem inhabited : Has 0 [] make (.arr (Relative.T sample) sample) ∧
    Has 0 [] recursor (recursion sample (Relative.T a)) :=
  ⟨Check.sound rfl,Check.sound rfl⟩

theorem excludes {c r} (hc : Has 0 [] c (.arr (Relative.T sample) sample))
    (hr : Has 0 [] r (recursion sample (Relative.T a))) : ¬ Algebra.Law sample c r :=
  exclusion shape.1 (Or.inl shape.2.1) hc hr

theorem packages :
    (¬ easy Joint.N) ∧ (¬ easy Binary.N) ∧
    (¬ CarrierAmplification.check true Joint.N) ∧ (¬ CarrierAmplification.check true Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs := by
  refine ⟨?_,?_,CarrierAmplification.Controls.packages⟩
  · simp [Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Joint.P,R,a,Ty.liftAt,easy,inspect,direct,sign]
  · simp [Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Binary.F,R,bit,sel,a,Ty.liftAt,
      easy,inspect,direct,sign]

end F17.PositiveRequests.Controls
