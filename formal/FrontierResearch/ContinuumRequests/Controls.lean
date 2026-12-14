import FrontierResearch.ContinuumRequests.Boundary
import FrontierResearch.StagedRequests.Controls

namespace F17.ContinuumRequests
open FiniteSpecialisation.Relative (T)
open FiniteSpecialisation (a)

theorem exclusion {n : Ty} {c r} (o : n.ok 0) (g : easy n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  fun law => obstruction (CarrierAmplification.Full.split o hc hr law) g

namespace Controls
open Tm Instances
open FiniteSpecialisation hiding T
open Diagonal (safe)
open Interaction (recursion)

def Q (t : Ty) :=
  let b := t.liftAt 0
  Ty.all (.arr (.arr a b) (.arr (.arr b a) b))
def step := Ty.all (.arr (.arr a (Q (.var 1))) (.arr (F17.P a) (.var 1)))
def sample := Ty.all (.arr step a)

theorem shape : sample.ok 0 ∧ easy sample ∧
    ¬ StagedRequests.check StagedRequests.lower true sample ∧ ¬ StagedRequests.easy sample := by
  simp [sample,step,Q,a,F17.P,Ty.ok,Ty.liftAt,check,admissible,easy,domains,reader,apart,
    StagedRequests.check,StagedRequests.lower,StagedRequests.upper,StagedRequests.easy,
    StagedRequests.domains,StagedRequests.simple,safe,sign]

def make := lam (T sample)
  (app (inst (var 0) sample) (gen (lam (.arr a sample)
    (lam (.arr a sample) (lam (F17.P a) (app (var 2) (app (inst (var 0) I) ident)))))))

def take := gen (lam (.arr a (Q (.var 1))) (lam (F17.P a)
  (app (app (inst (app (var 1) (app (inst (var 0) I) ident)) (.var 1))
    (lam (.var 1) (var 0))) (lam (.var 1) (var 0)))))
def recursor := gen (lam (.all (.arr (.arr a sample)
  (.arr (.arr a (.var 1)) (.arr (T a) (.var 1)))))
  (lam sample (app (inst (var 0) a) take)))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inhabited : Has 0 [] make (.arr (T sample) sample) ∧
    Has 0 [] recursor (recursion sample (T a)) :=
  ⟨Check.sound rfl,Check.sound rfl⟩

theorem excludes {c r} (hc : Has 0 [] c (.arr (T sample) sample))
    (hr : Has 0 [] r (recursion sample (T a))) : ¬ Algebra.Law sample c r :=
  exclusion shape.1 shape.2.1 hc hr

theorem packages :
    (¬ easy Joint.N) ∧ (¬ easy Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs := by
  refine ⟨?_,?_,Joint.split,Joint.iterateLaw,Binary.split,Binary.iterateLaw⟩
  all_goals
    simp [Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Joint.P,
      Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Binary.F,R,bit,sel,a,Ty.liftAt,
      check,admissible,easy,domains,reader,apart,sign]

end Controls
end F17.ContinuumRequests
