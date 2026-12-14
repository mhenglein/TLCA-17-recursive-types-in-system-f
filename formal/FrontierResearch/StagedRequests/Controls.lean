import FrontierResearch.StagedRequests.Negative
import FrontierResearch.StagedRequests.Positive
import FrontierResearch.PositiveRequests.Controls

namespace F17.StagedRequests
open FiniteSpecialisation.Relative (T)
open FiniteSpecialisation (a)

theorem both {n e d} (h : Embeds 0 (T n) n e d) : (¬ check lower true n) ∧ ¬ easy n :=
  ⟨negative h,positive h⟩

theorem exclusion {n : Ty} {c r} (o : n.ok 0)
    (g : check lower true n ∨ easy n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r := by
  intro law
  have k := both (CarrierAmplification.Full.split o hc hr law)
  exact g.elim k.1 k.2

namespace Controls
open Tm Instances
open FiniteSpecialisation hiding T
open Diagonal (safe bare)
open CarrierAmplification.Controls (church)
open Interaction (recursion)

def higher := Ty.arr (.arr a a) a
def step := Ty.all (.arr higher (.arr church (.arr (.arr a (.var 1)) (.arr a (.var 1)))))
def sample := Ty.all (.arr step a)

theorem shape : sample.ok 0 ∧ ¬ bare sample ∧
    ¬ CarrierAmplification.check true sample ∧ ¬ PositiveRequests.easy sample ∧
    check lower true sample ∧ easy sample := by
  simp [sample,step,church,higher,a,Ty.ok,bare,CarrierAmplification.check,
    CarrierAmplification.domains,CarrierAmplification.operation,PositiveRequests.easy,
    PositiveRequests.inspect,Joins.direct,check,lower,upper,easy,safe,domains,sign,simple]

def make := lam (T sample)
  (app (inst (var 0) sample) (gen (lam (.arr a sample)
    (lam (.arr a sample) (lam (F17.P a) (app (var 2) (app (inst (var 0) I) ident)))))))

def take := gen (lam higher (lam church (lam (.arr a (.var 1)) (lam a (app (var 1) (var 0))))))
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
  exclusion shape.1 (Or.inl shape.2.2.2.2.1) hc hr

theorem packages :
    (¬ check lower true Joint.N) ∧ (¬ check lower true Binary.N) ∧
    (¬ easy Joint.N) ∧ (¬ easy Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs := by
  refine ⟨?_,?_,?_,?_,Joint.split,Joint.iterateLaw,Binary.split,Binary.iterateLaw⟩
  all_goals
    simp [Joint.N,Joint.H,Joint.Q,Joint.L,Joint.K,Joint.P,
      Binary.N,Binary.H,Binary.Q,Binary.L,Binary.K,Binary.F,R,bit,sel,a,Ty.liftAt,
      check,lower,upper,easy,domains,safe,simple,sign]

end Controls
end F17.StagedRequests
