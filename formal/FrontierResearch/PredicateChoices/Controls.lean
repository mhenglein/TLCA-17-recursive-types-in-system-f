import FrontierResearch.PredicateChoices.Prefix
import FrontierResearch.HiddenChoices.Controls

/-! Check that a small control escapes two earlier syntax tests
and that its two program types are inhabited. -/
namespace F17.PredicateChoices.Controls
open Tm Instances HiddenChoices
open ContinuumRequests (apart reader)
open FiniteSpecialisation (a)
open Diagonal (vv safe)

def V := Ty.all (.arr (.arr a vv) (.arr (.arr vv a)
  (.arr (.arr (.arr a a) a) (.arr vv vv))))
def sample := Ty.all (.arr (.arr a a) (.arr (.arr V V) a))

theorem shape : sample.ok 0 ∧ ¬ HiddenChoices.easy sample ∧
    ¬ StagedRequests.check StagedRequests.lower true sample ∧ ¬ StagedRequests.easy sample := by
  simp [sample,V,a,vv,Ty.ok,Ty.liftAt,check,admissible,easy,domains,apart,operation,
    argument,tail,F17.P,StagedRequests.check,StagedRequests.lower,StagedRequests.upper,
    StagedRequests.easy,StagedRequests.domains,StagedRequests.simple,safe,sign]

def make := lam (F 0 sample)
  (app (inst (var 0) sample) (gen (lam (.arr a sample)
    (lam (.arr a sample) (lam (P a) (app (var 2) (app (inst (var 0) I) ident)))))))

def recursor := gen (lam (.all (.arr (.arr a sample)
  (.arr (.arr a (.var 1)) (.arr (F 0 a) (.var 1)))))
  (lam sample (app (app (inst (var 0) a) (lam a (var 0))) (lam V (var 0)))))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inhabited : Has 0 [] make (.arr (F 0 sample) sample) ∧
    Has 0 [] recursor (Interaction.recursion sample (F 0 a)) :=
  ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

end F17.PredicateChoices.Controls
