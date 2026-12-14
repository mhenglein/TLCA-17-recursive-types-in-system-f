import FrontierResearch.RestrictedStep.Typing

namespace F17.RestrictedStep
open Tm
open SelectedCalls (Sel diagonal)
open SelectedAnswers (Y)
open FiniteSpecialisation

/-- The consumer gives the actual step a constant first map at I and
    uses its selected answers to build the second map. Open variable p. -/
def constantRequest := lam (access I .constant) (lam (.arr Sel Y)
  (app (app (app (inst (var 1) I) ident) (lam I (app (var 1) diagonal))) (var 2)))

theorem constantTyped : Has 1 [P I] constantRequest (consumer I .constant) := Check.sound rfl

/-- A forward map can package the input alongside a second element of
    the very same type. Pair is the encoding of ∃Z.Z×Z. -/
def Pair := Ty.all (.arr (.all (.arr (.var 0) (.arr (.var 0) (.var 1)))) (.var 0))

-- Free x:X. Under the final lambda: k,z,i,x. Type variables B,Z,X.
def pairRequest := gen (lam (.arr (.var 1) (.var 0)) (lam (.var 0)
  (gen (lam (.all (.arr (.var 0) (.arr (.var 0) (.var 1))))
    (app (app (inst (var 0) (.var 1)) (app (var 2) (var 3))) (var 1))))))

-- With free z,x:X, use the forward map instantiated at X and id.
def applied := app (app (inst (pairRequest.liftAt 0) (.var 0)) idX) (var 0)
def packed := gen (lam (.all (.arr (.var 0) (.arr (.var 0) (.var 1))))
    (app (app (inst (var 0) (.var 1)) (var 2)) (var 1)))

theorem pack :
    Has 1 [.var 0] pairRequest (request Pair .forward) ∧
    Has 1 [.var 0,.var 0] applied Pair ∧ Has 1 [.var 0,.var 0] packed Pair ∧
    Conv applied packed :=
  ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl, (Check.norm 12 applied).property⟩

/-- The application at the identity is well typed and fails the chosen
    interpretation. Include a free result variable and a negative binder. -/
theorem examples :
    Has 2 [P (.var 1),RAlg (.var 1) Y,.arr (.var 1) Y] (head (.var 1) (var 2)) Y ∧
    ¬ (V (.var 0)).holds (Tags.point .ground) ∧
    ¬ (V (.arr I I)).holds (Tags.point .ground) ∧
    ¬ safe .both :=
  ⟨Check.sound rfl,rejects _,rejects _,fun h => h⟩

end F17.RestrictedStep
