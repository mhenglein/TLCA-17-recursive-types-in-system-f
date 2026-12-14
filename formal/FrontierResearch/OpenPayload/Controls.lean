import FrontierResearch.OpenPayload.Relay
import FrontierResearch.FiniteSpecialisation.Joint

namespace F17.OpenPayload
open Tm FiniteSpecialisation
open FiniteSpecialisation.Joint (N make runI)

-- Closed old type, inhabited even without a fresh signal.
def old := [Ty.arr I atom]
def loose := lam atom (var 0)

theorem controls :
    Has 1 old (var 0) (.arr I atom) ∧ Has 1 (more I old) ident I ∧
    ¬ Conv (left (var 0) ident) right ∧
    Has 1 [] loose (.arr atom atom) ∧ Has 1 (more I []) right atom ∧
    Has 1 (more I []) (left loose right) atom ∧ Conv (left loose right) right :=
  ⟨Check.sound rfl, Check.sound rfl,
    separate (n := 0) (b := I) (s := I) (Γ := old) (Check.sound rfl) (Check.sound rfl),
    Check.sound rfl, Check.sound rfl, Check.sound rfl, (Check.norm 2 (left loose right)).property⟩

-- Ignore j. Both uses of the actual recursive function still work.
def k0 := gen (lam (.arr atom (.var 1)) (lam (P atom)
  (app (var 1) (app (inst (var 0) (.arr atom (.var 1))) (var 1)))))
def h0 := app (inst runI atom) k0
def start := app h0 (app make (var 0))
def nextCall := app h0 (app (inst (var 0) (.arr N atom)) h0)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem isolated :
    Has 1 [] h0 (.arr N atom) ∧ Has 1 [P N] start atom ∧
    Has 1 [P N] nextCall atom ∧ Conv start nextCall := by
  refine ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl, ?_⟩
  apply Conv.trans (Check.norm 32 start).property
  exact (Check.norm 32 nextCall).property.symm

-- In the free context r,p,j, check the step that forces the test.
def J := Ty.arr (P N) (.arr atom atom)
def ctx := [Ty.arr N atom, P N, J]
def step := gen (lam (.arr atom N) (lam (.arr atom (.var 1)) (lam (P atom)
  (app (app (var 5) (gen (lam atom (app (var 3) (app (inst (var 1) atom) (var 0))))))
    (app (var 1) (app (inst (var 0) (.arr atom (.var 1))) (var 1)))))))
def specialize := app (app (app (inst step N) (inst ident N)) (var 0)) (var 1)
def required := app (app (var 2) (var 1))
  (app (var 0) (app (inst (var 1) (.arr N atom)) (var 0)))

theorem stepTest :
    Has 1 ctx step (RAlg N atom) ∧ Has 1 ctx specialize atom ∧
    Has 1 ctx required atom ∧ Conv specialize required := by
  refine ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl, ?_⟩
  have e := (Conv.gen (Conv.eta atom (inst (var 1) atom))).trans (Conv.etaTy (var 1))
  apply Conv.trans (Check.norm 24 specialize).property
  exact Conv.app (.app .refl e) .refl

end F17.OpenPayload
