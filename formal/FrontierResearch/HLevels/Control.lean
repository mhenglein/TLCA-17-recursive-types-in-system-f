import FrontierResearch.HLevels.Membership
import FrontierResearch.HLevels.Counter

/-! A different closed encoder at the same M meets the whole
necessary condition. It projects through exactly one level. -/
namespace F17.HLevels.Control
open Tm F17.Stream
open LimitChoices.Iteration (M ok)
open LayerRecovery (action)
open FiniteSpecialisation.Relative (a T)
open FiniteSpecialisation.Check (norm sound)
open Probes (limit)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def handler := gen (lam (.arr a (.var 1)) (lam (.arr a (.var 2)) (lam (P a)
  (app (var 4) (app (var 2) (app (inst (var 0) I) ident))))))
def alg := gen (lam (.arr a (.var 1)) (lam (T a) (app (inst (var 0) (.var 1)) handler)))
def delta := lam M (gen (app (inst (var 0) a) alg))

theorem deltaHas : Has 0 [] delta (.arr M O) := sound rfl
theorem retract : Embeds 0 O M (store 0) delta := by
  refine ⟨(levels 0).1.source,ok,(levels 0).1.code,deltaHas,?_⟩
  unfold LeftInv
  apply Conv.trans (norm 5 _).property
  exact Conv.etaTy (var 0)

abbrev up := lifted 0
def down := action.map M O delta
def enc := comp body (store 1) down
def dec := comp M up (load 1)

theorem pair : Embeds 0 (T O) body up down :=
  ⟨(levels 1).1.source,shape,action.mapped retract.source ok retract.code,
    action.mapped ok retract.source deltaHas,action.split retract _⟩

theorem encHas : Has 0 [] enc (.arr body M) := compTyped shape (levels 1).1.code pair.decode
theorem decHas : Has 0 [] dec (.arr M body) := compTyped ok pair.code (levels 1).1.decode
theorem small : limit (load 1) ≤ 1 ∧ limit dec ≤ 1 ∧ limit enc ≤ 1 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem recoverDown (x) : Conv (app (load 1) (app enc x)) (app down x) :=
  (Conv.app .refl (compApply (levels 1).1.code.bound pair.decode.bound _)).trans
    ((levels 1).1.atTerm _)

theorem project (x) : Conv (app dec (app enc x)) (app up (app down x)) :=
  (compApply pair.code.bound (levels 1).1.decode.bound _).trans (Conv.app .refl (recoverDown _))

theorem recoverUp (x) : Conv (app down (app dec x)) (app (load 1) x) :=
  (Conv.app .refl (compApply pair.code.bound (levels 1).1.decode.bound _)).trans (pair.atTerm _)

theorem first (x) : Conv (app enc (app dec (app enc x))) (app enc x) := by
  apply Conv.trans (compApply (levels 1).1.code.bound pair.decode.bound _)
  apply Conv.trans _ (compApply (levels 1).1.code.bound pair.decode.bound _).symm
  exact .app .refl ((recoverUp _).trans (recoverDown x))

theorem second (x) : Conv (app dec (app enc (app dec x))) (app dec x) := by
  apply Conv.trans (project _)
  exact (Conv.app .refl (recoverUp _)).trans
    (compApply pair.code.bound (levels 1).1.decode.bound _).symm

end F17.HLevels.Control
