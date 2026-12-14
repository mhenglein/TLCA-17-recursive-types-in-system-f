import FrontierResearch.IteratorH.Result

/-! Use the standard Mendler constructor. Keep both the rebuilt term and
its payload so that the rebuilding operation is strict on raw inputs. -/
namespace F17.HLevels
open Tm F17.Stream Tower
open FiniteSpecialisation.Relative (a T)
open FiniteSpecialisation.Check (sound norm weak)
open LimitChoices.Iteration (M wrap typed ok)
open LayerRecovery (action mapH)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev body := T M
def state := pairTy M body
def first := fst M body
def second := snd M body

-- Below X, f: X→state and z: H(X), transport z using x ↦ first (f x).
def moved := app (app (inst (inst mapH a) M)
  (lam a (app first (app (var 2) (var 0))))) (var 0)
def step := gen (lam (.arr a state) (lam (T a)
  (Tower.mk M body (app wrap moved) moved)))
def view := lam M (app (inst (var 0) state) step)
def rebuild := comp M first view
def out := comp M second view

theorem shape : body.ok 0 := action.good ok
theorem viewHas : Has 0 [] view (.arr M state) := sound rfl
theorem rebuildHas : Has 0 [] rebuild (.arr M M) :=
  compTyped ok (fstHas ok shape) viewHas
theorem outHas : Has 0 [] out (.arr M body) :=
  compTyped ok (sndHas ok shape) viewHas
theorem mapHas : Has 0 [] (action.map M M rebuild) (.arr body body) :=
  action.mapped ok ok rebuildHas

def mapped (z) := app (action.map M M rebuild) z

theorem viewVar : Conv (app view (app wrap (var 0)))
    (Tower.mk M body (app wrap (mapped (var 0))) (mapped (var 0))) := by
  apply Conv.trans (weak 12 _).property
  apply Conv.trans _ (weak 8 _).property.symm
  exact .refl

theorem viewNode (z) : Conv (app view (app wrap z))
    (Tower.mk M body (app wrap (mapped z)) (mapped z)) := by
  have h := Conv.replace viewVar body z
  simpa [Tower.mk,mapped,Tm.put,Stream.subst viewHas,Stream.subst typed,
    Stream.subst mapHas,Stream.subst (makeHas ok shape)] using h

theorem rebuilt (z) :
    Conv (app rebuild (app wrap z)) (app wrap (mapped z)) :=
  (compApply (fstHas ok shape).bound viewHas.bound _).trans
    ((Conv.app .refl (viewNode z)).trans (leftPair _ _ _ _))

theorem extracted (z) :
    Conv (app out (app wrap z)) (mapped z) :=
  (compApply (sndHas ok shape).bound viewHas.bound _).trans
    ((Conv.app .refl (viewNode z)).trans (rightPair _ _ _ _))

end F17.HLevels
