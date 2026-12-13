import FrontierResearch.Height.Iterator
import FrontierResearch.Erase

/-! A counterexample to a proposed head-variable inference. The body
starts with the data, but the step is exposed by constructor substitution. -/
namespace F17.Height.Iterator
open Tm

def G := RAlg T (.var 0)
def identT := lam T (var 0)
def useData := lam T (app (inst (var 0) (.var 0)) (E (.var 0)))
def callG (g x : Tm) := app (app (app (inst g T) identT) useData) x
def stepForData :=
  lam (P (.var 0)) (callG (var 2) (gen (lam (.var 0) (var 2))))
def trial := gen (lam G (lam T (app (inst (var 0) (.var 0)) stepForData)))

theorem trialTyped : Has 0 [] trial (RType T) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : G.ok 1 := by simp [G,RAlg,T,Fibre.callback,Ty.ok,Ty.liftAt,P]
  apply Has.gen
  refine Has.lam k (Has.lam (ok 1) ?_)
  have y : Has 1 [T,G] (inst (var 0) (.var 0)) (.arr A (.var 0)) :=
    .inst (b := .arr A (.var 0)) (.var rfl) a
  apply Has.app y
  apply Has.lam (Pok a)
  let Γ := [P (.var 0),T,G]
  have step : Has 1 Γ (var 2) G := .var rfl
  have g := Has.inst step (ok 1)
  have f : Has 1 Γ useData (.arr T (.var 0)) :=
    .lam (ok 1) (.app (.inst (b := .arr A (.var 0)) (.var rfl) a)
      ((Etyped a).append (T :: Γ)))
  exact .app (.app (.app g (.lam (ok 1) (.var rfl))) f)
    (.gen (.lam (Nat.zero_lt_succ _) (.var rfl)))

def openInput := app introT (var 0)
def lastArg := gen (lam (.var 0) (app introT (var 1)))

theorem head :
    Conv (app (Algebra.foldAt trial) (app (Algebra.under introT) (var 0)))
      (callG (var 1) lastArg) := by
  change Conv (app (app (inst trial (.var 0)) (var 1)) openInput) _
  apply Conv.trans (Conv.app (.app (.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  exact Conv.beta _ _ _

/-- Project the last argument of the rigid head on both sides. -/
def select := gen (lam I (lam I (lam I (var 0))))

theorem notLaw : ¬ Algebra.Law T introT trial := by
  intro law
  have a := head.symm.trans law
  have b := Conv.replace (Conv.replace a I (var 1)) I select
  have e : Conv lastArg (var 0) := by
    apply Conv.trans _ (Conv.trans b _)
    · apply Conv.symm
      apply Conv.trans (Conv.app (.app (.app (.betaTy _ _) .refl) .refl) .refl)
      apply Conv.trans (Conv.app (.app (.beta _ _ _) .refl) .refl)
      apply Conv.trans (Conv.app (.beta _ _ _) .refl)
      exact Conv.beta _ _ _
    · apply Conv.trans (Conv.app (.app (.app (.betaTy _ _) .refl) .refl) .refl)
      apply Conv.trans (Conv.app (.app (.beta _ _ _) .refl) .refl)
      apply Conv.trans (Conv.app (.beta _ _ _) .refl)
      exact Conv.beta _ _ _
  have k (i) : Conv (app (inst (var 0) I) (var i)) openInput := by
    apply Conv.trans (Conv.app (.inst _ e.symm) .refl)
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    exact Conv.beta _ _ _
  exact Pure.Model.distinct (collision ((k 1).trans (k 2).symm))

end F17.Height.Iterator
